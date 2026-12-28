import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59833) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11b806)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xda1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462895)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109147) (leaf 0x6a054)) (.fork (leaf 0x1c629c51883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc05792f0)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1a433847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b432863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0x102169) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x102a03) (leaf 0x126645274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbc5712e0)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0xda19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a23344684d)) (.fork (leaf 0x107163) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10f18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde14427847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62d459893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e434859) (leaf 0x1398c2))) (.fork (.fork (leaf 0x104159) (leaf 0xb5563234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d439865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xce19431843) (leaf 0x122894))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a472865)) (.fork (leaf 0xee19c2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x114197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc157b2f4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac678cb)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1b432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xee1cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10817b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbd5732e4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ca1b432825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3344684d)) (.fork (leaf 0xea1a432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xba56d236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619431843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb255d2b8)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x10218428821) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0xee19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbf57723a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x20230440841)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb6565234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744a88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c48851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x16e29c4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x73066)) (.fork (leaf 0x1c62ac51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a232462889)) (.fork (leaf 0x10aa13) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1be36c678cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda19431845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0x104169) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x87)) (.fork (leaf 0x1822844e891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbcd722e2)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x107607262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11a804)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1de39c678c7)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc39853) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762cc49833) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c460881)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1141df)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10614b) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2844f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c6b8d3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5b036)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11d88a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1da394668c5)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3446684d)) (.fork (leaf 0x103163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa25449815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xce19431823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11318f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e80c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c31847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e639c71863)) (.fork (leaf 0xfe1dc39857) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b435863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4f01e)) (.fork (leaf 0x14227448821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbdd742e6)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c436851) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43a859) (leaf 0x139842))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca19422825) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ba36c668cb)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2744a815) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x85)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xbbd702de)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f45688d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234467891)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be344678c7)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1d239434865)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x105147) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xda19426845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de37c6788f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1962ac45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c440f870f142d13363a48747046d130e46884c289972a7457844c98e8a1d0c11b44c3919e08da0edc1db15b1127e56d877117061da224dc95f12511266449889515e1125e57281fb092d115656a87b508a9125e2c08572892723543a2863a8923129c5a284a8891f234c11b446f903e285a234cadf069e2d0c1a54465904e285a1a7c34f15bd117639f8ae488b715bc57244599036115e3f6885088ab2b544a0868a88a70bfc17c822288a311ec24180b3096608ea20bc309082d113e56d8aa30ecd11360b684a088972a1c53741d583aa2b62224c897112208f2223c4230aed11163478ad4888716742b5441b9206106a220c93b12662bc220ec3810706088a20dc907047910663498ad4882f0c0c1114415822a045c11d44138b3e15aa208c8b7117608da207c37d06f6088a1fbc88b15bd0bae45a82ea87cb0d541ad823a877b3dac7bd42df85be370a1dcc2df1b810ede16f8dbe872f0b7c6de439585be36ea12bc25719b10e2e12b8cd68713095c66a438784ae334a1a2c25719a10a861508cca86870a8466443418542331a19fc2a119890cf61508cc285570aac6564339855632aa199c2ab19510cbe1558ca6864b0aac652431f8016327215bc2b718950c7615b8c4886370adc6234319856e3112153c2a718550abe1578c1a85ef0abc60c42b185623032145c2b1181509665fe825905162fba17ac25917d50bce567861685e3249c5c9892a85df2b5c05582ed880e041a175c95712490ba61bb822285cf2b7c28982e585aa0d1a045c08b04450b8e1208645118218ea170c10b15ad0b7e6db80011b710b760e88ad885b32b5c083802f02190b5e4cc899b046d0ace6118c25055b193c57040af8cc202bc56d42ab9942090c65142a1997e33040b8cad902e22b8a13bccaf164e32c212bcccd048e333a129cc8d1916318458f8c628017313c00582b5056e321c1298c3b1896316c00582b7054e321c1298c8918de31c46308c6318ae312416b8c3884a731e463b8c31163230ca005c2d905ba0adc62682b5187e0acc61782af18420ab412b827705420aac129800b1ef23ddc5d8400b80162efa129c25317990aae1558bd685430a845f2427784ee2fd212bc25718090ab61568c1285bb313c62f42d9856e0ad41538c7318ea31846318c4f18b6312c61e82d79856308c5898c2484b309645ec823f17b5096612c8bdc856f31041228c42856b0a9c1598c2c854f0ad415b82a7051609645ff8c0117f22fb45f78be917ba06745ed42b78562303a15ac2af18390ace15982b1055a3042159c2af183d0ac6603800318110abe60a8241182d0ab612b82a71805095e13b825717e509de150827717c50a8615582a117a90aae15582ad1eee3dd45d742ad80162ef2155c25317950a9e12b828b17e1095e13b825717c109de150827717a50a8615082a71eea3dcc5d642a780162eea150c25317910a2e12b825917bd095e13b825717a109de13b828b1ee63dc45d5428b80162ee213bc253178d096612b8bcf04b209dc7b78f6d174d09de0058bb484b3094c5e1425784ae09647b88f6f175109660058bb684af2f14129cad11781002e5668bb2801300245b3800a84a300245b2800a849b00245b1800a849700245b0800a849300245aa800a800f002459e800a800b00145808006848f001457f8006848b001457e80068007001457d80068003000457c80028487000457b80028483000457a8002847f00045798002847b2b4c5678aec84772b445668aea846f2b3c5698ae884472b345688ae6843f002c5658008843b002c5648008842b002c563800884232afc005420994aa002a100ca53001507c64b8800a83df205c00341e99026001a0e7c7e3000507363ee8002838b1f5c00541bb8dfe001a0dcc671000d06963198006834718bc00341a18bfe000a0cfc5fd000506762fc80028333001c2fb8004830b001c2fa80048307001c2f980048303001c2f8800482ff001c2f7800482fb001c2f6800482f7000c2f5800082f3000c2f4800082ef000c2f3800082eb000c2f2800082e7000c2f1800082df000c2f080008297176c00441478b7600220a2c5b90011050e2d98008828314e4004413f8a6e002209ec535001104ee20e8008824f106c00440f188320022077c2f5000903b6179800481d70bc400240e985de0012072c2ed00090386175800481bb0ba400240db85ce001206cc2e50009035e171800481ab0adc00040c385660002060c2af000102fe1568000817b0aac00040bb854e002205cc185000902de0c18004816b060400240b382fe0012058c17d000902760bd8004813705e4002409782ee001204ac1470001022e0a28000810f030c002408581820012041c0bf0009020605e800480ff02ec002407d8172001203cc0b7000901de05a800480eb02cc002407381620012038c087000101be041800080db0204000406b80fa0002034c0790009019e03b8004809b01d4002404b80e60012024c0710009011e0378004806301b4002402f80d20012016c067000900ae0188000805300bc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8fc01941d783ae2b62251c4a315c512ae2558ae2895312a457144a7894e2b8a378c247030d074e0e98ad880f7000c03d426184c22b6a131c26315b5097e12f8ada8553001c154426584ca2b6a1a4c34915bd1bb61288abc86a30d4456f4347868e2b7a375ca7315c900260048ac48dd329b457246e78f462b72372ca7515c91b8e5388ae48dc329bc572410982122b5a083c10715ad15b62b68ae48d731ae456b46df848218ea35dc6bb15ad1ade35b8ad68bbf1e7c56e44bd8f362b72199c0090bbd0c6e25c84bd15dd0ac6199831b192a325c6468c8b04a61b7c18d8c9504a6322c6468c970d8e31e463e8c67189e0ac236fcad5023a31dc63e8c67189e0ac218dc31b0dbe1b8418d8c4f056231a462883190c5e0acc17b828b0cc60bd45f38b0717d11b8618d8c6318ce313c15846df98c2319c62782b08dbb24f417846db861a0c4c11146d995c61694571816d05691b5606980d104451b4e4928b8f12551b3e56b829f00b6041a217c42f044504360868ad68d9b2b54065811b01ed1b2e50d8b911425198e3318bfa8ab3156479f46c98ab23cf218dc31b19050ace1598c268c5f18bc61a46c195b602ac14f825c8d7f289451784ca8d6b08c459482348d67055c05c82328d5f38a41ae8e2a8d5335843be8d628d4b39e44848e7a8d4335843c18d628d330a9420686b30211073649381cd0b7d1a5e16c823a8d2720ec18789268d2336741528d9a8d1f35bc6b88d611ac6355459d8d4c8d1b38a444c8e2a8cf7242c57846778ece2b6a33acad501ea2c74079462385aa12aa031c0630c462b5a339ca2b0c1518962248625047907660ec8ad88ce30a943e38ad915ae148c03082dc8cdf05a456c444388862b92336c2c1096611fa335cad501fa2c1407c466994e222e4570444f95b6197c22746678a3a06342764665905618063048850854b2b7430082a515b118063e68ad689c3138457245f5806e06a21a6c34d15bd129638a8717046d0c7e2528ae2856b148c2fa42ab847e1802153c81f1452216204ac09501aa088a150c8c1117a08da088cad705c22c5c08842779c520db4715425792522e5c492400b84ee199412b82a1055e32f4155800b189e0a9c62b831f04a631aa005c31f04a60ad46378c850016327a332c64b19cd09de67c8cf70cca09dc6744665855e32e41a1838b0673192c67242af8672199418d8c85055e0ad4638466599360c6c6408c7718f232646468b2119150c6e1578c6d189e0ac612c8c52855f09641538c5884b30c6c3328667055e0ac433182588ccf0acc61446658c5e30da331c6650cc62b5c5fb862317f1199656f8ad917f201945fb466397ee018c5fc46619b52001c6d546559bc600146f246519be220ec6f9464f8c9e2b5c757840d1d59193e75684091d5d160e7878a331e2115662ac8f3b0b063ce22acc55915c90c767ad82511eb90ade7b180091ec90ad61538c5d056e18bc15a8c3a854f0c7432782b3054d193e3178c388567308c1598ad501263092325ccdb15ba1c6466e46479bae2b8c16d8dd48c730244570893d15a9097612e8ada8c6b2b640f1805503a918ce6b082871ac518c657284c9091e29b2317cc31015a30ca316cc8b191a1b5c368823c8c5720a44a0860710a118a6308894109a9189e167830d057118963f988588c37251c4a28af08c2f000418086168c0b226c3024617857e0ae2305ca1b172a2852302c89f0479180e46386430c750dc65708371173223aa1b8c8e315c10dbe1b8836f047516f656d85bd0bff028c11d45fd9cf239ec4898ae08bf72b945368b9914e50ba61b982e884cf099c56d45f980e601dc11745718ae22b922fbc39901b60e7a2fac2d5094117ce4c18985046d17c656f840700ba0d1a2f7c1f703f2088a2f6c69115a917ae0c6815303be06ba2f4c415047600fc07f45e783f202222f2c82f106a08da031c06315b1178e27a842d08f5178621285dd88fa176e25984b50475175e56f834d06a22c342048ad68bab22a4459823c8ba72b844748b8911d51746571809b0172129a2e7c05f069916fe4728ae08b7b0974131809b0b7709bc11d4297852e1e722dcc90f122a08f2214cae30852284a2dbc22f162208ca2dac4b502aa11fa2d9c4b502aa12022d8cae3059a12cc2d7c4ab165a12922d6c95112ba2bc226dc59f09b516ae36c86db15e10746321868a812f2b6456f85050a3a13741a381d101b2025c11d448f91aa123a2d4c73d0e76166641182368b1f234c41189268ab33ce479d8a8915c1155e3c2877f15e114d628985348aa72b743e3873f0f4115463da879c8a9320944cc8a148a7f1e24578434b86962b7a29dcd151a5514e66b082731ac514de4af89308a6b0b541a9410f821e2b5a299c8ed15c1132e54b84ca8a632b640ed8b2d03a914be24c88528a5b3c8c1258f248a570a7c088452782222b5a28fc7f311d9042e54b8a9d093102be56b8b15021502b605680af15ad146e7268e608a333ae41248eba89cf3d142734517886a15aa288c77115b5143e22488568a131e8456e450595be14741a5424d849a3d3a273c24d1e9910264b3840915bd138e4138850892f108c24b44e18aea2cdc2b544df90ea21b4429449795ca167424b44dd95b214740ea44b79de612dc77a44db83f615da26ac851171a213a126cf49049a3d2a269c6b515ad13464a0849a899f) (ReplayFast.packedGroup 6 0x218e149870084cb2b6c136816104c9217e0c8822290bb0ff406583e2909f1c343848236909b1824155484b884e10941114849933a2b9421fc43f15c5211e4c084e10b362b8a422c14d108705a420f453d86ee033429e484195b609bc0518260907b2b843228a9315c21fe43eb47ef8fde1c1241ac7af0e1e1e9a419c2230bde0522156c2ad15a920b61528700885f078c020857284cb2b6c1328b1b04cd10b6216842e903700dc067818b0de5206616986f8902f05540d748158f8e2b6a409cae50b3e15ac408c207040a088a407cad5051e023c07a480d831e12f214dc29b0e01202e0b3841e901310f421d8222900f14040ac8805834e2cc40d4480183621ffe0ef81e304751ff63878a310c1516be2d78ae28a7b02a4047853c8fef0a4c2a947f58082078c0d646738e1e19ca3f5c28f029a06a23f4cae5150a260437047e780721f960cb86f28fc70c5418b82228fc324e457047df930e262411b477f89321dfc22447dd90061c123edc93f15c11f667448e6d1c9e39623ebcae1127216fa3eacae309621644255415f95c608ec2ed815f094d0e5e7648ea5072d1f4e73f8e908fa3395473747cf9caa39a23b4ce2f1c891d7e17b8e188eb7380c70c46619c06387a328c6610ca11d666b38d7a8eaf359c6c045838b0635423a8cd3b1aa11d3e69d8d568ab315646954325864a341a3a6cced1a0d1a461928d008cf733b468046698caa1d7c74046558c8e1d6c73546478c8e1d6472b4647872a1d5c7234395867e1a44718433f85ee195470d42f78c8e0bdc19f83951b99191e3238e0485ef19a417b87511b2519a6331874f1af9198e325874d1ad1192e2c1867b1aa5160e2c186691a79160e2ac86631a5915661a2864b1a2d0d1619283451a050c9619e832519dd00ce007800d047e01742298032877b2aec48c425984b21da2159c25918fa0acc2c18c92867b096419e83bd18fd14b629685588ecb14b43b247638ec61d923e6cef11e011f2e7778f008f933bc477f47c19dde3bfa3dececf1dbd1eee7678edc8f4b3a741dc47a39cee3a323d0ce751d191e7e73b8e8a8f3b39d474547999c9a398a3cbce251c751e567138e3a8f23389471e47899c4e38f23c1c3891c1d0b7e6c382de8ef7362416f47739abe35ca3b8cd5d1ae51dbe6af8d748edb34cc6a3400b8016348a3b5c00b1a411da663e833c84b31da412c8c548ed3314463442b79ea60ada1c5cf51056d0d0e7a98f5686733d447ab42af855e342a17ac2af1a11002e157800b1a190ac617a8cf0855f1da419c838b06860ac41578cba8ed30bd467a476785ea33ca15bcf55056d09367a3824c8ab33cdc2ac47659e6a1562364cf310d9114b6786852c8ec73c2c296462f9e1218ba327cf070c5d0ee675583b8876f3aa41db45199d4e14643278eb28a33146475f475f9cce1d6e72987599c861d5e71686919c2e19563238e008713374c1c443879ba20e1a1a0cdcf068119466e5833e8c8f0e5432886551b92191c6ec46558caa379a328c6511be90b7e6cc82de865f365c19743199b2a0c62330cd9105ed0e563a883950cc2363c3488d9e8cc319846d647519af21d3e6b2874d9a9e19ee69c86699a52198e689864b99fe0d161928cea867b324415943258b06192c1a2833d1966323c192464b8c96337a2c1cc7b077b3144632428b97d20a2a18ecbe705150ade1de82b7063a3d8215bc2b71ed10ef61de8583063a3d7a2c1c2b71ecd14b62968f210b063c5a296c52d1e5518be3178f1f0b063c52317c52d1e510ee61dc864f1d6d0ee628c8ec2876f0edc3278eb4876f14647604397872e193c75843978a323af21c4c389072e191c6f043978caa37ba1c4c6511bf90e1e1c383890c8e377a1c4c6551bd90e1e3288dfa86830d041c386471bb90e1e32a8dea868319446fc433f867e0d043238dda868319546f4433f8ca237da16fc2df067e1a446d3433f8cc236d2197c3b9065e1a446d2432f8cc236ca18cc3b706321a446d143198cc236c217bc39705ee1a446d042f78cc236ba17ac2f507120ac465b834085eb192c67142b385660e1c19f832f19690ace3258ce085170c6431782b305ee0a2c17a86628c27184c0228ad4881b3a8c750893f15c11026204840d15ad18fe2c085890cd10526121819502ce05222fece791cf617f433d463b848218fc31d425184a22af2044c241011e02223a5ca3108dd188e571859b0c45189e00086268e87090c213814f0291180e3cd8adc8bcf0904301453d8482179a15cc001057e109415c41d183a22b52285c2410c7512e65718aa3154a113456d44938482124a1bfcae506fe104a125c50b049612e41b0853c8e730e7c5a283a08e6f0204039839c8e5301d4042839c8e4b0e8c58b839c8e3f0384076847e830f091c25a816303be05540c3457383562c8c0d6456f95ca15cc5a9856e815f02bc08740c5848a031238dc57315c915ae2b58ae48aeb15d457244a189422b8a38cc76f15b51c4e3b58ada8e231db456d470b8ed22b6a383c0070fb11c1600087e48e07221456f45d984a2176207cc0f915a91a2e3458ad48e031e8456e46ff8f3a2b7233cc2450cf11bf64758ae08df7239c57046f980020ae237bc8e915c118de0018636883f090c0a442498492107a37ac241011103ce0798ad481fb03f456a40f581ea2b5207bc0f715a903ee07d8ad48de7))) (q (q (ReplayFast.packedGroup 6 0x18428240af95be2b6402c851d069601a426e405780ae02ba549c0ab15ad0ab63d8864d0d15024e04982ac951b13dc5464a9180060ebc11d4a8d808606a2544c415022129f60b484a0930f00fc07b41db95b2015414e81da8fdf261c3f74a7980c22b5a0eccad903ae2c2c0ec4a75851e08b2539c941124d208e0a8847a8fdf208c3f74a71805a044209fc0f1027e2bba537cadd054a0a7c4ee887094db00fc11d4a6982d22b8a531c63515ad298614f82dc88ab2b54308845494bf013402381ac94b3246456a4a578a120a940ea4a5585c201d40834a53949e0b642fb823a94a32b7c3468e3283df21640d281ef0479293e56b811501420432283c4ef0a0d29362038a4b81560e62523c941125102c611680b10461291608c811b15dd0196077823a80c701940318ade9487020c03e822a947f094c19e89b718ed25fe2c0897e94731c344d2c61f109923964af892491c72b640b181df03ad1e96123823c8df72b844d286fa8563056c67e8ad919d225b41588d051a310c7618e88e2881b10343d2439791ca10341cb4519881a14623b3c15b0ecd1946479865085ef056c479828b05ee387a1a0c8f30681198e0ad828b0cc636021c3c8f3070d1e0e479878285eb056c17a4a3582b60ac2192c28b02b60c92157c15b055d191e14588f302b6191c734433f82b623cc145833e8ebf0a2c0ad88f30ebd160e0ad828b0b05192e0ad828b0c95195614588f302b619521cac28b02b623cc1ca8e448d230a2c0ad8690945f0a2c0ad86631af50d160ad828b06890cf60ad828b0679094e0ad828b04a51db6005876c8ec70c743b1452d863a14b23b2c31d0ec918be18e862e8c9f0c7432747bd91ca1ef23ddc8e50f750ede20683b68773103474f83b8944323947654a1b91ca3b3250cc94d0dd903e656a80cb07ce03e23fdc7fb15c128260b5841e940f088c1748a0385a60e624fbc1a9009206ba3c9c5391add1e3e3c9878f047927d616a839885b70b6c57140fb81f62c0c07c49f38df62e1437b49f1918a231c11b49ef93ca27b6072823a93d7010c147880693d3283c37f49e79ac20a146b149e587520ec457749e386020c1c11149e195ca1cfc55186e893bf221c2d289dd8e7e2b6a4edcc8d0d8e322a4eccadb0b4a05b412f49d795ba1cfc56e85530f8e2ddc3cd45598516056c67e855886b30d5c1ac8aee93ab255c49849d387ca0b2c1a849d19052273e49c892681ef2b5407b8b1101f508d6048826f046927363578e1d139737fc70349c99c6638d43578dff0eb5271e12686c909ce2712385c70b16f619da12cc7c70e7a09624b9c40912be0d1a294c51d0a52209c3b5ca291439002e0ad876b001625b467d400b85ea002a472cec510923b1a0adccaf02b632c218ecae311ca2b62145c28b12e62b5430a831c91e723cc57049c59eb20ada4e1c6590dbd270628984ec937f00dc27a89bd82b206a2029c053006a1bca15ac2b515c514962928515142d205e0ef8816937702b432f839c9373149428a8a1c936f323408e8c8a936b016c02f8ad712be2b7a4d7c2d507f20e8a47fc93911fd26b602e89a89357260453b49a9806e1bca4d3cae515461b8a362caa30b4e0e8a361c6c30d8a2bc24d2cb710a65014601a80510de5267628a84ec929f28a44a7499790ae216430a8a330351142e32c850a932b283c37449939466214a4c8ca2d04a107a642981e910a1263e16886f8931b00ec37944d395ae197c269498b816e08ea3f9c4490fe523be477885893130d8c11d497f8b3a15da4bec4ef15dd25ee77d8efd096e3b8477349798b0e17624bbcee71ded07b668781ed1a2125d65718163096a1242159cd610f0e358a12cc6590ced094e12c8253056525ce18e8045051525c67038e1c92df283c370496d9a1e079c688496b9cf20ed473d496984761ffc01e887492cf2b8c18f8b430951259676a8ee6907f20fc1fb49598122176a4a7ca331211252e048827b0d6925162d3859b0dc524de69b8d3e924700dc43a492182b208b248fc5810aed236e44b88da9233045c56b49139332240a488cd610f16358a2dcce790b7239ea486c135047524260ac8480920f28c450a41b98a6606e42df490585a61282481c7ed0e0924062928ad891ff1fec0d248fb86220c2c11148f991ea08da471cae31dc612dc3e08eeb1df6238a47ac001044523ce6e287fb1b8d237e25888de83772a8c32f844f03761c42476c8ed15c51fce11e86250fe623be5b688568a3f243c28f41398ff20a9a099cc8d191604cc09c823a91db0b4c2d748eb8a420cca474ce711d0d239e02f881a91cb3c642928f1a91c71d8c327824d0d920ce4273838a91bf12bc57747798ef208f2454c8a915c5237669f8d5491b7183c46b48d99462214a46bca311167214c5c28854915312bc28684a8914f190436f46bb8d762dcc35b41a590a2069442c48a589ea199a44fc6111476214244dc65b0dbd141e28384ec91230afc111425595b616940b686c0849f093c12a82dc911f15ac2cf8ada819f03340678222911b29045108a1c84c3098459582629117033406788089113081c10287e2910f166c2d386e8893f12841cc8171015a127a442c2db11f60e62104c2010412285a43dca411446287243ac1ab164a06c23c2cae50b3e13823bfc4490f0a1dfa438c4bd16ee1c02436c20303fe1f8a432c6070555) (ReplayFast.packedGroup 6 0xe8c03c83988dd7166c2d386ea88972b9445f844a97a7080c1be80a701112f460ab84b50901271672c8e730f4610343e08763049a271427386c90c9e3bec7758ab5168624de74387d90d4a3992347cd6f0d1e1aa449b4bcf86ea15d25e6cad700c204425e5cae50e7e2a74371460f8892189430788b2979328cc4cf884908f52f1e45f8ae0914738a44518e2a8aff15fc2ec4bc5927220744964bc39c5238ac13b89888f571eac3db8af09783001411e4bbf813a12aa557cae302da2aba138c27104d62bba293c09f0a4d2ef600b8011081d2eee4138939124d2ee614986e6976f38a42ea8e2a976b2b7c2918061068d2ece56a81150cd52ec641389ce975f28cc4138a14889b113457142eb90620baa5d6c52315bd1136291844c97572b944c08b7a975336341498d8a855f0abc67e8d04974f390471f88c315c124064808ae2887307dc21c8a08974b00b40d847e18fc221625d1c3e307da0f9c57742c7858e1be2226cae30b3a11325cecadf00c210041a34b9983ca07845774b958c861b7a584cb09162208c40624b9395ae0ff416c4b5795c60ad429182d516ae128a5c8cce90e9a346468d896d19f619ea55dc2a115752e3e0d08abb15c12e363e386b8971712943e387a697133a0c74286a51cca1f3a310c6210c3e0d1a5c3c6210c3e0d2a5c2c0930bd92dfe4f8863896f722fc5ba4b798b121b925bbcd610502358a5baca850dc92cee3e384bc8ee72b942c0871a887f2b8c2cd843f05691dbe3b9876f1ac2358c6ac8d4d1676352a5b9c939117e24c25b8c589150a2b125b7c011002e0ba416783f907311b9657286e117061b9250dcc77189e094a3dec85910b6181c30489eb15a91eee56b82e907fa17dc34b404988fe06bc0d480490bb50ee61dc87bc86830ee43dd431986320d0217ac2f51a390abe1578d1e8f7b286c3de4b6d94363b6a1c4c3b71cfe3a5a1c3c38711e60e247084a21870e383228cc3871c150ede28c8a20815f3a6c1db4097815e025a595c015165518e60bc8638908f21244234ae787f210245b449ad86ea2b9a489c0c9135906ee0dd8ada911f209448948858b4e221239ac73315ca1cd4393888e96471cc432286de908b062442247e786121f9a469c05b16450dbe44e836f11461e923f7c8d30fdd27ce4f98ae08c7b1cac31e86530dbd096612c8ada8c2f10941b982d30c2d21c64388adc8e9b1d9c3a64b69927a24aa338c72b0ce11c2e3858ada96cf20e441b823689fb1fe4514885089f313f427c8aee96cb2a1c3714b6395461b8a5b0c7330dc12d7e37c822296ab017c1a34b4d8c1a215a5a2c15904552d0e74c83b69683017c3794b3d85ae1ba2595c809131d1cb657288b9150e1cb44d34aa191720b5c543872d15412c9e2188433044519c63228670961710041f1489f8ff2227a086cad7021a2c2c087440d881a1eea03fc15900fd2c8e064818b1351018e0318ad8964324f45704b0d927a24aa293cad7021a2c34293423180e601dc118466b95aa02443354b1f9d062c665108e950a312c5e3da8704962b24e43494b1382461b1c56b426184c22b6a588c081010e08c2584c07d010608c2583cad5088a2da42f64b058e7a1cec11b41338042007c6468c8b0266048c56a89db15ad2c060d08927127a2b8257cc07d15f12bfe0d082f112722b8257dc7c715ad2a6e54786ec8fa72b7414987058bbe2e0437f46ab9c2a220470946398be61fc4382454b8d1a2b7a2a0ce29169a38aa1b5c89906d62b7a1cbc7d3072d08be56b840700c2043a03fcb5300fe1b4c0d0c8c315c101fe2af85410bf2152c5a9840900fe230c570407f834218e403e807f05e208cc56f8293045e2c1456d826115b108be31c892700fe08cc14985f915fe2c0456e41a18abe15045a9822d051e08bc041826f15b60a4c56a8add081217e4570893d0dba249c56f81a1045e09bc56d822d051e2b5456e85f90c861cf436f89c315361024116822f10c6020c15286ab0211068657d8b810e76177c0d08837046d2c1656e873d15f52c0641b84a495ff2b742ef86ff054a2e041314afd94e61666414859895f72b7438082a50f8e2b6456b806102112be6041822e8e372b942b68b510e352bde56e87c30f5a1c0257ac95f127a24c2579c81f14662872576c1b1161206ba368c11d0da22b52575cae3096a05944b34ae98e56197445340fb81f62b52573cae111861b72098c8df026204dc2ed4ad381d608ea568c22d00fe08ca567cadb1a961aa4566cd551ad52b2e5718515094e2d145564a3f95aa318c51f4ac9810a1ce20d9c03d03c606ca563c2d7106e1c122ddc26d0b75037625080dd09512b16572859d03f615ba561c8c9119a08da338c8cd0cba1b7a337c66f0ce11a866b08d630d421e34578431b8232046c18d841492fb13c44be468f9ae21a3c6a58d548b1f24e445f89d10b1e08da560cadf069a2d041a549cf917e273a55fc2b3122208f255ec8bf157724f4493478f9ac21e3c6b14ab98096019c07941f5927a2b820f9c1f303ea2bba55bc0c70192088a55aca1b1db12ace16a8724908705442ae856315c6210c56c4ab18b1e249c41484cc955f2b8c28a84a0955b2b8c28a84a89557024c3eb4aa9820e2c740844843832a210a553c93915c12a9639f8aa1954629da54fc39f16820e7254dca7915b12a6656e884f0aa12a563e3867689bb)) (q (ReplayFast.packedGroup 6 0x24b22adc1ff0abe156a666c04500862142395c72b1385332e05383988c1b25243064cc98e7a142a12fcb3504bd059e0b386c0998f1cfc25e4cc58a763502365c6cb1792285a661c76b143a28cc23d4cc18392062c64d8222997f14ec3a8491f9cf239ec4b587a4922b167c48f47a5922a1e9265ece33188a3962196c501065a06a21b1ce2906c638aa4e4c9c9188931465428c509977313c0028abe985735046154cb9800a18b2657cab51e5e32ba65bc3191a8235fc615cd4b159e355461545ff87460e7c16485fe996b2a1453b4cb39afe0c62046c08d0de901961d1807900c932c66308ad515ae31dc4ed8582995f3bac77d8cad8c9e271a655c12d15dd17b62f68ad4995302ac36745ed854a06f414e886315de06c409686150bd9156e101855b194a088a653c1e3009615ca652c2cf0df1328e2c681450745328603c83e48aff0a442bf491f964e247a64fc58102b21404593847a993b14046194c9b81a2029c0834959946630ca306c4490c1903ee07b8ad5007a256407d4c9995c6145456c4c979cb639b47278b88992b257c3b441ab851a06aa649c0a10219324602d80c90fcd0aae11b861f05552436097890c991f0a741704c89840a202a313c627044500ce01c8032990f02ac55448238b02208a3b4c939104e24c232dc65b16451d7e3af833f0ed232163578dfe99070fb42ec4c818eb61da263fcaa915ad2d865728a8716c131f62208c5298f7184c5ec4c7585ae17ea2decadd0e1e1ccc37f426584ca16f2639c09f047531c60a8841e98df2d9c55e43a9814204841d480c498db29ec3714c6b86ea0fac42e441386ea104a633c73d18cd31a656e870f0dfd2e3e1ba8b8e98bf016c514881f18bd319e32e8b948fbb1fc43ee4c658c5e271a62fc98d0de6317630a8c5b92921fe44284c5992d608ec62bce79075e39ea62aca29103e287a625c1ff1895272670a8adf1c1238744e44395916a0e52629c5ad12612a4673c8e7b12d62a442dc450b8c86142a628c7f90b7d10e60a68438985b0a4c3da8c2c989f35846078d62989b2d9c4ad89309897053420f4c4986ea1382306c8b30c1a1892623c1650de12e9e0ac8ba695eb20c457a4b07960e17b430a81a8809f00d40274c119cf20eac73d46c98c3e2192313c40f0c4d139e36484e68af315e42be8aee975322d44ad8b68974f1624542847a938b0a4c37f406d8df201b41114793982227120adcba70f26313c0ad45598f26313c2ac431d98220c723b4cba70ed10bde3c98c4f17520bda331cc4f0f26198a3cccba70f31146e5d3851a864b313c1924647974e313c3c98ba90c8d1d7e62787930ebd160e62787930b05192e62787930c9519565d38793189e2ea432a4691989e1a42517cc4f0f2628ba129cc4f04a514ee3c9853a8edb1e4c3b6400b8f26002c6998d48849b304412644e79822139a622cba71c91310e3c98d3098831e4c6974c3d974e392a024c47f187a012261fc5890b021b8261ec48d108130ee14481e1035d1a2e4a486150d1530e62f28638872b20c41ca448582b216042424b3995ca15e42c68574809f013c379477995ca15d459c856c8eef1ddc3bc4c37927a249a61ac03b17b130ce0ac858108f50e5649e89d4867f1e4c5d38c4f067e1da46098394938f30443b289c6986321244ce8ae2985f14e46a54c2d82a62bb405a8232800f001c5774c2b9ada34dc3a84245848a1752016c02d06a530a657288bf0fd12abe2d28aae984f257c612c8311251308e13e8aee8eaf1d5c18c4c2192be2f1260fc84f109930765198a14983728a44c08a14906b1f1c3938834809b00bc0268530983302140338ad2880b10141994c15982e305205bc0b7016606c25f3c7f917cd305e57288bf16c9305657288bf0dc616240ac822c9827384c2a08e1498232b8c7a085a71e85137626e8ade883311145b58418981f0a14140823a981b063c56c480b829e202a3c9cd2503fa349a3a0cadb1a9a35643c941fd95ba1d040fe8ada98172b941ba859f16b32b945ac856a9653120c594847e981304a40844a7d929229f2603c2cf044530162cf8bee98070ff456b485f956a3baa0c9c19310bd30063ac865096370e8458d83a2959b34fc5664bff8b0208ca11ac15904692ff62158581121108d61478234868b313c56b8c79136e0d120a4c151029128fe4f88ae084cf16ec133433d989e0cf451f4bfb92722fe6150892697ef1464710490989ea24225fac825105608da5f9c22317e302a41cc4bef885617341ba891e96b32d642b84bed8e5e1cc411b4beb88561dca5f4c3e504f60d6219ec33d04a6276c63c4be795c224e42994be58f6a177a53ec60710ad243e571880905aa29f2334c0a10cd11e961d7890f0f492f8e2d2894509922b6a5f0c0450086215a249c0ad0156124c56d4a4b8b4a292a526c2d50b4a29325efc0a10e7123ce18c8d6b1afd0dbe714836f1c550f163ed83c505e119a61da8738876f020c11d424982420922145c16b0e85056e5d483b702b623cc14586691d2d0c665d483188ca32ea4328432f97520cba3bdcba90ef50b7e5d482de867f2ea419f475f97521d7a1cacba907292f764a089308f4b1e9411d42c5858a1be25edc42d09e613b25ecc0d300b61bca04ecae305aa188c04e84a097af103c22d4bd591862b822d4c8290b5101c60b684ac80db01b4038839880f3) (ReplayFast.packedGroup 6 0x335e2528bf5142d015e56b811700ad333e101808f0459332e15282e0952b2b6c32f8a948df316042b642c385861be2655c41505c130d614986fe860f0c1c61a409981a2023604c808c945f062c0c482228ca328bc3284c35831630d2650c383083a2c9c24646639ad61d5a18cc66306310ab61568ad49913162424142658b3e0992643c95b0ed124862c0892098bf14ec3a74c4d9272209c4974c45904e256c4984c39927a3132608cbe3173d001e60880070bf92c0e0d78b0303590ac61588c40985701144594b9197223102601ce3518892f8e51487150e2e2fd46714b598f8e33825a7c2a50dcd2c9620a810c96471c5c61c84a495a72b9416b8b60863b2ad418e490391be240a554c84908462d82528cae516f21b924accad919fa25b419f406980d20e8a3dfca2d0f7e2862499c2d51941240e2bc8482825332340948c8a9027209c4c0876a9017101c5f847c582ee2aea241c483164a11f23d2c93312a224ba0f9c1f304751e6e3e287008bb312943af429989fe15f41f682990bb11d7e3938b3a8eb306244054729822e078c03d47258cb22c8a095c12b195517b638a84a517ea240a2dacae506ea2d622c2c24717850bbe1778ad684430884328450d8c5a1d7a243c48715ad12566438ad6891b0624644448b853e041a04acae506ea302c40982070129121e055829f155111fe4188b9e88b31f1c3cd41ab83c206aa16ccb6d1dd5088665f87588427163422d41db99d22b6467e896d199d04fe622854114a10126571804915b62b642918adf03b62cd464a8ad7015604fa0edcae315b201242918adf04aa325456b413f853e2762036ce1d0ca501265718add00da1cfc0a58159090e12242a1804917622b6428685230a422b7c40f8525146611fc24a848b027e01b456e873f15c624040ac804915b2148c56f881f0d9616042c486e3152e14945118a2d12922bdc629413f95aa0a3c08f84590312062c0e38b3105d2069c01e85b50bb60fbc3948aef04f60aa208fc4bd01962bea024cae315ba01b40a58159090e303438b8ad904261434291852115be16c4668804915aa047c64a8ad5051e150c0ac848915ae0ff45228cd3096a061c23e822104f203e4577411f8196325456b404995ba2b64036873f0e2e2404571814b02b2121c2918adf103e04fc16b8cd1042616c44fe85210a1a30342a184891292076c5bc8643172a18ec1ba8b4f009202b4306824707b22b5c08684150bda0b6411d811f0919150e0ac84ff0b0e11ea246c12115dd12262c284b108f9121e4808849084633645798ad288b32b541478159035e30ec5f18b988093140402443db985614e46b543bf8ac6150c11641db82b21c5c1098999094a27f4606873f16f2300c2d8863b0a462b7c40f8b2d0a1a05645bc8643172a2b5c05683990e72122c594847d0a0213fc2c485850c1a27cc0bf866907561e943ff81db15dd084e4ef8999091103ee259841501f5052e48089810ed6207c569413f84262562036cae315ca108c6738ae315ca108c480806d181a121a036cae502962b8c56e84230b3624040ac858100da330c1ba85c30ade07f410181ff027e2b8c57284230b0201b4661859b0ade07fc101837515b2148c62f8ade827f335c23e8a330a02122c25984b115b2148c56f881f142e1c5c1ed83bf15b212c4246848b02960ff439285b5073201540ed8531027e040403d803504460f7440c43bf95ae0efc4a487c719be218c6658458877f2b541df828f103233940d84ce79226330a672c0370445332e30a81b087b71ffc5cc83ef00f101b6572858102b22b8c56e84230b36332c661847d06ea0f6c1e6856f091612cc2da881903fa07fc0368079006a1b5456b87c710c62b643ff887498bf0f7464a881915ae088c4698c5f15a9338e2f98a1c999728a44808cc306ea0f6c40c8ad90a462cb456f881f143a2e7c4c18717094a2c1462586d5019e2b5c2858ad4998724e4413892698930ff46654a1b9cf239ec1d583b315dd244e572859b18910f2650d833d122631821dfcad502960efc1e480fb0b6a04d609a8130998328cc59446f185021bc25f1c13107ce03ea5bcc9990992142c16b495996f2330a244c48917c6162423e45b58916122425a8064890f209c2328b9f12b1084e3b58959143904f66c1832e80932b9456b861707fa012439f813d097a2b641528189198104f630b83fd009221243e98b29027a05644fb8ad90a4230ec109404982b2303456c850d165a14842178c3b042609540fe80488427056424a8ae50e7e336467185b5165211ec11d848b0b0e02844f2839a8093056424a848719c621242da847b009208ec109884080932b6c0ac84950352012401d85ee890f056457286e1187e2e9c243847899c719b42598849187e11e2670c7270f621c022bfc3b50f490fa62e183e90afd337e6648cdd894a2ffe58287c709792eb60ac8bfe95a72eb456c4a038b36088c2078a0280d301e40348ad299b734646204b9f942e2e7c5094bf385d22fca66cc849090e1b942c48478892b12542448b2896eb2b944c08b7499af108c6194bf186fa332a0a6c14d14111cae1be8bf0890b140424246458c8a1caa66ac40f1656088a329ce3318890bbe14f82ee8c77194c31d4cd395ae25a420a8c9299a324e41784ccf8cf614ea54fc1ff0406088a496c077010e2a7a2afc409079e)))) (q (q (ReplayFast.packedGroup 6 0x4dc03d441f8856107a40ac84d00c62b022c6cb9711820a842cc8600883f050c20f8d4f09d21dca20fccc30286230c45e8b971182213c20f85811aa62b6c12b84590e762d9a23bc8c30b02354c56d88c1117a213c12b85a908b1107e2c08d5315b61fec28e8409123a257c23b8d5d0b8e170440a84590fa6116c3938b050b1a08fc6ab8b3f1a66107c6a3823b12960d645c3884c9aaf16046a98adb1aba11645828d57147618026abc5811aa62b6c2e385c1102a11643e9845b0e4e2c142c68609109a214442b8b8714660d9c1b5836d1a8e355c5774d5d902a1dca6abc94b0475354e0fd859f08b510162cb84049aa334cc56080e104c9353e0ff82030db520560fe81fb102a21c2132c26515b511de06b80e10bad107e2c08477057e0b042db8ad1199e08ec111809b032a107a4e8c73b13a216a45fd4d4989ee199a5ebc1fb0b0205242cf8bd69a8f055c2db80b9090135060ca81ff02d231c2487cae30b36243a69ec0d701c20d4a293cad7022a149a0a1c143176134ee56b8bd30446210a69acd3515c534e606b80e1069134d60b184b512cd0f8e13683e29a6334c41a3449595ae101c24a4d3380b20d6c560414382862b5438787b5171a2b6c39f86fe96df2b5c030859f05de02ac5b786d497b70afc5ed8d2d832a088a1f1c1570b6d050e1ba842b171a2b6c39f8939061e17343fd851d0e1e28c4413811f02860c3c45f8c8715ae10040308ae31a5a0b9a0a1c3f907c60ca442c8ae312ea188c16a859b00ca01641b6835281cf01842008b9d11320d4a06fcad70aee16dc0a18c8f05460b8407380df045934c605e8223032e025a697c7330f5e1bfa696c81f1172336255fcad701962b5c14f80ab07fa294a451c7b10dfd1e467098adf0f2e1e447148e2b1146388444e8519157e34ae6b5832e97831e1c5e08c0e8af7061c11d42279092284a10cc2270432116a109c57b0425073e204892881f32b6407c8ae30a46207c56f40f995b203e42918ae281f303e445a81ce99e726644cd8cd68cbb146467941cf81f2336456f40f9904e197402480f91466240456e8a1d039e23042528d069a5328a440f8a1c979322f446084a5085103e656c80f90a462b8a3a7cad1047503e64808add0e9e22f432e88c1094a03e456f8bc9106210a46194bc9917a230457dc4a508fd269e3e187188beb062c2fa46cb8cbe1c4232ecad90a2a2b8a07ccd2915ca22fc4808add15ca2b6c39f8ad915c601245ba85230a421cb455189a713c22b7c2c488491332266c0ac84831792150c17584b50966207c3658cd7031e319c32e8ad5051e25a45218091045609ec14288df0e2203e457d4d2995b21454571434595aa318c1a24d278036006400e89689a4b38dc3cc4cb198c22b5456b8c771962276c691cc010d522b1a690c25303b5347e57284230b36116a68ecac70b061aa46004d1b8ff230ca68cc7f910a1216e3fc885a951b0a3c5464d178616329268acadf1c261a346404c6b860a31aa003ce7b0766001a366c3e70d99344e1f388de9a1b252430384d49a17326c1114d09903e1832641cadf1c2a1abc036438186160e024dec08d0445161e14789bc856f161c641424d849a0ada683c827142d340e050810e851708141454533837207bc29941f3875e07ca680ce83015d33fe64b80ae99f30acc3164b0b81962c2a64cca211c412dc674280ae8b0b16145db45ab991a16ac6454439832210e248bce1515be38245bf8e1d1bfe1abc329474f99322dc20b3cadb0b3e08140b3438b95ae031c3a7433986720e2a1dec3bd122d1cae2cf872a99ef190c2df4acf959e32ca156cad51292181c15647dd96b615b209dc13b15dd19d64c187dc84370a3c10d867499eb094c33d4cf39c4233c671b8c4299df393c3e84b7180922dc456f881f19b12dc6571852315b11e3e02183eb01e90ed65b885be8757194c60188a30eb61e3c60041f3876a0eac0f94ced9bfe2dfa675cbd30c4d339e3218afc809f013c1114a8f92ae2f123a7c0a7021d0f6e69b8d3f0e9e0f6a545ca8b151e16b2656c803111d30f67398e86984701542ed4b5f91a62d7a5f4c0ab02191b3e36a86ce96ff19843298c030d1a38543ad4ac5884616045624ac79a6e192c6008c2f0ca1263e2c5857b0add09e65f4827906b118ce6b08d630c66308a3e6cd4b067d19e65b68eeb096e3bec3e68cac87030e044c7441b847a106c33c490f8026003c487482182ea05ec5bf47c582ea05e4563477b82de1f12364c8210d910e1e3bd838685bf0b7c1c347838ef61e0a1a1c2df0f05093612683428673093419c4799987a1e62672cc3d1cbd310e61e8e5c85eb0bd462142af855e310a197cd85065d310668d8c408b4f169c5714b07960e2b5248ac1fb12292cee59d8adc8ebf1d7c56e4bff97fe2b72670cce115b905360fb814c98a331445704c9b99362b5a22cc45915b930166708adc916f22fc57a47dd916e1f72557caaf15c51a2e3458ad4971b07ec6024a7992ae2b7c204895b14f20d2a5bdcb8d15ad18e60ba8638965700445954b5996f62b92322c421031a13d44ce450396b22b72246c8c10c8910ce219848c8533170c14c43e98a060fa2019c0c90065106620c8ad497a7031c5e9449189222b8a51cc8211471223e462888e992f325c5704ce3807a045c0f1805500f5336649c89d4991f2b5c5228c8f15dd) (q (ReplayFast.packedGroup 6 0x31fc086829d0236045c20a815708f611f4062897c880b051449c851d01c610ac51880df113e2b5c03080970e1e141c276882709e613c420284c5194a2ec456b80610df2138459c8d810b2e0e4c647861306a60d9c42944c581922ec465286f8880b31fc15284bc871722d454741478aee13720a2c89f080e2b5a080c1fb15b503162638147028a131420a80c50475038e44f8ad70856025c0cb819519d5037e44f8ad700c21c3c20080cb01be1ebc313818d153204041ba842b0b9a147427684f115ae018404b8b0b01c63604202838a81bf0dd42e6851d134210ac27684f10a0e227c56b80cb08021c3c03080971616037c5ec80e305c20a9425e40df8856345c1f3858115ae032c20085cd00c233ac54f815101bd268644f8ad70856025c0cb819519d5251e4ab8a7901b22e7244fc89f10e21f1c215858112722684461894693432b6c49c8d53117e251a44fc42b113e35744cfc8bf1775227e3878459171a2b6a313cad700c22d3c170458d869615de06c83468aab0b2c256452f903e14ba14bc70f052d11d656a8ce708a90a5e14b87af0dfd0a5e14b8a6908ea2b542e6809710e20a94215851d15c635046618ae315ae230c5958ab7179a25d42cd85b1082911d6215845915b61b6214bc577134626844cf85810856025c28e862715ae0a5c3138ad70856025c0cb819514d233ac56a429789da2604506898508c613cc23a889f0b1a2b5414b8cc312722aac1168d1918f62a7c5718d6905a2155425546278aee26046be457794561bfc3da8ad50aee35fc42d8d7f0c4d29a63da86fe86530a94194485b95ae32442e085c70856025c1c546278ff224e456b851d10b60b5457145779afe2b5c03085810856025c28e8ccf117e29a445f8a8500c2160421580970a3a0a4c3da8ad517022a1453b85a70b0210ac0cb81950c4e103c2bb4b8189da13cc23a87f91272209c5558d19045a184c0ff8d810c4d29a66c184ed09e61fe449c88271702346456a86131b021b9c15282dd14d233aa667cccf0dfd360e5428a770b4e065c0ca8627081e15da313c2030c4d333e6bf8ad700c21604215851d05261ed456a8ccf0856065c0ca8773012e10ac1018626999f13b42798475199e24e44138d190c2636043b9842b012e07fc3134d8181921bca6bfc42b08b22b6c36c4d7d885635721c5cae315ae018428e84070c460274487862706360e2a68bc3731a2d1e3e56a828f0f1d35ee0fd8d4a9af3173445a86dc9aeb07f437f4d738812100412b427986aa0d6c13c4d7185460cca51cc2cb06aa0d4a4a3c5cd104e249a48bc5bb06ca09c242dc061080e1de240ac18d0ffe0772141c8b505050d763db894684ff0d8c304835d10b509e613f827886c728e440a42778ca6245c1b18277189e30026b4cae516561be654f86f8913f252444f441f859608ea04bc09715ca107c41d830f139d107e20f842115c5359e2108ae29abf2b94399844a923b16ec48e823a883f107c36c4d578b4a355a0a4c1f70291355e16a8070818b02440624d3d844617bc0a4441f8e1e2b6c6ab8d5f083d287e3da86fe883f147456b840700c234f404b8ae50e7e1fec57182d505ce107c56b80610a3a101c69e809715ca1cfc4ba8a1f15ae1cfc20a811f14de2f3250fcad50f6a1bfa20fc6dd15aa25d450f8415071634b420f8c91044619bc25e4d6582d20ba26afc09715ca2b6c39f84589aaf025c45f8ae49aa30a7c56d4b6395ca1cfc5b141eb83d608ea58ec0590695251e4a38b1c96cb2b943998b649a9f014c11d4b818c2228c44138850963b2a04376460190521802560c05f0bdd2a665a78106943f1fec05e82bf083d25de5128a1e8fcb08ec1f2805906a5107e49c8bda8287271c0a1862e8507256c369414395c63b8c25b8976812f050c21580970f6a0a0c41d830f06262f5c49e8adb124e1dec45e884f15322e042ef4283812e1ed42c0842b083e2b5c03081430a3a0a0c38786ff0bbe07f41528b8115b635444d68d528507025c3fd89490c2228c44138850812f10ac0a180971a9e13a43b94097883e2b5c56a82830196018428e8097057e2adc121870f064624e44138cc3158224a415088831099025e20f8ad715aa0a0c0658b1d092a2b6c5e9840700c21fec28e893917b602f455b8a310486163449382f1125616a443882a5012e1a62141c42b02860a0c6a784e90ee50a0e20f8ad715aa2f4c203842b00c2147469e87e5057e32446968a9f044631c40ae841505051f9656a88270a3a107c56b8bd30ff6018420381430fca173449c8bdb017a34b451888510c261bcc11182430b1a330a696c1971a592f6e1a38353103a226447747e597a6101c2c0842b00c2147438d87e519222f6a3f2c7fb0a3a24e44138a310ef2214405e86130fc90ca60b882dc85070ca419580f684ff0a0c13f823a9a6705841344d318b7609a2422c1ff10890276571859b0139125656b8061053e125204bc0a11a62065404b4b978f562e1e3e186e6916322c45784aad82c62ab23f2c1ff04061f941114b0182c607723bcc34706a6207444c88588113080c044441f8286107c56a8779170e17344138b00970f050c2158d5c8ef3160421587b50ef217346a98adb0f8e177c438870d0e122c1441b8aba8ef31de42b68adb0f8e07f43804b0981ae03841a6491d81222c2220fc42b083e17340a18d5c826f) (ReplayFast.packedGroup 6 0x2a6641584a510c92a3e45a8c86938f271c5714a7992be095a53ac5df16fa12f2535c28f02b2161c59881a686530ca40e9cb3103a527764ee8ae485730b4c15c4a4795be148c03087e717691b4e20483f90da5099e1338ada94572b9446589dd96c62e844f049d190922682173cadf07f20b9a4e3c2cb0899241e387890693872b7c20485d7161e0d3a4dfc40907fa24a24d1c2a5053e2b744ee84bc93432efc25041439dc62db47758142933f347467c8c00858f1d144e1415d882a0c6c0ae427f95c609fc11d42bb85760b1a228c23b058211424c8c40912ae0e7a4c4cae30476176c556497d9d0a2c624a5c26d1a65149e14f8526928f209c539427186be09c249dcad90ffe08ec0b181d884d305b414f8268923b018c3814815885e08ea1d9c8bf0db907ce1d981f282c3058440a473d831a1cf244fc89f12722b8244fc89f117e2b82458c4a51145227e2e68827124d216e56b81151a0519de57181df03c61ffc1668676909f2b7439987b114ad210e56e87a90f861c02385cadb0f8e1c2a41ecbb515b1208e14482328bc705642f14817903a2dca14ac29515c9031645f80c515c91f9e5a3834889c71fe451484e28c1f20743074081810201cc1cf4075810a01d41cf474196ce2fe2347cd3f0e82356c34747df904e291a3eacad50c9a24f4222475789ea05643ff818d16051cf627a88168e1316941d246c18bb608ec2dd8c468d5b28cc51881ae8d372b7c16a83f9176a029c47d42ab8bca0aaa348c3f90cf30b5403c410995ae028439c8085021119de03285ae886f2b8c1698437155d194677d864f138d18e625287048c4f2b9445f86e08c43078c01e8874800f001c73c4613912e2d322c7cad7022a324a2bbcd4d0ca1122e56b80a50915051604781448adb17bc119453b84461f8c5ec450795ae31e44db869089e310842ed8908885b10b469e44ef8f021dfa08ec409015a1a6c56b80cb023a0432275cdff1a2913760d088bf0b3615d20f6cae1118220f20f5cd0f1a222b640f681ea89b302b43568106898f0a4c5a244c595b605843604477852605640d444758e7e1ba2202c941119631121edc28f137d0e4e3dc8a7f13210e36571884b0b5d049656b85db11be015414e812505c10dae6318ad515ae31e44db8ac682873b8c76b8ee71dfa050a1b3cee30cf22b8a1b1c93b15350c6619e87671a0a336c33d853b07b634dc3258319185e1d5a1a5c1fd10e10c4e5fa8639046d0c362cd82d510161b6a029c053061e20ec4e78ae50856014c1868313061e20ec4e78ae5162a230c27486f885df28ec68c42b7822a105414bc0df05960d2214ac59d08b509fe2ed815d859612aa0a4c3f900b2017c174806481c7055c25a847c812f2b9454280e280a7025c0298ae5117e330a04bc70f02ba2b5c03080970292014c572815d15ae29bc20081950196293c5e6827e82932b543da8d671a2e1c1456d82ef02921b5213fc11700c21474571842105aa176c4ba87d509560d4c20a85a106c22912121c81d19b1084e45688b0832f0f8c48e415d95c6108436c815c832b13c42e28295056d05760298ae513ae2b6a0a2c15914e9038e3ef86e0818b230c45f8d5280a7031456a8145127a1ed4029861103a2057407188c31985038e2c0842b01c61c146a98ada82bb1c3438482a108e9051621585cd1149038e3a3858e818b014c06280e30e4e125456d40e3818a038c24a8ada81c7014c0a289390b52038c461892681c7014c39f8581018a07f4215856d10b6014c0fe8581018a2b5c203842b0b5214740718a3112721cf439d814500c2025c4948927117a0a84427823f0c1221343e98ceb1166220c63881510696057456880de828b16040628ad700a607f4215851d0196100449c8827028a1734215858100a607f439f871a828b2b6c14f814907c62dbc2938057116a08ec4a3893081bf0db44c440c5818a0dd44618cc2818b014c21580c50f5e1cbc39887350b9a16645fd823f0e1a090a062c58100a610ac49c80c5028a014c06280df081214742158a31127216040fe873f13a216a439d873d08b615b410988bd0542165c2e0884f06c6182442687d30c420b240ca84f304fe0d646a3894b07c9065668c88b306da0d9c1b58aef129608ec26c8d46828b2b6c0a28d5281c706540cb840f01c5090e3828adb127210ac0628bd7028b29ac55840e380a60314275858100a607f4215899f0ad9037e49c842b125622fc23b40c58b0207f421585cd0ada1cfc5c68ada80a7014c56a87b50e1e1bfa029c0e30a3a031402988c301be227c56b8061071a33441a340e3818a227c56b806118fe0a9443840c5913e101c56b405381c6227c56b80df052e10ac04b8939028a1014062881d194a131c05680a100a62adc1788257048622f44608883183e0a82029c81d127214742158a3115ae160403084c500a61f9c6c0861310a622641a982c90476055c26c847a818b10140a2889f15ae1604030842b012e14741a380c5019221c41528c7f072633ac2ad884308b513162158ca5092a17042e3858115ae0184675855b1a7613144118c710426169c2778171148a332c33b44c795ae018463f82a510e1051e0758352818b147444f8ad700c205140a384050b8e038c2c082970856025c06284c7165211ec41180b30142353c67544c789b21012262cca51a76156c22d40c595ae))) (q (q (ReplayFast.packedGroup 6 0x30260948cba97f32b7c709868d00d92e061d98b8115792fce03b8087073d2fa63e187a697cf190456b4b0f87f22c3a34ac93d0c9a1a525f0c83b1062298a320c7b1100619041634a198f7228625e0ccfd15b233a45e04bd587ca0d4a586c8bf16192da65ea8b6915c1145e28b8ae484b7169c0b8825b04b12dd61ba837916ea2b82077c0ef0fc915ae2b58ae111862f125eec8c10a15077602c81e303b92f5e56f82d117692c7656c852305b9135e42484d71839274e56f83e50a462c744e9494392020d42376ca270f72250c53f86ec979f2b7c70a8bc30f2d2e6e4948b9b124d1aee35d8ad6978325b418c4b0f95be0bec5874a518b12294222bc94908ad2efe56b805518112eee2478a72933b13cc4ce46c98e2e1b2244dc8d111352ece4cd82d70986226a24dc81d09350b0e15e82c28e831c543a044fd8c0e13f2162c2bd05892e962c489449727074416b4b8d859e270a522c83114f1168e2d18ad89413054450442fd886a0bf225fcadf0476037c16585d689772d0c58c836787720d9a18dc31b097612fc522455195ba1c3c2a84b8b904e306a482c90515c52e0641d8a628757387432983ab1c55194677587c90ca1178e15f85e296fb032c4924b6f82a2005c54f858115a12dae2d8823a96c72f8442c8a331009144e5718513086a188a5a7cb270446103c5a6c2bf1949111e2cd8446968f0a8466845178b36145a599c169092116660b7859910992c1e57285c9179d28fe56e870f08b105060498a3f0dbd04ee0a0813a95d7058c11d4ac592be20745ee49c1916a313217ec4f705fa270204bcae5118a025a54cc5f318a92a0e57184210a2a25d456b85b11312105453ac055022129a618b88d294c72b7c20382d51769292e49c8d18947b2b8c2ce842315d5274e4e9823a84bf032c07b425d84be097244ec1fd14790eae32983ab113a38a251ec5670dd110b6152842c909b1c34426482f954628f233ac82f0ce91f7657287dd0ae128f645c89811969287e30a832b10ad099630e86368203040413249f98ff6346a4d9c2d7120d265e4cc82d70c3e1d2a4c8c5a517e5263e4af881693172b9421a85cd1225215642a8858840f123c572415582aa077c581405180a2088a102c205040e1b6a4bfc18d13390b9e53182e692f32b5455b8bb2929b2f4459f80e292371bfc3808ad9054a01840c782dc91cf14e44888ada8c7f160431f8ae48ddf1bbc4fc89b285eb0bd468782af146a33a45998d1085e72b5402282f2902b1ec440a42b7856e2b7a454ccdf15b9228e5eb8ae4907f22d461c48038e7e2e2a3f5c8ef132d1f160fd897e85571294155453b9a5a14ea3dfc7b1185918e631c8adc84ef09dc56f46f98df22b923c5ca1f15b9086e10d8ad48f0b22d4643474b82de2a62277c21509dd149e2938ad6898f1ec426344778f6a11da1c9c94d07251c262918d568e0b34bc56e470394d22b72121c8b504851bd66a98ae48d17228c56e465b887a35022d1c2fd1a9113664c78ae4888b2f9c570442d94ea2b72163c8d5058d10a615284d886bb28f41ae43818e0a2b7213ac31111cd09a63c58bc0824f2a0c3df40d5958a2b92061c43b070102ee45d8c66811722ec32d408380861faa03ec07d0b4a2b8a03ec83b15b201f406180d515ae0f7c0d483cb085a0a7c055810700c2111456e80630b260f4c134808301162b8c0b685db1096090405d890109460b342dd40bb90922b7c2148a1d0e2a1c5c252848f100620fc3e2408b95ae06a4216829f0156041c0308adf0116164c05d80830eb2018456f806301562b8c096816d0bb608ec3ff88a911da16bc248824704ea055411182db120214840e486f507ee1c0c049844912362644368812715de13fc581841884d32b5c055826915c5022e055870f120e1d2c571884912021694045444581860f746054419888a0a4c58340d581860f746058ad915c605b42d2883b15c224e445f853716ae2b7a061c3cb07be20ec061831115be168c57040c387ba0f4c2f780d50f0a17bc061830b15be0f2c1e983df0831168e56c859312be2dcc0fd8ae48b2732a456b44558542325218eced10639106656c8455002a2b6457088bf192a2b5c0d480ab08311156216895f102e2b82216cbe915ad106657185a50e120e3404285da812b011407a407d95ba0c5c18a83dd012a0c5c18a85ef00f906a656b829f168d04b657185a50b6101f618b831515b201f4009842c80fb0c5c18783cb07820f741e983df10761f8c29e80a90dea2b64049898b021a01f456b829f15be2b5422a8941031a2b8445f8cd909ea056461d81a905261cf458381af0f7604b40f285a30b2625e457741a988321a2c096857303521ffc14885f70b46164c5cc498b95be257c5b98ae090070b6c4018a4b15c50ede240898b035d022e2d8826912ea0eda015c0d50056022a018c35100620d1a5a3cad701562e4a23ac47515c92d165c480ae96732b7c49982d506a12c3e1f2834f95be0d3c587835096631fec2414b2f9dee3cb46324b0b95c612ac59784a693ef10ac452426d84da061a35bc67d0d6d20563da8c2d1029262e4fb898a94c70c3c56f413595be0c3c585413195ba129425e82a50f8e298a097c131026a04bc2ed4b29998e2b72585c51d17392ac656b840100c22952557c8650c0e137a556c169044521565b5885495371ffc11d8ba503a9) (ReplayFast.packedGroup 6 0x16f456e450b918e142a2b8c57115c9258e0088962913b212444e4b6f801e2dba3a5c1750e95256e4ad8ac31261319640e8939054214da4eac81d13a931762e68c6a9777209c5dd4c5595be0bec1724ae991a22ba235ec76f0d790b7e09e82de8d7b1af416f4c4584a61d9a618c9810ce5309e21a897e984726642524c0382da2d5a5ebcadb1a961aa460e4bbd95ba2e463e38c04971b2b5c1fe863500aa06240c58d0a96c72b8c56f890f0d35206614986fe8e87202440c464b82d21d0a2bbc64b0aed2cde4a08b9a8b7b1ebc2de448b95ae1004245432995b20a940b8832889db13d40c984ec964307ec1f14105820a2b7a58bc83b120d15de691857689172b5c030848a961700540068a9f02891dfe11d84150efd0cce15185970b920cca05cc0b90b6d2be657c85f902192c264778b62959b29c41db4abf8fa22e2255ec375157d2a6e4038ad894e303a423d437f917e0dfa0e9cad90a4605b4506829f00c2074a530c7270f522fa2527cae505ae112a12fc25f15a923664b68ad8827f320c09f86528cf72fd446c41ad960619ec0d6443995c610dc21c49bd85d226f203acad7014201d40864a1f808e29c214acae50b02108c0fd8294942720c40d08b2112611d6e3298c0318261d6a080c35506b60402506cad900c2148c5304a05806a088a4fdc52305c9278e57182d1089926a657285811a3d1e3e56a808f0f1d258e00a8962934f080c54f8963857e327a3a2cadd0e1e22aa285c7450a1524ae56d81e9134e1262488cadd160a1162457c3050b9a13b2455cb1715b9132655184c90dd11b465c68ade86df323464581330da20dba450ca0d124d1e1e56b83fd023e163a139c78704e62b6a42bce79121639ea422c9010a2a2e7a408cae511722d92400c30704450b760e982dc8c3b13d430e47959c2a2b7c0ed8797190a14623c6c2c10475194655a86508f13160437a436186c209c2172cadf07f20b923bfc03d01fd1d5615089308d972a8c36546f3831a13d461846f18e722b8a1b8cae106e21bdc3fd8ba68a0b2a5c636413595be10045eb40d995be04d4187840100c2036428246bd8d1e04f2344c9a90de619ee62e8ad48ae315c45ae845a8c6f2b5c25984b5082a0ff40888a4f1845110e40884428c3b10ac4fc4605907601f455e45f58812257c63f45e98ff6287a277c7171575098e56d80a317e6098a21ec4a514250f263d687b915e10aee03284aa84cb2b8c16584b3161508f621e8844841b077c0a986f083b71e243ca8c131c4100260048c7704a62e440ed8c44834735bc6bd8d58820b018428e834680132b8c00481fb15b5039619e867a801300240fe8c0d08b20ac463c8d21188900260fe81a304a631e42778d3703fe07ec1018add15b6002441d80e511f6116438a871717f62b82072c25318f207ec56d833d18c631840fe8adf0bea1dfa004c4ef1aee32cc0d1825318f207ec56d833d18c6352c69b8c6118ca07f410681a3067a3184631825318f213bc0fd8adb03fa2b7460f86870d021a243d687b9040607fc1e4822305a235dc6598d4b051e34dc0728c6515b20ac403085231a7e238c6aa8d6b1ac2358c159891113ce082c3c6823d0012148c03082d1020a06d45eb835315da2c0c06f881f1325002654d85310c6a079c40082650f8e187431b886b0c0a228435e8af10eaa0022132cbd7173a2c24204892b03422d7a11ecad90a4601841688b1d03ae04140f181e717ae0d4c400889904c9083656f8c1f0d121a1c613885703f62b6c147820303fe2cdc6b082b312222ddc4f3820b041a08f44698ad8847b032c111841d047a0fac15d85e890af35ac6aa82b11a7d1dfe60f8689184d17d641d8d771966094c63c833d18c607ec6a58adb18c20a3c10181ff166e31940fe89e3183e1a243438ad9056234fc6aa8d6b1ac20acc488820b089208f44c985f5153d08f640f8449047a264c42b8a290a7f1fec23d44ef98aa068c1298c7903fa307c0d1833d18c61ec456e44df83fa1c02180c5c30b922bba0f4c895112613bc29f877e83472e440ed8c44820701842008c7e81cb03940fd8ada81cb2b746328103056231140ed825318f20cf463187c718c22a7c56c81fd1aee301460f8cb31a6e0a4c3dc87ad0d121a0434381fb1a7e352c6aa8d6b097a358c6b0878d12220acc3e3800113f628142528bbd0cb2068c02180e505760c0417c81e8847b214c42884490ff6030c56f41e9984e2b7a0d1c1e910a608f445588af03462bc410886bc8207040c02d8ad8849f105418d82cd0b5d040e0fe8c6515b20ac456e8c4503b6094c63c833d18c6318426f859b11a620ec06480370f8e24041278d4b171e040c4df86890e01040e3e381fd05360ac456c8963020635dc28185f7196634dc0728acc92c72b642988677022a028408944df95ba2b646338adf12c6197c01b87c703fa307c25e84770d021a2434389fb0a02137c35e4c6784ea256c3ef4a6195b205b45304c6588462b8a62ac1fb15b5200669b81fb1a7e35dc56d8d4b1aaa32cc65d8d6a81cb35844f3820b1001035e06b80e5074531366828cda988f35dc09e4c4583f635dc65b44138b9a104a61cca15087d2c3e56f802100462c3a617c8c306ea249a2dacae50b9a16d21f6c3ed1a2530b640e8536887310e41114c1f95ba1f1c380490f95c6148c4874c1d9ab235ba60dc03100c9)) (q (ReplayFast.packedGroup 6 0x243c47d432197d60c82353ca41144a285a34ccac30a8514fe29f88ee833f209c0cf42e389ea2b942158a75017e30ca0cfcae1127a018c0cf869903422c4c5c7892708121ac41ec8ad708520b8c527469995c21a6435886a705c622c234ccb4915c224f415287b100c62b5c4df8b8915c224f456b89bf00c60a945a88c9b16922c7403187b115c224f456b89bf054a2dd434c8b4904862d6a58ecb1d15c52e265728c171abe2dcc57185a711ee212434c86770a612c7656f8b4f16392dd649e8931117a2304252868a96b72b8c298859b084619da5a8cae119861dec45e84a50d15067e0cf868a9627068449848b1927a24c445e88b08d332b5c15280a118fe1a6458987d49693063c3454b4195be0b542038a46863f10a402d8ad882cb2b8c25a842302ca167418f4b3595c6166c40484aa961b10241fe8b0c964b2b6401e801d003600644b48805031a063c519860a957f25042478c2c8f131e245724a939196150a237ca3308dd064e111819307b529d66358ae4947322fc53b45a98b521cec5fd40e181c211f24e6ccf1139a310a29cc53911e5276651085b28ca310345a1865093ab34dc64f44a78b2a162c57740af8fa2129c74480af068219421b3ce891d060e240578366933b10241fe8bc4919f108457148af8d4a399473648a989ea055240dc6e30b4e2a0a2fbc40912be255c54985f68f372b8c21185b08f331c5450a4793907610241e589248e27148c56c46e190761f6c1e089268d0f078c02c807a8cfb381c5d74679945e21d2306c28f02b213d42f4c18d03650e6e1cd8b510741093e1278ae28b232b5c1fe8b248a971f8c322454392822752295ce090cc1105e20b899c89f313d461944a7957e2b82251cae309462d6c25340718a2a01c223cc52300c2100451c426795b631cc133444f92923142194c71106521c4a217c18d09ee10ba1fac4f7115d0cd619a885b01bd0fb67328c9687a3166c33c438f9786152a1c2cae5119e27821b9cd25063a1e621abc7ad0f350d363308b7f188616ca190ccf118860c766098e1c86330d345a4834880af2b5c2008056814b2b5c0528061082a031c29542ed95c2231c67b417995c616946018ad8805b012c016413595be0d5c1fa8350802f2b940fd8178802b2b7c00b801511f604d2159cad7022e29d212dc4f508ed04ee43b886f10b1045637286e103fa0952089cadb0156095459a89d881f72b8c56e80fb0226018429182dc81f7044c1ba8ae50a460b547278ae11e5a0de40308407054a0a7414f82a315b61cfc5ba8b570b4e16441c2838f13be25145b28e79109216244ba84a7096603ec4d18717132a1c047818293101a04545bc815903ae0f443ff8a43021904566bb8d37053e2b6c67e82f513461c3c158868f027a1af44b68ce90e7e0a9438089fd0e2e26644248ed11a960a8c14e8061068e0d4c08a82a3053a0d5c27c8849053e2b6c39f82a513461c3c3808293174e0c8440341159bfe039c40f894902b2129431d885310b21e4c30686870cfa1fec63c82b318c232342a183191a3a256409d8e0716fe198472d87d1171214640868beb18ce1e647398e89015e0f543cf8341063903ee56a80cb07da03ec56a41138a460b54570837515ca0ddc1b9806102da05a45a78adb11f60ba436a873f022607040da8b41060e0a9403080e7103e206c56a894902b2268c30a870f132606bc149870082270ddc0b488fb00c22d3c0b68adb05d208fc16a852306ea2b945708379060e044c073881f022a05643c9411590362b52089c40700c20de41ba8ae505aa05b40b18377169e0dcc0b486d50a4623ec1a98adb05d20c1c1768adb0e7e05c452a80a10f8e044c2278c19022a0e6c56a89df04b6265a176c0e7179a0bb4033838f0bb62dac424881f15c20dd41bc8b750dca162413a818b02b22b545a089490c2a17a44c984788f27252439f87c711522ca438087ed181a0a4c3f5433d83fa0a9425e4229867a310467e80e4844b089411480f4826f1ffc09b823a8b67393c5708ee30f2511462d9845085bb0b7456c4ca58e1e27ac56c41eb980207ac65f4c9f98be23cc3a88c938a7231b24a9c96d19b524d64a989351261323e4b68cbe990f2b7c36d8a62875b0c3453143a78ffe0e9c1d68b989017166c16a880a93eb20ec58a8d73034222d42cd89f484e309c41b485ba922f04f43ca427184e2245a642c2a105e1320e15086dc98f7103c4d442ed80c20bb23dbc7b703d131c63fc893910b131b66a58cbe967f120459f847c9807300c5714c6b953e05e24c6c8bf15ca1604062425384a6310467e8cf491b3236466246bd8eda1af216fc00b0e9a1dbc5eb82de82bb05745714689931a1a22192cc450649310e71c8c4298cf38e467247999c721e62510ce3719c9076e51081da97d7288471145198a32076a5d7c5191c450cbe6b6832e8ea335b465942f585ea350a157c2af1a851d361578d4480170abc00545598ab21d4219ec33d0e991d9e19e876684a7094c3a64b8d971a2b624dec6d5137905060b78140969f2cb456f82e502d223ea3a1c0150e8513262648ae48887110c572499d884226725a6c453169d0cce2058332941313d45d745058a0a2b92209c41315c9040e0818ad683ef07dc50442f985f22d325b4c37516d105e65f58ae4812f05e404b459982e616623e2c4230f89192e0c4864a8b7b) (ReplayFast.packedGroup 6 0x2b7a112ced108aa02be57184b715be1a346ff8c63045203946628d5515aa3b8c7098f2f15ae31e44db85830cc6381c70e86531cb202bc5a884ea83db28a440f8ae10e2e1c5415081ed18e22b4c4308be284372b54065804307d62b9410d878f044a20242b7431f9c262b7c64c8b66851b1c5c38a8b4680db0a3456d87270d1633a451a8adf15c2291463c82530e9a2f5c1468ae3096e04446a58adb0d52002c3b88f2f068a1a546aa8d2b070e01b44f58ad480db37fc0368d77159d01b656f868d1c9e1aa46958e1317ee33c428c8d2515c23a3c7818e0700da3874768865306c629847328e710f42393c5708e8f1e0616cc72c87d91da239b425d847f1d06292452085fc851b1c5c38a8adf168e2b820cfc2c9161d04460888a4f033d073656b80cb0b21071e4258904833f16f40cf8ae1131e2b7a0cfc11115ae0a7c571811315c22a1c56f81110e66067c3d888350a121d8451c419f95aa22fc5d881c7033d04462de8110824f2b8c2138b32822304440938adb051a0732028c8fb00a10a365718ae1051a2664320831f15ad0a36571873315c22a1c45f89450c9a24f437b8b4907f20b541bc862700f226bc1d787ff121e2b8c3998ae1150e22fc4a282d50a462aa423089750292213a0e6cadb02222b8c5708a870c9a24f445f8b81039a2f9a088cae107ee2b6c26b811107ee2b540938ad700c20fe4065885b144e0a32230cae30846188a1fbcbb115c1069e57182d51892032c03083f90a46243c1998809166a23ec4d08ca300ca0d4c159836506d20a741808ba282232b5456d873315c2069c2338ad5034e049c570811115b6127c392846107ed127e0938ad5019601841fc885b0519119e56b872508c22d8446284a5167511864cc85d887ef03ec13a8a8715c60b5429187330dd62d845ab8c490d2223140b1816911f60e3442584a504fe2d7c233881916490a365438ae305aa148c39988bf08962aa44a281c713a2264c13f41a7824e2b8408883f9150e2b8c16a852315b6243c1ba88bf0846166c04e86230d2226bc1cc867700ca0ad40a480ad000605c440f828d007a166c14c837504ea0b542918c4906661ca447d836519aa237c2308467034d0a3656b87c70e16127c5328a97153a1dd43bb887b0c36147a0d3c28d034d044645f8cc2809b2b5c02a804d0221049e1fb87b115b6049c4cc88431006142c570484395b62b7c1fb8127106b2b5c4cc8ae315c20ecc18fcb0d150e1ec43998c050c7209042f388c7015a1d744a28b65047a281c069831e824f2b8456d8733150e28e454e8a9715be0fdc40f887b15be2b6c093881f0e6622fc421463d911a314a1fbcae107ee2b6c41a863c86f30dd41bc86e48e4b231c3924ad38e2a2c8a31ec3f715be291456d84d78e662b4c22c43f795c22b541fb8bb1117e071e56b80cb07fa163c5438ae30e66251455481c70b6201540e443f78b7a2b6c56a8bb1033f2b5c06583fd0b1e2a1c56f881f15c6067c39988bf128a2aa42d889930bb608ec2d7824709ae05544ba82db0e2a28cc480888f19ae0fdc31e844893272b5c06587331a4e0acc14982a50e0104fe7048e1d027d07260e4899293b316044a6499392ea08ea3d4c58117a11c163d48b86833f1ccc382819f0f621c02036ce130f222fdc28d8e0700da2762382c9930e1e1c124c9cae115c62e244c98063117e30cc399899300c62e24616845898672b6c03e8c950eb530b657188bf15a62b6c03e8c950eb52b4e38b818f15c61ccc54388bf128a2aa456a87c7091a0a6c5698d2706ea263c56f86910a46176c31148018c2e20024c9c993117e2b824c9c7331326067c3d885089833140459f87f50bb5210e4218c7c89af2b8c0aa8a3309ae14944ba4c03831e12f2139cd6304e635825dbc02300420e3a0bec17d02fe2eda5d7c18503322eda5bac01900360e3a4c9cb7500c62b545c48993038e2b824c9cae115aa2e2456b80cb00c60ff442d8ae30e662a1c4a28aa90b621ffc5d78992838f2b8c56b80cb0e662a1c55489450b62300c51788ed0c6e071c0e0890498072b5c1fe80cb014e326c2c881c712e92f0e4f58ad493272b5c03180cb07fa216c5718733150e251455485b10ffe14c41528be105362f0c49c806310b61ffc40b829b10d221d46698045132605525e1ccd31a6a2b7a5d7cad50a02010c2b94b8997622b825bac7330f5e31a25b3c68d19e119866ff8ced0cc2319a5adc4eb0f9d0fb61f68b1896a3160c6bb8c00955b0a9429841a38e9a068c6234a2795be2b8c40588b092e72b7c571880b121e321a3d9c06f155900ce0c5803286c71ecc51383628fcf2b7c20487e712e527ee28a83f5886a0fd24fbc42b061e0dfc66149538b1a1ffa1fac18d07e91d6e4fd8ade8eab01d411d473185421da2358c75b1cb11a7668289528d2b25b4662416182c208ea187c30f0b9a27da0cec19f03fa1c9c571825515ae1ac434e87310e5e1ec45708b670d2a24f40ce875489172b5c36a848b0445199e1878666966f2b5c20088fb01a201bc0834b1d8e1e28c450b4aeb80ce2baa2f9ca290be6285253ac827166d25de38789768b2b34d413f44038b2a100c6b849cd9932273249bce0706411e8e6628c5e8ca3385470489c906e638746338e710f4624dc3284a4f95c616946014a2582da148c16e48b195be22c457145758b36108c2ba48b194c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c5708939035a2b5c1868169029e12b458184b30ffe02844fa40af95c202bc0a18adf006606345718ae5051601342e683f715ae0a7c05581d5006602bc5728ae3086a1e220eac37d0342098a063cad7127220742cd8aff04ae26fc11280c714a5050e019818d15c62b94145804d115210d42cd851505aa1254384882715c224e41fb8111185e1cac03286db006102be57184b71cca393c6bb8dff19d228d40058d4b15b61aa43b8834303aa384c56f868d0f2e146c0198ae515c20fdc63c82530e9a2f5c09e8bf719e239c43d0804d15ae26dc2e6881d12721c9c7478435031a25b47978aff05e20c7446088bd159e381c67e8bf9039e39645a18e6d07720dbc2528c63186a0d9405784eb1d061f3c58c839716da1f240a141d595ca2b8c56d8ae1006617340ea8939035907565708ad71272209c203806105aa00cc2e685c10b8e166c28a818d124e068446088bd156601e41d381d5094a10b2233c40b1ae10fde2e6881d14f1081610289f687b724e40d6c48d0e4e11640d687408757037c1a442219a960882171c3db05c50d9668e87891a950c761298cc519fa33d2089cb03029e1f8a068cd510225013656a80d1009a0eaa068cae315aa00cc572859b063a2b7c40e80d103fa1c9c2da825506c903465708ae515aa0c7456f881d12820ab40688ad706ce31921d5c7330f6200cc4f48d5f15c1013639987b10a120a94345803315c6145421089750b360c7444f879b06ce013438b8adf0c8a2eec5c78abf07960c541ef8b8d0ea90d962688ad681a32b543d887d50e020a9456f89ad15c6166c3cd80330a2a10844ba818d0c6a26fc351823b00ea01e4169836f0b9a0f7c06884ec863b2b8c2cd80330a2a10844ba8941031a05e428982d5061e209c56d8b8f1252140c670840915ae0a9431a80648147028c11d404d906e20e45088bed0d1500ce0268033149e2b6a019c0330e4e1ebc634429b85aa26420e7ce65063900ce019804d149d04de1b281368147028c5f98260822310241fc8256816f2b8c0b180b7094500ce570882715b600cc3e38727101a01340888ae515c6166c2118d350f36148c23082d5127230bc1d5829b1a4e25a40328691039d0eae2818ad4863b1f6410d8e7085bf39943d08e711c9e24da10dca21063a319a0d6c7170ebd069e09c88fb01cd042664686d7191500ce5708adb0e4e2b5c0d3803302222b945718a2714c620ec10d4033834e2b5c5718a631076013420380610a460b541a4811115ca2b540198a271d1e166c4878ee31c2a33a451a8c7904a61d345eb8d77027a25b41a28cc5159e32644db8c6305be1e546a58adb1e5e3c0c7328b57096e058c0d6818b0382103c67e81091a3a037c328834d1da106b6571804d02222b942cd8b5702c612dc291846115ae101c0d3806105aa0d245138e8f14c62b54019890f1dc638546748a3518f2094c3a68bd71aee04f44b68345198a2b3c64c89b718c60b7c3ca8adb1a963cbc7818e65075620ec56b84071452118c2358c71035a0cd4034837b156d0eae768865119fa34721a6ca2918e10a3657285c30afa15d20d3c04d15ae101c0308adb0e4e04445728ae3121e148c16a859b1016069c4d683d115662b841b788fb06a603ac3ff8b490755069e0268ad702222b9456a8033034e0d341468ae0869b0444572804d15aa069c747854119d228d463c82530e9a2f5c6bb813d05be2b5c4db8c63068a1a5456781db006637fc7038beb1a4a2b8c56d8d4b12da3cbc7818ed1096e393c1a68cfd1a390eae5568ce086df20c410d41a795c6166c56b837504ea069a146ca290ff20a3449c813b08fd00ce571880b0b360b54291890f080e0184229803306a62024207809d12650d8e1ba8a4515c101b656b80ab07fa1b3a026c111009a01b406a8ae280db2b840888ae5009a167c56f8363135a01b21b1cad506c501b603683678e5e1c543454363809a2b7c5708a4515ae02ac14f811115ca10cc5718423131a2f4c131c225178901b63d88831148a24f4036825715ae26fc0fe87270bee0a7c0558263098a08ec02a8bbf090e1f52112c4090bea016c501421b8d161c54036420f991a322c09486d7123d05566a58adb1c262b7c09f865306de3472057cd2712d6315c62c891f0ffe055444b8875146630aa036c68b186e1c5c150404d95b6013439387af18d1013656d80af17220444572806d06ea2b8c56b84230b361e6c1fe87271692338415284e113520f841078075009a15ea0f6cae506ea185c54f89a8815f384c6a58adb0d5233a451a800b0ee2318c114874d17ae086c6ff878315be1a343cb8e4f0a36089476881ed02221c9c7818e651aee04f45fb8cf11ce21e8422c896d19d233f4057422595b607b41128adf043633a4631896d103e07b45cf8cfd1482292456a81111e5e3c0c4db8e6515be1a347098d4b15b61aa451a800b0ee208a43a68bd71bfe1e0c3cb80e5198a35546958bf71a4a393c6788e710f422b843938d770e0a2cec5678c791c0e160c68e83ab09d639643e78e6d06ce0d8c2fe42258ebe2b5a10dc1ed044a01b40888ae515c6166c183821a844b2b5c56d872708b107b66748a3518c608a43a68bd71a962b6c354800b0ee225b467e80e5198a355469583870e2e1c540888e1315be3c0c7328ae11c9e2f0c6ff868d0f222fdc28d8cf11ce21e841128bc303da) (q (ReplayFast.packedGroup 6 0x121e7688486841f31e456b8c6115aa23a41be8e6d1cb204fc107857688773b8c76887d1074e10ec73286a5090d06064cf8181091512ee16b84c8885b3bec21644a793ce191a24fc62d0ab1125625b8ae2890f1e7c243448d8252313a245cd37180230242bb44878682340419c446f95ca2a8c23741c795c6071c111446f91721b8a221c0670631061e0c38ae2885b0fd459740a5814a2b72205ce4f02850ce67718ae31da212dc19c43db884e148c42588fb16a90e46093822286d32b5c1fe858e865334041a0833884970d94126421995be2b5c00a848a83bb058c25a84ac835703dc3358a6c82bb3b443cf8d010682046209bcf030c9d04b640f88da8237102c47541039daa3b441ed40a580662b8454780a50066040c57040a595ae029408d80cb0802163a08dcae100662b5c56f8957014a20c445a8b7d0722163a08cced115c63b8c25b8442814b00cc57080a515ca1cb456d81190432015c5d8411995c200cc1218ade820722d466140a595ae00cc57088b515c62aa4081829f02da167408c8523035628f44e3827f014a28bc0ee411980662b8456f8ad70206255c41888b515c62aa45be812c82072b8401988b519862b8c2438adf0a462b840198adb0ce21c9c45a8aa915ae0a64065801504ea100418d8103053a10b455081190036007401e8ce3022e0da409b810d0af2237c253856f0f66259a08ccad7090e2b7c065846e82072b8c56b852306361004030829915b6040c17080ad022e046408d815d0b4e162c2538329173213ec3be824b0af5121e019824315c110b638b842c88a31404228439195c200cc56f895707fa27020b2c2a50dcd015e56b80cb00ad04b656b829f025a0acc11d816512ea0b6c1c88901123a121a09bc23b00b204da23ec52311c510f616b843c88f31ffc580823a88df2b8c2918ad708c2101c2c785da818f1a2c38b80c688d7212421189e088770e5c3e7834116e20ce21edc3db12f6193c19a843b0499113e4b68c4c88970cd4126417d9cda05f465e41d592da0752221c3f5195d10ee29684138f960fd425b8ee088073b541ed43f79c262b7c346879686731f0442f83671df60ce4327836482b71954742815a87133a0c1c443f5956a1f221edcab51dd90e9e7398e88872f39c43d0437d9ce23a22005c00b0edd0dbe3b6876e86cf3cb43b143659e5a139a1b0cf2f0ec50d5e7978764866b3cbc273433181261b7a0e6c1cd15bd04d609a8ae2864b0cc419a41778db62c5a0a0c1770281053e0a78ad880db0044036431d92be1f9a18dc5c908050c362ba8ae4861313d423742fd944a2b62171c44f15c109c61b0827085772f9456e428b85f611e210fc37b0e85085610f8215115a1e042ab85d4833f067c56f426386ce2b7212ec8c11729091612e8ada83ef0d5c56e4175884e07da04bc175012d08964e6831e84332b9401988b915c600cc4088aa90b4e0812078c0f10249081657185230b29076627a87e312fd061e2e8818683ab0c9466d41cd91c60d2412280de82bb2b8c18d852302ba058c4b341ad8a361e7a0d5cae30876278a0b3c7170985053e0c4816903b1020e6ff808282271f1c43840c78a860d9c561407d8ff611f2026c4f31466031a019c11300fa00cc5278adf131e2b82019c11315c6169401984210b62013428a897515ae02ac0e6807d17622b82038c4210b4a0b342598070822701f42de8112828737fc56f8e130d1a1972089cae102262ec403e411382262b8209ac23b059a0aea089cadb00fa044c28184d6822700cc5718ad7009a01f43998135150e0ff4065858f02861914210859b06ea044a0a1c8bf028504d60198adb00fa1ccc44f81350f8e180c5708733150e22fc4b74143831a22a4210894512de206c5b582a51772349a09acae1006601f43998ae3117e108444f8c170b4e24e4225818d15b6013450788a10f0e264c4548b6a818f24e430740a39802141c647407d818e028c03e803315ca2b840298adf08561ebc40e893912be2c4c39a8c68818f031c02680a315ca00cc215813500fa1ebc6344135892a2b7c56b80ab053e2b942cf803303fa1c9c39a84130ad6059c20789b50be9028e5728033026a028c2e68adf103a29e457040a395c2031c56b80ab053e2b9401985cd026a2b7c40e859f009a050c0fe8727098a095c0b384090bea26d402a840f0bee028a0a1c07d0f5e31a209ac03300fa014c57040c795b61c9c03e87af18d102be38e86288107381c5fc407d95ca00cc0c68ae3086a01f427b80af0106031c17e8c2715be0c0c18483630885031e570803315c62b9421a807d0a2a0fd40c6804d008613dc0d580af0106171c2e0851509d2291456f82d50e1204d446f408395c601f40198ae5086a166c0c6804d15ae324404140af95ca2b8c03e8adb015e2b94019818d15c601f402684350b362b5c648808389ee2b945468083081e0862057c0330a2a0fd41ed8ae080fb02bc571814300fa00cc572864515c2031c522820515bd031e5728889181501f6019804d15c6050c057849515be2b9456b80ab053e063432288a905162b8403e80c682872b8449c803309ea050c56f881f009a053c51487f9199a29aa0a7cae3015e00cc0c6804d05c61912089c5b115ae063445484f501960f2c0e6858f014e19dc089414395b60134057803315ca2b8c16a84350b3614540c684f50c8a) (ReplayFast.packedGroup 6 0x360258ae515c62b5456e800d0846160457089490fbe330c45e88c1018a12942c88ada80a32b84547800d95b22b8c0258ae5047a25b4211858118c21d9c69b82931bfe35dc1a18ae115be148c70a8ed115aa2b5c0288ad915ae2b8c0258ae5047a2b5453a8015001a062c54f856a80a339941d6880b05aa101c53180d10b363c0c41d88fb03ba30dc74781a1018a1d1422d80791a9633a40048bcf19fa0424035850d1c0e2fdc10d81cf07da0dcc1cb834119fe040a006c10715b22b5c0258ae315aa2b7c5728a75047a005436a8051001a080c2b5410795aa012c5718ad915be2b942118a75047a2b5c00a86d50a46100403081590b02041c56f804b15ca2b6456a8add15c629d41878f0301aa352c56d8ae10d4a25b463087671a6e0a4c6ff8d77068638543878ce919fa0014084806b0a1a381c3ca8bf70436396c1b98c3d19de0572083c1cd0bb6041c0b1861a839b2b5c2008ab115f20a940fe84bc820f176c320823a80d738546ff80051c0e387463c8d3718c209dc28481330ab1012e5708ad915be2b8c291862d020e0b541fc860f009605b413681750b4a0ba44c88079084a0c2c01885548097041c7328ad515b22b8c570806b1a6e16f469f8d7718c21d9c157868f027a0a4c6ff83430f2a012c63b8e1517ee2b744ed8adf0c5a25b40ac8adb1a96275c31487f70a1635546748cfd17821c5c38a818f094a15641c78ac71c0e139c4f88b790b0a396c33089df039e39b40e681e303be2b7c1fc82d50a4631640eb81b716ad075e173875b06323c0c034837507ba121a0e6c6ad08ae21d20ddc3f905aa148c211823d081e07740a483d1135e27b4241419b867a0bf20bac18902e9041e035840515a9023656d816d0a46160421181fb0b3a155413785f904c1012e56e8adf0c5a148c030808d03c60b54068831913ae18a43fb804b031e21d2046cadf15ba18b4200801500c2148c0468add020e063c31480d0820f2b7c291862d00c210040ac8107141a2b6a046c2d50c1e03ec068808d0c521cfc38b818f09ae238c2d38c4900ca0e32083cadd12922b7c31480bb0e7e1f1c3fb81d30e2a122c0dd8bf5111e1fb416d81cd0fd501ae56c8adf15c62b84316852315ae018400a806b03c6041c36a82d50d36110c117406b95b22b8c56a8adf15c218b456b801500c231e44b68c610ece34dc1498dff1aee0d0c70a8ed1055e01ac732860f01f60b9c3ad80d1149a3c0c6a58cfd089e1a3c09e879517ee066c56c8adf15c62b843168ad700c20f7c3ad419b83362b7c56e862d15ae100403085230e1e268c2fb8296833733a4002850d0302381c27382df1392073c1a08cff011a0f7419c41078312075a046c23d1016088a035cadf15ba18b456b8401002a01840ac852311721764046818b145e06240c7821913462b6c55881070e7e11ac55185db00d601bc31f8481033608b2046cadf0a462b743168ad700c200542ec88b9080215f423c89a3053e1c5c56d80bb0e7e11ac55184a505ae18fc447838505b62e7418888fb153e107404685db0c8224ea23ccadf15ae100403085231562041c23c858d014e23ea320cd39090515f645c857d15b9176645c8add0daa06242bec175047a176456d89e1134602ec611429794aa0a5c11d857d0c22235a284cd3718c208a469f8d551bfe2b7c56a85850ca615645d785088c5b22fc66146298f8e2ca20ebc16903ad186e16a859b0959183e56f852300be0c44172460381c608ea2fbc16305b917660b482dc8aab176c2aa823a852f2b7c52a8296883f2b7c56b8061148e295420f4297852e08ea1d6c3ad15bd094654082508ba32b744eb87f70e7e1f1c4068aec8b7b31843b38cfd089d16d656e87c70aa61cfc3fb8c0315a220522d9cadd0f8e14040fe89a7183e20342cac03b08ed164656a8add17fe11643e9860703fa1d2c490869f1709115e30a845684d709ac411458b8e7e1162245c717094a1334245438f98ee385456f8cb1071d115e41284568b0b38543a8897104ed160e3fd8532898b39b45ba8cbc891b1d9c69b82af0d1e307424681d482b7393c0ad432f8f6a1c3c1c040418a02056402087f5100e063c3e9410f928e06842b841099a6e31e41298d3f1a96355456d8c610ece0abc3478ad715aa34ac19781090ab1001669b8c7904a634fc6aa8ad718c2043c4798751000a313c0948558893f34dc62f84c4821f094c69f8c6115aa3554479875104e6127a039ca4300e6043a06dc0db069101ce03b8073045515f641d858c8af706bc52b45758aea1e322bcc589178e1b922bac1570d662cfa2b6c9f114a10a6e1fc861705350a4e157800a835f0a4c3da81ae8ad731ec572450d98f2143456b455783fa07ec54a4541958e33b2286c181071f34dc6308ad519020e3c5d7824716ee1432284c5090b090ca67328e59039e0ca2296c159138a18fc2f1856c8a3f23c41b8451390fa21cc4984509830618b224bc49715c90e3e69b8c81176e2dd41c784f3989e04cc19f44ed92c224d41e444d189a22b820f5cd3712d6315c26881ea89cf34941b986af1395135e2858c74830334dc63080e5197e060456a44d184e62ddc54844c995ca167c0fd8581135a15c2262cd2b19260cba090c42102b224242788a4305120482148c8bf18a50486148812111bd130e5408c528917190c44d43299cda0ca2084c1091811))) (q (q (ReplayFast.packedGroup 6 0x1c5e0879d1c0e2fac1948bf911022dca057cad5001a2b740288ae1146605d467e84fb09fe2b645718ad700d203440818ee31c9e01b467483b30e7e25b47818c79096e37fc7688c61015e162422f846d1aee04c47718ce91e0631e456b84b7128a01242d888ed12ea124411d810f03822e320bac949118e2314252860b00e301c416b40af98c23b4457184b718f201447818ad912da01a40068add15c201b46748e4f02062b5c0688ee3103e28cc67e8d770262039469b82291a7e327c3b382af0d1e127c6ff8e0717d60a4c3c185190a360b7c27d84ff0e7e056456a88bf16e614144a8895d015e043c0c7830902b60e02057c4b71da217746ff8e07103e3c0c3fd88ff10aa247c43580ae82b729041e4413181ca34dc1148d3f193e1d9c157868f093e37fc7038beb05261e0c28c851b05be25ac09985410651043e67e80e512da34dc1148d3f193e1d9c157868f093e381c5f582930f06146428d82df025201540f18ac70a622dfc151829d14360ca2081c00d15ba01445708ad715aa2b6457180d10846040c034800d15ba0144570806d0b022b544d68ae3088e2b641018046820727e402d407595ae0ff403a807905a61b52069c1590ffe08ec1db8055155a218a046c5210665016e45f89490e7e207c5b98af712a2016c5168a230b5a132c53d8a7705da0b5c3a5886914f9016e4a4881f1a1a21544338a1d14ba0bb416b4047946622fc4a4881f16e60234211859b0b6228cc4d688bf047a2b5c1d983fd01a21cfc321863b0bce124c6848a03048e034c02d818b00ea043421486770476218c0238874815722fc40f887b0986189a046c08313320b5c2528070810728cc40f8a1d141221e42f6406d95aa252430887b50e1e1ff40368b9280e3207c5578a1680db207c58e8a31155d01a656a8a930019014656b8ae3001a2b6456a84210a2a2b844a4806915ca16040ac818d09ea2ff430e84f90f5212bc036898b01a2166c40e86dd0ef626fc4d68051021e137445e8c3b03fa171c2e0813109e227bc5ef406d95ca196c210838b1af219140ec8315062e0e0c37c406995c22b5c571800d15b22b541d9806915aa0034570808307c20eca034c0691a9605b40ba85a5053e01b40558071086e06a40cf406995aa003456e8ae1010635dc56c896d1a6e2b8c56b81cd01a20ecc0dd832f056234fc67e8c6119d2039464f8dff0ece0abc347849f05260d0c28c8e0717d60dcc16f8b4b0a2a10844ba8ee30e7e0ff473284f5031a056463c84b70d1a3b440c08b7f039e0d040348ce919fa13d40c6896d02b214542108c7915ae37fc69b810280d3396c67f8e6d10be10b47738ed5117e0f5c0ad8817117e034439f83b307fa207c0c689490a2a018416a853510d615ec04680690ff62e9c4a2415b9c26056c62c81f9071204cc25341f9884204d45d284f0833f17bc698415b80aa078c2bd410389d6018429a8ca70e3e13cc49d408395b22b8c28a8421039a2b8456b80d115ba2b5400683b3037625d4771873f033e0ff473284f5031a25b40ac84b70d1a37fc7688c610ece34dc14982af0c8a199c18a83171c2635dc1a18cfd0f2e113c69f868f027a2fdc6928083001a2b6456a8ae107662b8c1ef864481070cbc67480e5193e381c16f8083039e0d0408184eb1cb633fc736885f085a3b9c76a88bf07a618146a581f919fa25b463c8ad71a6e053c09381e3096608ec627813302b507e60ec80a70e72043452f808502422e9409a410395b22b5c068896d18f234dc63081810aee352c0998175020506ee21085810cb6227c0dd41cd95ba2b6456a800d15c22b8c0e68ad683af07f431a8266839b0ecc65688b909ea056421080d10e7e02ec551863f08f61fec0e684210cb635e40dd41cd88ea12ec4ff8d0c83770dd4223820303b1040e2d285ef0205067e28a85cb0b42119a0cdc86f10a505763a387150dfd041e46a8ac482072b5c14f80ab00da252c3dd410189f611ec24080e9098208ea057c083065102363f5885514021f4a028c0af1155012e63c8ad718c21d9c69b82af15aa1a3c60e848d03aa09cc65c400d95b22b54571800d00960144572808d15be0b5456e8ae50b02148c3da870f065e35d415d8d1f054a2e3c5b481011076175a046c06b03f616cc56d406b95ca08f40ac84230b02347c38d856b00fe062c60c405195c62b640068b4115ad012e0068ae115b22b7c571852315aa056456e805100d6012c0ae805115be0fe456c8ae315aa2b8456f8add00a20034035804b011a2b6c0ba82fb0a020564291810303fa07e40cf819b15be148c02f833b1096041c25c863e83370d1c0cd82fd05a2063c41685950bdd067e56f852306a211a41688ac082072b6456f800d00a20bec5718ad515c201ac025808d15b609b44e9816d0205057630b8c55033e183c0dd81fd0bde2b6c31485d10e2e06dc0ae8b5683772b7428081590c960a6c56d86290b6a1c5c38a856c82bb169c26b410795be0bec291834707b6017c448847a82072b6c2d28840811b2b743148aa30e7e1c5c26b404b95be0bec28081590b02108c1f487a90cda2cfc0818adb011a07ec135804b07e20ffc46f41038b0214040ac85b30b6901ae5a08ad680a318b4570404b8032006c4e9400d95b22b7c571852300962b942c08423047a014416a859b001a0fe4307856f040623ec17280310375) (ReplayFast.packedGroup 6 0x1ac571405b82b2160456885751939012e56a804b15ba1ed40fe8c68809f0c1c4d3404b800a2b942c08ae3001a2b544d68d1e800b2b540068005116e2b82002c007001a2b6456a8ad715ba012c1838069103e2b844a48ae307fa034439f80051092108c213884b10f617ec1748241014e2a5c442888f094a2ca430587c3145a0a42002c15915b2001c56e804b15c61404336806d0c2e2b5c06883fd060e020c02080050312063c51782e90daa268c64d805b0391001657088bf000e2b640068add009601a45718e4f18c21d9c69b82af15ae2b8403680d1010633a4114868f15aa252439f8d77027a1af44b68d3f19fa03944ea81db0a362bdc02080050c2e2b5c06883070a0216044d3823d137a1b54197804e800b001473284b71dc63c0c63c8ed10a0a01c44b581330f3a15dc704832111d20d043e08367049a0d943278efb10be340473688170156396416b8bf911061d2a041c73f0aa22b52002c15915b2001c56e804b00d22b8c280866d15ae01b4068873f0c2e0ff47328e4f096e3b8c56a8ae112923c0c183896d18f23b4463087671a6e0abc1208643118e179c1118a2f06e202b411e814d083235dc1978d4b19d2010467e82b1021200140c08c4f0d7a076c704851b17d60c841cb807112d604cc334812305ee03ec086815507aa0ca2038cae30a02043c228406d95aa2a4c006406995b2012c0038ad7060e056456e800d15aa0c140c68ae112922b8c21085150c8a27ec2e585c500e2056421085010cda14544a4818d195a01a4280873f08de2a8c5d3806d0656096a036c9e90bf501a656d816d053e09b40eb806d1172140432185e70a3e01a2036c4a515b60a7c0c6850102b215443fa85bb047614b404f806c80e3034439f808312ea2b5c1fe850115aa090432188c70bce20041b88419015a049c0a781f3095e12c439c812b00e1020e210851515ae2b844fd830501a225d439f83fd0c8a17142e581590a0219b40c685510fea08ec05080831332231444785fb187e22140908070810705640c6850101a21cfc2a88c3b0842129431c87d304b606bc196832b064e07942448aef13ca0922038c3d5021901b62d3824480d305641208749017618fc56d85e3106501463a488d10dd1012e0068ad507662b82003c00d15aa2b8c003804b15ca160456e805115b61f1c3648ae106c6347c0fe84bd0e2a1152028c0d515fe0a52025c007001a263c57040498d92207c0838abf132e1e62023c6cb15b5001e56c8ae3000e2b944b684230b02014463c8ad71bfe00347688c610ece34dc1498ad501a2166c4d6845b052a35dc6a5834319fa012c09e8519008e33a400481811c0e2dfc5f5837300922b84006839515a9012616f81cf06822b942cd823d0b02108c4d6845b009201d41468ad7011a0ff46ff80091c0e2dfc2708f0307ba0f847328ae50b362b5c08c8cff09d60184291846105aa2acc078835280933c0c7478b430231011e5718ad515b22b5c3a280d0800f014456e8ad715c6003456c8ad502b201a4068873f15c225241d9806d07fa001c0238049117e0f8440b83d715ee14144a8895d0156212402d804f021e063c3e986ff100a1ee41e48615144614ba02dcad701422b24086404f82b212042598bd115ae034439f85db01a6063c4d187d3143e2012024cae115b22b8c56b80d115ba0144023800d0e7e207c56a8a3302ea1414024884910f60454540881715ee16b2024c00d15ba0144570806d15b228cc5718ad700d20344023873f15aa05d4282800707660ff44a483dd07c2205c1eb8af712a22574055899900b6063c25282410c8618ec2498d09021a1ce40bf808500e2162422f846d128a1bdc47680490cee15fc0a7804e80e32b540ba806d15ae0344038873f0a0a2b544a4881f096616c424189450ff62a0442a8af7112a314a038c7ff15ae034439f81750a0a207c1d9894907c2205c57b895d015601c440b895d15ae0ecc1fe8949103e2a0429784990c2a181c42c887505ae1fec47088630926038c152869680e301c402a8531054a1c0443187b910ea185429740718bb608ec24182470b05016e184815b0dfd011e0068add00a22b8456b8ad515b22b8c0688423015e2b5456c800d15c62b74028806915c201b45198ad7117e2524068804700b6205c12087ed094a01c404140af93f2016a003c00d15ba01445708ad512922b645718ad701a21cfc0818007109217ec54b8af70155001e0038ae115b22b8c56b806901a22b7402881031dc6393c630800d00da33a456a89490e7e25b47818c79096e3b4405785891aee33f409888bf0af2205c2828bcb0dc6043c4a8818f18061bfc3ae83c904ba29045118cf2821f162439f815915aa30fc4a289990b621ffc2b981af0c2a074431c40af800e2b8456c8ae315ae01a456e805102063b8c7278dff18c21d9c69b8293055e00340368ce904521a3c3c18d3f12da05647818c79096e3b442408d77027a33f428c80e50262146c64f85db1c0e24dc16f812917d62b1c5bf83291cb2134421d84eb067e074c6a5400795c22b645718ad700d2034456e805102063b8c7278dff18c21d9c69b8293055e00340368ce904521a3c3c18d3f15aa0ecc1fe873f1cca25b440f8f0318f212dc7688a3309fe13ec67e80e5093e146428d81750a0a02bc424887b0bf628744dc8115110e2a745408d710b56)) (q (ReplayFast.packedGroup 6 0x2b7441387f9145218ac0458abb15b22e3c025807100d62b5a025cadd104e1fe4514862b01162aec47d873118e221ac56c894109c6185450a8529181a012c56e88270ff228a4315808b157623ec398840915b22f740278cdd00be23d2025cad7173a2f64603400d95b2012c04c8ae5000e02345708add03f62b6c0ff805103fa2b541d68ad717ba116400684a4811b2b6404c804b15ca0c3c56f404b95aa2b740468ae1000a1fe44a08a29027218ac025408d8132262c571406985b21f2c034808c81332b745718007000a027c56c8ae115aa2b7c4c78ad7013225040fe80d115ee2a1445f8139021626aa04fcad51282001400381fd15b22b8445f87f9013e029c56c809f000a2b8456a8007117e2504349851d00c2101c3fc81fd14522ec42718c290ef218540ff8203059e14ea053c813145230a409d82031162330a04fc00515c22a1445f800703fa2b5456b80a7000a2b8456c809f000d029e4098a29104e26ac614876918e207ec1008adb15ba307c54b84ec813f07f45d8830f185102361b0864f089502164eb8c7880db25b44ea4069892a3bea028cae315ba209c56a800515b2250400381fd00da07ec56d805115aa001456e8543119223340428ad514ea2a4c4c5405180d22b5c0288a7480d3116438a8068810b12944138a2912822bec55785f280db2b945158a93080a2b6c56f81d315ad01460ff820315be23ec5148ae100c200545178827153e1b54344404995ca0214374400795aa001c56e804900a200cc56c405195ca2a4c2028adf15c62b5c02881d315b5014656c8ae50e661ec40368ae515461ccc3d88051070a129437f406d933626645748237094a1d2c0ce87a68093001c5728add011a2b540028099130228a403689411026209c56c808b091e24c40248007000a2b64572898115c22d6456d8a4e80932b7c024888d12a221e45718ad70fde0954266863115ee132a046cad915ba027c019800715aa2b945498adf15c61ccc0c680a715ae283456d87b10119029e57284050065027e56e800715ca027c39f800518522b8204fcad915c6001c572809f02f22b6a04fcadf04aa2b5c4c78ae0811b0e045728aa313d2023204cca7f146e2862046cae508ea05740b3408597421b8a041cad5055a02ec5504007810a2b740418adf000e2b5456c808d04c61a62046c7b10e2e1d2c0ce85de811726143cc408595ba001c0198ad881072b74003808b15c2020c56a808d0f622b8c2118ae30e662b640e9844d15ae0b6c4478084811b00cc56c408b800e2b7456a808b01060354571408b95b229d401940858116129437f408395aa2b84003808315ba0ab456d808501762a82042c03315b1020e56d8ad515c22524003882715ba1ec43938ad900661e145cd82430b022b8c56b840115b2108c291856f010a148c20083dd0106246a042c7dd12360f4c041c49d176900ee14482a8801b05ec45e8afc800f001456a8ae100762b7c041803b15be2b545708005129204e451487f91a1a207c00685cd15ba2b8c2cd80070f321dac433873081071fe45148d0d129204e456e804b903e1dec3ef8c8310ce1c5454c400795c225243fc88491302001c2b786430b1223042df403b95ba012c56a8ae1000a1fe4514800d011a00ec56b800d0b9a2d4c0258ad515c2252400287f9145201c40418ad9010a2b8a046ccc30fbe209c638862b118622f446088bf054221ac003879916ba02343c48ada811b337456b8ad912e502164058a63047a23ea038c3f91292001c57182410b360b541cc8ad916c6243c29181a680772b64571800514522b843fc8ad5129200342e6804b16a601ac04183f9047a148c2cd82d507a2183c038882715aa00340028a2915c22d4c62d89a900761a0c2a9407195b605b439588fb101200c42ed84ac80d70fe43fc8a291092260c21f80070db22b8c4878b2d02c609040b78adb0b360b541e8862311f62ffc09a8149141600c41a9889910a9012e56e8ad515c200140068a7500e22d4c2e6804b0f0a2b82025cad915c608f453a8ad714521fe44a48083002a1b54291806d080201840e98adb0176012c41d882508d21634582806a8097074c56d8a290ff225240418a75142a1e640254083827634a2038cae112921fe4424800715c602ec32188bb076a2b6a036c71710562852035c4a5097a0a9452a82dd15d60b82025c717181a28a43fc80bb082221542f682db0a4601845ce847d063223ec04c80de801b0034571804b06ea1f12025c00515c6003456e8ad515b601ac56a800515b62b8c0068add00960dd44d4406b95be0dd44238ae10ff225241538893112a26a457083930e7e2a1451c8af70995012e01d809300d62b8439f8981150a28e42d3882f06ea0fe416a839912921fe44058ad9047a148c5b188fb009501ae56b87f7124101a638b895a809f25243fc8a29104e14a431587790f320a8416d8cc90625012e07382a680772b8445f82e2801b001456a8add15c628a44138b8f108e003428b8799142a13bc570400d97622b82003c9491306261411b8bf509f9001656a8ad9000e0014572850112c6003456e804b03fa07ec10189a715b628bc01d8477183d012e56c8007000a012c0358ae2801b0014572800712c614040068ad915aa2b5c0348203134e013c56e8a2f047e00ec23b8d7503ea2b8438a8c8480d32b6400380050096) (ReplayFast.packedGroup 6 0x2e456c890f00c205dc1a387fd15ba2b640298ae081732b8c2918ad8816702cc05c409d86f20fe457182d5000a03344458add023e303456c890f0a4616bc33b88fb013a0194016887482472b8c55182d514ce00142d380a5051e048c2b48547162208c4369839a82470b54369807881d32ff407484f8824308946098cf080832b8c77184b7008102564b88e650129046649f83eb05e102960528ad882272b8449c88bf0fae0f040dc80690a1d040e1bd82bf16550256089817f0231001e5718ee3096e001a034c0930d0a0252020c965020601a4020404f9d1e1e5c11280c711d2013a08dce651c9e3a3c1128971018e0464027c40d009d04667328e4f15c223a41be84c5123d045618181148227393c49b89711c9e2b84474837d02fa16e2083c5db166103be27a8159159a2422072c957103a24e445a892e80a31bf402889f2810730f445783a68103281429d40718f4614e46368750809f1f045a1885f01ce03c4020c335049900ee29586b0806710c41bd82f8800f217c1fa80e501e2092a002cad500662b5c0028ae315b6001c01d800515b6293c56c403b95be257c5098294800f013c0028adb15aa00cc56b8ae315b205b42ce80070aba0ad456f88b715c1001e571800515b6013c56a803315ae001c56c8005149e2b6a003cadf12be284c3e24005800e00cc56b8ad5177a0012003c04f15c6001c0418071007610d42d1403b95c201c401d8add0e7e00cc56b8ad50f8e2a14285804f117e2b8c00384bd1302023460f871515b229dc4068c6f0a46169c020837507f20bec2a2856701021efc59c408380762b7439f803315ae2b543e38ae10a16013c003854f0aba227c25e80830e2a31bc0468adf00822b62034cef7020d01061ba80ee80772b640898ae30076013c2cd804108461382020c04f121e2b8c29182d500662b5c0038ad516d2103c02f831c80772b640278ae308462b54027803315ae2b74055811315c6148c281806915c2188c0208ae302260b54027859b0a4612840b8809d00662b5c56a87c7000e0bec1fc875b16a6170c2e483511672018c0e581b704f2134c35d88f70d8e155c26c803b06b101065d4803315ae2b543e38ae302260b54027859b000e160402085db00fe347c4968737098e137a034cad5006601a457040ef95c6148c1fc82d50b36188c04e852305f626bc34880ee822b0dec15c411395c22b7c56a803300d1043e2c58adc82170a8c2d0811a82132b64622869c820f3bf431741039df60d5a078cefb026d039e781836081cb3c0c1b340d39a4a0e5a063c51b072d025604a8ad480fb16244d8807c815f337456e40979612001a036c09700d902ae1978adc814f20a44d240a182262b7204fc52106350046008821e8133087410a409780d62362040cae1150a260439f8a39152e2a7456b850b0c52154c0fb8715094a1ee42f288210fe2223416d86fb0102132a041cad70f8e1cfc2b0898115c222fc542850b147212f454e8a970aa61c5425287b90bca20843f8888d05b61bec1e480818d86255448589bb16f501c656f803315aa2b84034cad715ba1f1c4af8af5118222f42528cdd070205cc30f86b7055500ce0198ae3000e2d0456c403395ba00cc56a832f00e100ce56e809700660014571804f0b3601c4570800715aa027c4d68ad9014e1b7449e8831117a23044df84a5108a1f4c03485c7085e13dc0c685c10bd6020421a813480d3029c56a804f00e22b8436e88bd118212941c087ad0066001449e8c250f7225744a88a4518f23a3c56c896d135a31843b38ce904521d3469b868f1aee04f435e8099012e399469f8e4f1dc62b8c0038f0315f633f44408a410d5603941fb85fd0d42275428d879d0106083c5a183b900d22c7c4d48e6d03f639646a58181027d0206571804f0b36001c050808117e60e7c1d483b11732056457640a795b22b8c04c8007060e07b204fc09915c6013c2cd8ad510622e3c21184e0813301c45708033000a2a1439f898114722a5c56a83b3009e22fc571800715ee2b644fd893d10621bb431e409795c20e5456a403380662b841ca8ad4811b22fc4c08a85154900ce56e803315b1020e56c896d063e0c840e982211c1101c657180d115b1013e5718add00e200140278ae515c222e44ee8adb0106074c56f8ad9053e05b456a87e90cea1d243a384a5099a179442282dd00c62192041cadd00e200140278ae515c222e456a8ad70fd21d243a3883e80e3013c56e8ae515aa1ec43998ae1117220445b089990dfe129447e88a680d7075456c404f95c22b6456e8033000a2b8c0278bab01a1013e56c8add00662b5456b800515c2013c56d8a4f15be22dc572404f95ca1cfc2858629012e1292006c57f0779001e0278adf000e01ac56e800d03fa031c56a406b95ba00340198ad880a31fec644404f80a2013c0fd8006809f2b54003800d15c22b740278adb0f6207f438082a5177a2b5c56c806114ea100405d81fd072a1a2c5a484a500022b8c291866f0a621b5459b8ab112a50146570804f15ca22e40068add055a2b54326800703fa020c5b08adb15c62ecc0e98ad6809f003456e803315b1012e04e8134801b001c0fe8ad5000a01444a0809915ca07ec0ff820315b62b7457087f900960034571404b9452209c045862b18e22bdc150873100962b7c44a88671516304432185be8097)))) (q (q (ReplayFast.packedGroup 6 0x2b5c63c89b700d502e656f868d1c2637fc7328bf70816034a05bc22311f60b0a05ac6b5045616240fe86e281632b7c164835f1385028e56f84070209010e02280431495027638b8b46811f1cfc4d54085848223ea040cae5000e11d203ac2650b1a2b6c02e82c715ad01be572873f000e22fc0244019814a0012003c00717622b82003cad90b4e2b8c551800715be0b541fc8081073201d400c80051706029403d806f000a051457085890c4d01ee5718adf16ae05a40b1852307f20b5403d88fb1835020600385a715b22b7c571860f1aca2d5a03dcae315be0b54307838c80eb001c56f8aa300ea0fe456e899910922b8c16a85a715b216bc15a8d350c1e05a4174814907322d3c34d824115ae1294087407597622b8201fc24f000900b613988e70fe5001e570800700322e0c614400795ba35dc56c8cfd005a0ac400c8aa31706169c570803f000a029469b82f50d7a1a3c09e89eb1bfe1464768896d19d2263c56b8c79019633d41b4807100ea00144c78ad701960da463c8cf5136e2b8c3468dff12da029469b8e651c9e24dc06380071c9e24dc73288e90106025401d8e1303d603ec5268d4a800f0d040038081131e31e467a868d02b225b4732836b00f625c465e8e6d1a02315c0f587ff1a9606a43604081807639b45b88d010f9e134464084eb00f603ec5268c630f9901ee40e8b73131e2b5c1fe8939117e384c35582d501f6144c4418399111e1d2c05685e7087901d60028159051e2b8c39e842109ea17a45b5403f903a273c570402d95b22b7401f8b8301422b5c5718be10e1e2b8445f87a5005a1a9c520897712722282016cadd0e1e2a7454b8b83005900fe3a2883115ba01d438786a7011e001456c80a51a6e35dc67e82f500f61af4347813d010a2b5c4db8c6318f2141c03681db1546399472780c715c200fc6188ed100322a7454b8b83010200ec73680830682001c6808857005b1eac01684cb0d7e1104128408f9aee001456c80a51a6e33f417a807b0d1e04f40428ad7136e318c63c850700da00fc33e8e4f024100fe6ff881f000a0fac56e807517061c3c08f8ad90b4e133c4838901109225d42d8878b16762b5c1b48415047600fc12f408597060282040cadd0e1e2e0c3818c630142001456c8cfd1aee21c40528d370ec21d4c6a58d63014501ee042810880eb01d45c180a115ad01d656e8b830e1e11640028ad90b4e032c1b48a6f150500ae27a8586801b05fc0cc82f3001a186200cc019005620c456f404b8cb60454111402d972e2b7200cc02b15be00641ba8afe8033001400c802d15ae032c4e78ae0805b001456c80a514ca2e0c5338c3f15c6108c56e801900562b7c55185a713ae23943e3811f05322034431823d02b2349c067800105a623b425284b50bb61964198806504560fbc1fd827b11bd006600c8a2914ce00ac56f8ae11546263c56b899d000a296c00c844512721fe4016828f0b4e0564666804b09ea201456c404b800a1fe449c8ccd131e2b5c5718b8b02962b640c7858f0c4221d449d81df059a0ebc5b58565074500b600c8ae10ff22b8c56e8a6500562b7c33984351476296c53380051706169c050893915ae267401680051706028456b8bd315ba29940158adf0ce6227c571811515b2196c6968416805b31c41778533113201141238ad90dde16c42c78acb082a2a0c4c481cb036a01ea00ccae115c6108c56e802b15be296c5328a67000a2e0c2d380190ffa2b6405285b1187e0a3c0ac802d0ac60efc5688ae308460014555808f0ff6180a016c02b15be2b7453280190ffa001456c80a515462b8c11e8b8314ce30fc02f84230b4e16c4016829914b60de44c7804b13d608f41478423131e0f2c56b807501021fec4fc80e31412063c669408187820a3c5558113048e1dfa025cad700ea21741fe810b11a60f9c025822280bf1604585401995c6227c01680050b4e2a8c5f7886d03fe080c0ca802b14b629941bc842315be263c56b83fd10ba0f9c02f801915b20204085804a80bf2fbc0ff8ae308462b6457185b100ea2622025c12511d900be7328b1f12fa07ac5ad402d94ce24e4493402b95c600ac2918ad88057299c01687930b4e2b8c16a8005014a02e4016802b14b62994533804b005e108c571402f800a00f441d828f011e1b8402f83df14e603cc55c802f0692207449389251282257c52c405f800a00f414786e101fe017c48c404b8246169c025827e811f0a3c5558ae113f22824033cc0d1a4e2b6202fc0ff01ea019c0178ac5069100ae002828f15c626840a9805f0a8a159c2db8809005602d401281b08097108c571402d94ce1b4c5718aa305aa012c0168031000a02e4147812314b629945338a9d152e2e0c2d3883115b201640f1835300ce023c00e87570009023e43d809d011e2aac3fd80110cf102764188add000a0a3c04e87db078a14dc49882b301fa254415283c90e01027600280f301fe0274539404b95b22b7400280a5051e012c04782031241017e1018005011e26842a280b080972e0c05c85a71546048c002804b15ae1f1c406828f15c60b5402f89a1016e00dc404405f8b4e2a8c091804b15ae2b8c16a823b019a159440486c500be051a066c23b095604d4076836306a1012e487800515c62f4c4698809081e012a05cc00515c60b545328b8315ba028456b8bd3080e) (q (ReplayFast.packedGroup 6 0x2d40538181000a27ac0ac828f08ba001c0668831012602445708125027e051449c8113008e17ec28280cb12a2257437188490b12045409d85db129e01f40288ccd09aa1f8444a886703d2126468381350f861c5c606863b028221d4224811d03ce00341e48706801b060c00640b5814e00640ac8005051e117400380cd10622b84092813f028a24e40898c15008e141406586e3029202d41b481150472040c2c4895d13d6056414788310bb6253c03e8ccd034a1f8413488671256126468381710f863034248871110ea02b40de81bf0be904ee002828f0207006c00e810315c9033656b814b15c1029e053805702562b82053c0a702962b82053c70f15c628c40b48ad9014e1ff40b68a49021620c43538ad701a20334426887f02522b82066c20715c204fc49c813b0a0a254462987ab17d1029e22e80cd01a2029c56b418184862b82079c00501e62b5a058c005003202c2077c0050b9a03ba028c5d300a1019e387806681fb006407e408f8856023c451408d811a2b52036c06d15b105fe1ba808f051905f62cb808f160d05e614c800482ef1a3c35e891682eb02ec4a48aaf046d05b640f8a31142d03c643b819a81cf1f0407380f102da09320b7ccfd003234dc17a416d86ca023c19a41698a922b92003c00715c901060478040809f023c027411b811e046a073c08f01cd059e047856a82c3023c264415d811e125a0adc08f03d90556047830c802f023c00b4153811e26a20a7c08f0529053604785708297263c572414182822b920a4c89d15c9051e4d98ae4828b263c572413f902e2b9209dc35d15c904de04786f4826b33cc5724133974e2b9206ac08f01a904c6047891282572ec4572412996e62b92093c08f0ee504964e78ae4824729bc5724121811e15ba08cc99915c904565408ae4822722fc572410f811e116a085c99b15c9041615e85e082032b6c3e386590e2103661478ae3096a038c0ef85af017a03f4517892281872b8c2cd879a816f0a943e38ad70802032c0308caa816309d414781fb0b02065c02f843319422c9c05b408f811e2b82055c03d14d5023e05880c315b62b740558ad9000a023c4f5870f11562b5c56f88bf023204041478ae30846166c2d884150356032c5d8408f81b2030c56d8add0e7e2b64002828f117e023c0558adf10622b8c21180b115ae160449c8bb10ed2032c204858f0b3616c4081824712ea12d45e880e31202253c57988ff0c4a18ec679410395ae001411d82b3054a29bc25e8c0d12d1030e0558adf15c602c40528581000a2c842ce8bb104862af456c40ab95c602ac5d8810b020a030c3fd82d1057a040c0588ad7000a032c203893908460a3c56c80610a462f6c0c3859b01e6334a085c005176209d456c4105814a001457180fd15b1040e5d88ae30b020f4c18883dd06162a7c22340fd80be08f411140ab95c602c456b80ab05f60bfc56c80fd05d6202c4878b4c81fb2d0456b40ab95c61c4c0808ae3020602ac1f280fd01622b5c56c806105aa0d4a055c0b115ae02940028105051e03ec56c80ab13d5041656d81fb04690406571842315ba22fc0528581000a2c844ec808f15b503f6058840715ad03ee5b7897881632b7456c88bf1986263c56f8769014a160400280fd0aba0f742b180b10ac60f742e4855d0b862b7c05280050a7a0a3c13a8759175a088c13886d081632b6c003808f0e7e1f1c51f810f051e063c38a871700be056413a8bad1a4e2b4407d827d050e303c08080b1060103f64138939185e263c56f88bf198616040028105104e24e461788bf1986263c56f80a50b020014003873f0f8e28fc087828f031e1c5438b805f02b209d46938915164e03ec07e890e820b2b6c26d853d04ea2c9a07ec8fb0446000416284a5181e1964198822a81f71c6438881710cb2312c47c40f3920a26840e081c3151103be00c865b00be152a076c58108562dbc0c880d2805f2c7c352802e81b3015c57088bf1985034e002828f01dd02960528004819b1334572408d822e261a040c7d1168901ce59e8ae480af015c56e4047808e2b6202bc04715b101263908850808f011c4c58ae2808f0014039804715b614f421c404795c21cfc0668ad70142033456b80190e7e001c45f808d0092056437185890102212402b8047000a0a3c0c680ef012202d44c7808700ee2b7c36986f0819b1cfc00388bf011a03344ca810e819b001406588bf011a1cfc00386e30b12012427a8159031a0a3c0d9836909e22b8a046c005051e02344c7830f15bd023656b8c5d1272209c04688bf011d02360ac830f0c3a025c56f889919c6032c1b4858109e22b8a039c00514d22b5c13a8adf131e2b8202bc00503420f4c1e383d707b20dd45728ae10de6020456d805704ea164c4c78ade80af06841ba83d707a61bcc0408adb06ee10e2023c04715ca0c3c56f824315c1011e002804715ae032c02b8adb0e7e001c00c828f00e6015c56d808d15c101ce0ac84f50c7e17a4039824315c101ce56f840100c201cc2788ae2808f015c56d873f0f8e011c00388cb000a18fc0668a2b061e209c56f8aa70a6d033600c828f09ea05642f488cf019a303c2db822b01220d2c3ab405780ae090c5704057800a034c56f851d15ae015c06580d900c20a7c293816081a71e1457040cd89ea05645388908811f2a14003808e818f) (ReplayFast.packedGroup 6 0x27ac004804701aa0784570803b1292108c2c0807b00ea2b6c02f8add051e056440f8085100a06c40118a2f061200045578b0517fe047c25e82a50b3618dc476401595be09d447d80fd0002005459582c3094a2b5c3fd823b121a2ffc01e868706da20ac53e401f803e207c0428805006213ec40f80d515b602ec4a4858102b2001400084a5061205d4557873b015e047c25e82a501022b5c04f881f02f2108c002805519c6045c170889907e621643fd89028103041411d4031945e030c4b4401f8032035456d805f047a108c56f852304ea23ec07e8001002a0b4416184a515ae08ec05b865f003e00c2038c949103e342430984d5030a192432b867f083500ee6748c63045200640238423000a160403d807515c200dc3528ee3001203546a580ef1aee12dc768896d1a6e209c49c8a8f15ae31e41a2809f00e232fc04289b7003227ac6ff8d3719d228d4157800b0686318c114868f027a14640bc828f02b2201436684fb1c9e18cc49b8c01035a00ec041834101ce217c4ac8080810b001401e8107199901f60238375001101ee00c8005051e05640238581012208ac03b8087006e002411e8ae10b360dd40aa807b019e0f3416983a480f700145478368806f006402385810012001414781590b360dd40aa807b0122290c115808700ee2fcc1ce83cd07760b4c07f803701f901ee00280190012011c2cd805f06ea01ec40f815303fa108c2c080d90186035456d8add051e01d44b4818f145e047c29282d301e61f1c25e4047800e2b72004c047000a006414781590b02209c00480910456021c03b807d03422b8445a87390812095a03ecaa7124d00264138ae11272249c002801913d61604211807315c224e403a805f104e2b746ff8d3719d228d4157800b1aee0d0c25b8ed1034222d44c688bd11822b6c252859b02a6119477180c301b207f4004823b08b2000c63c82530d1e311c49485190d56046a03ac0051466253c05585da80e70634069406f8c1a0012036cadf15fe054a034ccfd00c735dc0fe80a5000a0024050870f0e062b5c63c8c63136e141c0364051800a28cc535402795c60b442514023981a1c3c0d84021881224a200fc4090bbe1a0435c4013904e004c570800703f6007c461859f0b02053200fc0571985004e5708013003e001c6618ad901622b7a00fcadf0046001c46088c3117a22d4252859f0592044403280d70bfe0084075894280272b8456f800703f620ec03180131202007c5e4898c803f001c56f8ae100d201ba009c00715be2b840098adf15c60b2c2ce883b0046230c45a811116360194395801f004e2cd2009c051002601ba028c07315c62024028806e80e7003c037ccc307a60f7c47d80a90111018e58a84e500c501a6003843315b1018e274837e80a32b8c2ce816b01b9008650b8b9f044e330200fc0eb01b500360fd858102ba053c1f1807f0475001e003800d15be293c56c400780a22b8c023800d15be2b6c003845d15c2044c03785050bf61b8c424810b0232162408a80cd146605642808827127204a400f801d004212cc082807d10b201a41208ad90a46183c1c8401f803e011c0068adf15b61174002800715c217ec08c8073003e2b6c0038ae102262d940ac804708ba001414786e30b12018c11d809104560a140808ad701960da456c4073894a029a034c1f115b6129466b82091202084457884910f8605c43d381c50e31018e00f800515b60a3c023800d15be019c053401f80c62b840028adb08ba001c0898b65051e011c37185891272209c066850102b228cc571800d15be0b541fc85fb0232042c4248051048e006c00f8023096a01f4666885100e618ec0f786fd012608ac140810115ae032c03483c1107901ce22e8007000a2b7c252807319ae047c315890106a2057c1e0880f11f5018e56d845d000e2b84089806f0dc616244138129127203342808159146604542fd811902162124282805115c601d40318247096a01f442c85d50c76335c48082110922084c0b887c301321c62031cadb000e2b840898b6500c60564023800d15be0fe422e8005051e1b8c2c485fb023202146068067094a2b6411d809104560a140808ad70196334a042cadb014e2b7a03ac4b301c1018e56d845d000e2b8408986e30b1217ec424806f000a2b8c023800d15be1c3c031894d00ea0d540534075801a2b7c0238ae305aa018c17d83f9069e2b62031cadb000e117457085fb109201444138b1d1202018c4ba8ad880c7011c56d80050e1e003456f80a7104e014458e890115c204a449c804715b6001422e870f023e03345198ae3001a2b7c16a83f9000e17ec42481130dc60084259849102e2018c0a380b5104e2b7c1fc8ae305aa28cc58e89010042018c0a38241127205442388d17010a238411188fb15be01d457240858042007458e890115be23bc33284bf010a051a05ac25900fa2b5c05a8ad880c72b7c2cc860900c60eac45940cd95b611740038ae102261b8c2fd8849000a04cc3fd88271272033438789fd15b2333453540cd95c22b6c22e800702261b8c2c48ae300de17ec4248bd102b212042598005008e00340538ade809328c402440a7814e2b6205ac12315be018429182e1022e105415b841f0b1a20ec47740a788ba02dc25e405180ae011e0958ae0801b03340068ae301a22b62006cad915c6))) (q (q (ReplayFast.packedGroup 6 0x25c465e8e6d0026318c3b3800d014a34dc157800b000235dc1a187971a9600147688e8f018e1a3c09e8143017202542068b43003a003456f881d1aee318c57089391c9e003c00280a51d1e2c7c017850719f60564037861d012e225c48f401d8806104c020401b801a07ec0368ae280330004570805315b10056006800115c20e2c56f805315b1004e56c800115c2014c56f81610e8a2b6a008c01315c200342c0801115ba000421580c518422b7c0298ad88023004c56d8add15c224e400087c70c3a0044300870d0e460e02009c01515ba004c56f8ae100a62b62009c0150856001400780a50b02004c56c80e917fa13d40ac85e9000500560008adc802735dc63c80a51a6e07ec6a5801311e6237467e8108802710ac40e8ae1127216046b0827311ce082c02684490a7d004600685a910e1003e1478004801b2b7402b8000801310ac03789a700b50006003800115c5000e059874e8003000456c800500122b7c2118018800302940ac8005051e16040018ae108460004048822b0b36090c1ba8131079e2fca000c001000a0a3c00180d515b6160456e842300ce166c09081fd08b2047c19e82b315b10006570800902b20014147800301aa160421185db129e2b640008015100a11cc07c859b0b5e12a40b182cd0475002600180d515b6160456e800508461c3c3a2800907d6003456f883115b2003c56b80cb011a027c2cd817f02b60da409080390bb6097c008870f0fa5004607a8217167e21144ba803e801f2b743e3834b0b360482006c00301aa2b6c56e8581084600343e3834b0b360482006c0090006035456d874515ba00142118ad7001a2b64145800f13b2058c21f8672801f0fac56b80cb011a0da411d400d804e00260018add0e1e28c4683890115c224e441380d515b61d142c080050846166c098817d02fe048400983dd079e0f841e181fd040607fc56b80091202108c31182d5025e03dc022885101e21fec2f8855a80132b7c5248ad906d216c44ba803f021a08ec07b80ad006a287c02281c7054a059442981710f6e1442001cad9004600142118add00061c3c00c400395ba2b8449c88270b36008c2c084230006018402c8ad7148a004c0068ada80072b8449c88270b02108c0048ae100460b5400f852300060d24002842300322b8449c8827099e2204494400995b630bc09b4003884616042cd882715c224e40098ad70022008c0048003081e243a001c00f00362b84011801f08460b542cd852303ba24e4413800302e62e6c03c80df003a008400040038036209c2f980a50b02166c211810f1a6e003c4138ae11272004c63c8c45055e35dc00289b700460cdc70a82d50a46077425b8ed100021d1463185af00d61a3c0bb813d1dc62b8400f8939104e37fc5cd806519fa000c031811a80232b840078023003e108c16a859b0a46077449c8827000a0d1c52280e511322b5c5f88139000223bc51887fb1872214c48785b1002201141118ab7082a36040e08bcc8043182433d401d904e0d34570401b95c22304661401395c230bc22c81fd021d00265708827047e00245fd817b122100260128029047e008c21182d50b36148c0ee800f104e2b840028325002600240288c70802700140118ae1001e007c2c784230b3624e441388ef0fda081458282b3054a21c2007c59b00460b540528005084600cc009802d001e07f40fd820303fe2a7c56e8adb08a6329422c8ad7080e03ec02e8ad90a4607745ea400f8046003c0b38ad9121d003e56c802305fe003c01b835b003a006c211812702a600c416a8ae10a4600843f28831022100de0528581005a108c09381530062008c2ed803702ae08cc04d861b0a462b6201bc423024e054c018823b0bb60b042424031814a01fa016c28f0009004e002828f004600cc052858115c200142118add194a004c093815300fe06844d68b8f107620dc41c802715ce244456d8b2113a62b62013cad716822b62009c00515ba32940fe8a9f0e0600e454d400d814a0014009800c80472b8449c8adf1062001456e8027194a008c51487f9011611fc56c8b4704ae219c3de4023804e108c4ec800515be2b845228ad700462b6464e832319c5009e0528d3715be2b8456e8a4518f23114157836f15ae0e2c49c88311c2612dc6ff803119d204b401680271dc62b6467e8ed100da034408481a300d21a3c1c38519023500c656e8adf10622b840188a2918e2022c12b8867013a11fa018cadf0d1a384c6ff80a51a6e2b8456e8a4518f23114157836f04a61a3c3c1879715ae0e2c25b8ed115b200dc068806d025a01a46238ee30235009e2678a3110622b84638886704ad008e7098adf014a34dc5708ee3084612dc768868d0b3631641c58e6515ba35dc522806d15ae31e456c8cfd02de07ec06885b100c604246a58c4f0d1e1af446e8d2b1c9e013a010c523081e0b5417f85ce803f24e441380208033000457081591452148c1478827008620142318622802b209c02140018012011c06a8adb08461604570800513d600dc03d8075007600041238163096a038c10687fb00e22b7c2918275004e03f2000cae10012006402380d515b600dc56e803b017600144f5894900fa108c2c0807b00ea017c1478159003e2b840048019008e035456d803715ba00ec05d807d00f6001402f823d084627ac00a80050032) (ReplayFast.packedGroup 3 0x340048a4515bd002656e8ad900060634029802b13d6011449c84e280072b64005800d014a0014004805f0856003c0768ae1127213e40c980bd017e03040ac858100e60244115808700ee000c56b80a3071620744df83a080070034052858100160024215807302b2003c0028091045601dc04380e917fa01bc001805f01da2b8449c84f9032602f405f80c10506126c1ce8adf0a9a2292005c00115b90026004800115b9002656c800b001e0294002801115ae3244004401195c22b740298adf001a2912005cadd15c20004005801b00a62b62005c00d15c2006456f8a45002a3994727801915be1a340088dff1c26)) (q (ReplayFast.packedGroup 2 0x2b84002800315b200244f5893915ba00040c6802b008a138a004cadd000210ac0048ad715b2003449c800b131a005c047855f0192164a005cadd0006002c006893915b61fe438780490701002e56e800100122b5c0058ae2801b2b6456e800100a620c456f400b95b232445e9804a801300240008adc8013) (ReplayFast.packedGroup 0 0xadd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008002000000040000400000000000020009000000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008002000000040000400000000000020009000000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008002000000040000400000000000020009000000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 84, 87, 101, 154, 174, 205, 219, 230, 235, 250] 0x400084008002000000040000400000000000020009000000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
