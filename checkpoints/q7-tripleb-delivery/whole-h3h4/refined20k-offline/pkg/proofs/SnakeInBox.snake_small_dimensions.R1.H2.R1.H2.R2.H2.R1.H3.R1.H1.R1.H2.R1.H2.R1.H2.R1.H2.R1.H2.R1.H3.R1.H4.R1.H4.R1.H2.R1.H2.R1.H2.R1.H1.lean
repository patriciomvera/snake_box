import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644b889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5d64234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d5254)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc35867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2022043e879) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c234467851)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d88a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e460881)) (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1cb)) (.fork (leaf 0x1b21842c857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12620c09803)) (.fork (leaf 0x16626c49883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1a432863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17627c4d893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1962ac45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf1ddc256)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678cb)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ca1d436865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21a432829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12e82c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xb215c2a819) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17e2ec4f89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b61742d853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf7de825a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21e42c857) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d432863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x19a2344580d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11a804)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61b43582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0xb215c2a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de33c5788f)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb6d66234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117195) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043c871) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c48851)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbfd782ee)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d8aa)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219431825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd9dac248)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbbd702de)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xf616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10a16f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd259d338)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfadee25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd7da8248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd0d9a244)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x20220438841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2d81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12689c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf8dea25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x1aa25449815) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba354668c5)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f871) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66851)) (.fork (leaf 0xc217c2d84f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xd219c32849) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d197) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca19422825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb4d62234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xed5d3254)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12781e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x10e1dd)) (.fork (leaf 0xf61bc3582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be33c4f88f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0xf21642a819) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1a233c668cb)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043e841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e234467851)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbf57723a)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219431845) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3d877) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1181d9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba56d236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x108a0f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c336)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c63857)) (.fork (leaf 0xda19422825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21e434865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12e8ac)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394568a5)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x124898)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8569236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219422825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xbe16c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xca18c22825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043f879) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbd5732e4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123896)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10218428821) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xf61bc35863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642b855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1941a825)) (.fork (leaf 0x1722644a889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61742d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2644b893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2d857) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e26c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x103145) (leaf 0xc05792f0)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1b627c4d88b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12581a)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbc5712e0)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x10aa13) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xc21642b819) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x104a07) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd85a9248)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1a433847) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb956b236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf15db256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d81b) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239452865)) (.fork (leaf 0xde19c2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd159b244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe9dcc252)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdedb624c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf95eb25a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xc21642a819) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1b434865) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c64851)) (.fork (leaf 0xc217c2d81f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11d80a)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xc21742d84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c434831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5563234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xd619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7506a)) (.fork (leaf 0x1a224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xe96433886f02b90e8e126825300ca0e8612f815886ef023407543759be225946f943719192233c0ae4223844628a4113436f8a1e27fa1b6c72d0e5228321b5c72b0e622832186c9f513f60c3429582ff06ba071c042806302b10b1644882c486cb27dc362874b0f050d7e4038154806300c44f743579c7215d471d42fb9c6238cc17d89b913f90d564fb87a70e8a1e1a1a9ca4903990d461b089fa869f307c61a434d98ce098c634434b922223921a4c2b102290d0e45589fc867b1a54347433b9c3a05bc70f43398d2a055219bcd7f0816360219acdf11be625cc4ba815c862f0ac40894313945e0432188cd531acd0c3e6df816d1b810c2e71e830a861b27ec295836085e30bc4723430b85e23912180c30113f90c264e289c114190c1e4e287b113b90c164ab8aab12b50c0e17f89fe86030f1c52f83c885ff27d4295828485fb37c42708df285f738c42b38e3285f327e44138aa310490bc672081711c850bbe3a6874b02a90b6613f899c85af27e442c8977105104fe09f815483a307444fa42cd90ae216450642cb93f621245518846858f0e6421e42c5911e0552161c36513f50b063a28a00857b05c42c1428d851a27da15dc9f502be14940ce426d864609b215cc9b7133d0ad60ab8256855f0534143428983fe0a32143c409080a0562142c1cb13e90a0e4d8897f13b50a064258aa1109d09fe495892d02a909ee42d885502b909de4e38a0084df23b44738a0c84db0c6c0a24269822e04640ac4267909a27ea125ce611ce1067e0cf8cc68493067c662423f833e330a11ec19f1981040e0818be08477040c5ef423582062f72119c10317b508c60818bd8831f063c5e9422f831e2f42116c18f179d08ae0c78bcc843b063c5e54195832a2ed210dc195176508660ca8bb0842b06545d74211832a2eb2105c1bd16a508260de8b5083fb06f45a741fb837a2d320fcc133166106be0d78b2083ef06bc58f41b383662c4a0dfc1b31621065e58181bf032e2bd20fac1bf15e107ce04e846f021107c61d8814483df27ec29182f706b9071634186851419070e66c8cdb036f1fac17c89fa833f32ec0008cbc833b071c4fa401f8212007c087419993f20cfc0128346832b2ea40b38baa831f2f1c5e4816182c227d20c2cbb7148a2ee20c1cbe317ca05d60c789f482072f540b58bd681f303e45bf400b80162e3c5bf81750016066c0de8b8f02062d0c5a98b6500162e445b68b7682eb2d5c51d8b5882072dfc59c8a331675002e0e18103037a2d540cd8b47036e2cdc0d78b27030a060c0ca8199033a05d40058e6f1cda2ada005c00b158905d60ba8ad2833b067456e419983322baa0cac19515f5060e0c18b0a830b067c58c4103837a066c09981af03662da45b58b5716b22d4c5a18b4516722ccc5908b130206065c0c28af315ea2bbc571813515c1040e5818afd0205070e5b68b7a837f06fc56f816315c106fe0c28ae2837b2d240b48b4a833704cc0db8b34826706f40df819b032e06145828b0715fe2bcc57a8aef15c604cc57041bf83662c520dec1af164506de0db81b3033e2c5a0dbc1af164906ce5868003161d06be58d81651639067e0c1819b1611060e0ca818315f106560cc819515d106660ce819915b506760ce819f1cda39ac55a419f80162b0a0cec17515a1066e0c1819715ed060e0ca818315cd06560cc819515b106660cc819b1cd639a4559419b80162b020ccc175159d065e0c1818515c9060e0ca818315ad06560ca81971cd2399c558419780162afa0cac175159906160c18ad5030a06547328e63155906560058aba830b05d45644183830606147338e65155d06160058abc83072b2c0bac9eb158d002e4f38ab88013002453e800a82e7002453d800a82e3002453c800a82df002453b800a82db0024539800a800f002452d800a800b001450e800682d7001450d800682d3001450c80068007001450b80068003000450a800282cf0004509800282cb0004508800282c70004507800282bb27b44f48a0882b327ac4f38a0682ab27a44f68a04828b279c4f58a0282871f0c00141418f76002a09fc613000504ee30480028273173c00141378b9a000a09ac5c9000504ce2e380028263001c2de8004825b001c2dd8004824f000c2dc8000824b000c2db80008247000c2da8000820f000c2d98000820b000c2d880008203000c2d7800081ff00242d6800a81fb00242d4800a81f7166400440f38b2e002206dc57b0011035e2a0800881ab14f400440d18a760022065c537001102c623d8008815f11e400440ad861a0012055c30b000902a61848004814f0c1c00240a5860a0012051c30300090286180800481330bfc002408585fa001203ec2fb000901e6163800080ef0b14000407585820002039c175000901c60b9800480df05c4002406d82de0012035c16d000901a60b5800480cf05a4002406582ce0012031c165000901860b1800480bf04e4000405d8162001202dc0af000901360568004808b02ac002403d814e001201bc0a5000900b6051800480570284002402980f20012013c077000900960398004804701c4002402180de001200fc069000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x333c10a419f993a067a0fdcc9b03f507de64c81f683eb32540fa4231981208760c18bf484232e640df41838496060c118821d17762e5c108418383062f9a125cb8104932d6c5b7418995de062211fcaed0311082e11f820b0826395a105c20b1cbd08fe125823f0826395211fc20b1cb908f611e8e1b083a384211ec33b1c4908d611a8e19083a383a11ac33b1c4508ce11984211b7908ce1878dc88387070c2108dba83870c3c6e34005846600140e18ce4800b0014679423388463402116c22d0466070c6714233800a33c2116c42319fd08ae115822d03863382116c00519dd08ae2118cfc842b085411581c319bd08ae0028cec842b108c67d419f833e08542168caa842b109465c41fb849207ec2168ca883f7109465b41f7847e07dc2168ca683ef109465a41f5847a07d42168ca483eb109465941cb839608d405e8bbf0459072e0c18bea837f06fc119822b042a2ef20dfc18317d106260fd81cb031207dc0df81f5084d0f5e02089ee8777384c0fc8e14868f36a42258da6859300044fc834703320f5c16441958aa615a42b28194812f059404b83ba827b059c0c5815b02790d8e6bf8d8107d20d8a293c00110161f943e2452382ca187430a43f980020fe203fc165016a025c03f42b7856e27da19ec16706790f7e0b283ba860f0f7c500400980120c1a144c9f705220a22290c3fb14ca0ff20d3c0a3015613120d2c9f3034a29040d343138626044228ec78513ed02ce0b480b287870f0c4fe451b80021f1228bc84713f503be07789ee8a271e1c4fb45118f0627da287c8a913f9141e00082c88a0b000c303450182da247a27fc82f13f113f641689f885030a044fd44fb90a227ea277c84f13f513b642489fa89d3059c09e43c1878227f21e2c3c513f90f1e1e389fc87970f2c4fe44e782d61aea074c0e913dd03ae07589ee81db03b44f740f181e227ba19fc33f13f100be0b1802e839b07344fa417782d605da0b7c16f0a8507260e489f4835706ac4f944e5834a27ca03dc00300f506860d089f289c7069c4f941a9835227ca270c50113fd0afe0b3868e800f001c15f44d5868e27e21a2c34513f10d061a089f889a71bc44f944d18dd627ca266c82513f1132e37689f28977209c4fc44b782e6276a254c82b13f10d9e1b389fa86bb0d744fd44a59342280224cc9a51401123e4ce8a0089071e244fb4481934e280223ec9a3140108664cf8a0083fb059430a41b38f0a27da021c78113ed0106021804113f217744f940bd843202f45ce8b95172627bc08f40bd83fa27bc5b68b7103662d5c05e8b58865f0fec1438407080607940f48a0a8347068c4f94327864e0cbc0a2447b940227243a283e6818f0324063814488f30ac4028810888ef0e6414383cc88e312240a2436193f60d741b082ed004e0562233c9ff14da1402213c42716010bee17d8e3687930bec71a41fd83fa2e220c4c1891659072e0e58b3c85b7097c12e89f902b20b6c1e4834688c30274158824c88b320a44fc4451844a291c11443739a5e0dcc698444798ce1da4634443f9afe22fc6c04433803e0562217c9f9067e028c1a0442d9942061464f442998e631d46338c6918b6296462943839a5e21746984363918a283215bc6590f0108263c9878283f314b44c689fa839f073c4fa41bd936226b4506419b85be15942604195934621d44fe418f8bae209a0c2c2b713e904ce0a9822282270d8c4fd410d82c6174a081c87d10f2055207cc10d1462044a07bc4070806282a066cd2f070634c2005c1850852040c0c781af178a065410481f9001604cc0cd81bd174a2e4c5d38b5716da03dc5ab8b93165203344f740f796622d1407c8b5717262ce407b40f996a62d045a88b6716ee03e45c541f983f22d845b68b7484132db41048b77171a002c5d3442983062fba0c2cc03180210a45f8818517e510a60d78bc1045e08ec10dc18317d906be10d842903fa2e340d7820916f110a65d181fd170e2dfc5d08b95147e2e4a0fec1af16da2dd20d9c19716b906be0cb81f916c5065e0fe8429085a06bc0d98427032d10b60c48b2e8853072c59f442795fa016457f4425995a001c657400599ce0014674442399ea108c67a832119ed108e4fc842319ea0cb467b442393f6201467b44219b6a11d46d9441d9c120dbc70542fb85f638cc2aa8e3085f70bec50044139ca205cc729420b9cb2002472d420983f22d9c10581cb03362d0a0fcc209082606240fc441383962d020c4cb2913de023c595418397c606245f1818313ee1b245f2418993e62f940c489fe84fb319c13e8c6883972ce404f8b3a838f34a469e8d3f1a5e34c46918a6f1a31018e4fa81c700c6072a206c16902b10fe6179832705910fc6094815887df000418c82d305910fb66f884ed1be50e461c8885d13f10e4e4fe8393154a22a21c9c8a113f90e261c9838902b10e8e1d183eb812a05621f4cd7f1b020cdc46689fc87cf28044ce8aa5134907c61d681f081330fdc04c83fa82eb05d436489f6879327e412d825d04c205641c283c914150f86100820302890f664fc83470332132426080ab07b10f7e4d98921134d0f660368158853b1e6414e89f287af02140ac43d393e605fc4f9814b03aa06a21e4c9f90a0a0e1c1a343bb840601fa02cc05913e90ede286848709810ed626e84df02b10e9e28385131415) (ReplayFast.packedGroup 6 0xb461cd82f505a1066e285819a85b328044e482d88423084408f45c58caa1b1c1e1c5eb0b3d0f064fe83c30781170e4fe808d0c2615941e1ca71078514e60b5815c884b29b416341af8b86301c4fa89f317e607740d78c0f18450d1e1a38538861f0d1c18743e98b860fa20fac5c103e908ae2e0822a845b170411643bb8b8210920e5c5c3039506262e181ae830706242e18182817b170c05e42498312170c124421d8b86062410e42098b86062410442118b86062410841978b8606240cb423b801608ea19dc3bb067508f61dd823c846b0eec11a453d8b8a14f229dc5c50a75070e1a381c284670d1c6d2823285c717146e842e18b8a374a156c2e105c627f2144c9f7055a0a22311c14503e20bd41fb40238346008c0d4428d93ee28f41464621869a31ca2e3c7e50b8d187e440888302a9179e4d985e68c3b02ec087461b881e02940ac41d18392293c0e8457993e600fc14d85788c3327f41cc82870601105e4fc80350689103e20784171415185618c831f0289184e4fe808d0aca0f02308ca010e8a272c247460f93fa111418045dd93fa355c19b85dc86ab27dc3a289f706aa1e9c54887808c1b06242e1821d180d182e14d80ea8c132034078c90911c903b64f780ed145203c2303c08704be08a2302c1510c09172e2b285ca8c0b00fc28c81ac8c0727dc0d984830caa0bba300cd1b13f634f469f83731a46340c68642c7888a0b1a2ffcc1903ba1cac4f945fd8b8a0d1c6eb8d1b13f6343c6918d3f1aa2358c6bb8d8d1b3e070c6e98ddd0bc237646e8830f1b3636246b98d5f1a9e17ee69c8d3b06e6340c2a445e1877637ac2f08545047a08d42fac2f107920c2c2fb422f8ffe200c0aa400b8b8608bc2fd8c050bf217d400545fb8396002a2fcc1dd17e117164ff8dcb091637322e1cbb702a62ee21ddc3bb13fd06260c489ee8b8317042e289fc868f27bc1a385c313f117de727820a8beb06bc05e404993e600cc2868151034500c60248031005d17ce2ea85a702b1047e5ca811f172517c617b846507fd17be329865702a9014e02985ed806600ba023c031008e00ba2f4c07102b1179e49084a48b7b16f427f437986f205622f1c503141517866fb8df905fa37946f345cb811a172a0f5cc1903d6306a2efcc07046117766af8d731b11065e5b68196847f07940978006831308fc020818881df3434691402181de008407545d593fa0224204830083bb30640ee8c1a8ba735fc20d8d808ba327cc0ac8577007213922e7cdd91bcd0b964fe82e113ce0b922e6cc3f188d172e0a8822086e335fc1b88d808b93054426345c78f96146a048c0910165171666482e31995170e6d384571b51170666482e1199512a626d84a88b7f1f5c49845bd94fe13f22ddc269022916e615f81548b6f35dc6c645b580aa1602065c0cb141516ce0bb815889531364505445988b22a7425445b18c6a07f22d7c86310c2283205fc0bf018205122d6c1f90a56145a2d5c7d10a4d16a64fc8515007e0cfa128c2511492094a2b3c5510acd13964f984e5148606aa2d3c9fd05ba10141e545a580862a4428945a384ba055c12a4181830205122d0c6c70d8a05522cfc5d702191676019837681370ec405f809a868b0d0452e83448b37097c04a82508b331b1419e4597924624940aa45958f9a146a2c9c56f0aea123a2c8c1df03ca0a1a2c7c14507c204f212bc1850556144a12ac255146a095a1a9c9f506a60a122b3c5670431160e18e80c10ac511c6243847086ef27bc14d837685670a941598a0a8a3b1e843c8851c85a30b442834581806603040be802e8aff0bd4283457d85aa141a2bdc1850556010a151c7a10f1e144a149c2930546144a274c15b09d115e64f9851902a206860d08a4b034515de0ea81d902b115ae04683c287bf27e416f8519067d026e04d808107bd158e01a8191005d157e32881fc88af115c47c89fc8abb0cc419981448ab302344fe4557924e24a40aa44558aae23bc22a89fc8aaf23cc4fc42e185c21f644fc42839b1a363c19b8d731aaa357a0b9c8f102e61e6c14143158a160c5427045559ab635d22a7cd5b1add152e69a8d4a8a93342468f42159a1234920fac1f50429151e6368c7e872f310c62b42fb9886317210ec21d1869060e0c18c1084972fdc60842498306302a118cbf7181508761048231184108260c1821d1819060e108818317f1064e0c689f702fe064c10489f2837f163c1cb4197832e2e0c0df824b173508460cb821104922e1211ec23d05f50cee19d82fa8a8b37bc6fe45439bda37f22a0cdef1bf514fe6f68dfa8a7b37546f1453b9baa378229ccda3046514de6be8d928a6b35ec6c945339afa3642298cd7b1b2114b66a98d68889734ac6a0442d9a5a3502213cd2d1a8510960028d14833f322c0cf4423991a067a210cc6518ed10766318c768827319463c423b987a313a005c00b185908be0058c2a832f08bc0cb8b5e845f2d6c5b9420b9c92082a10dce491c9902f605e8c14839702f4609400b817a002c60b41af83962fea05ec413043608ec11780bd035e2f0a209c1cb17fd0fa60e58bfc8417392c10542f19c7e0bc217dce2d05f50f2671483c8847b381c11e433b9c0a08f211ace03046908ce6d88232838736bc0e1430f9b5a0c3c2108db8861f0c3c6e2400599ae0012116ccd5045908ae669822a842b))) (q (q (ReplayFast.packedGroup 6 0x1b5604e810a81f703ec30946d3806a00ba368c9f908920cfa367c5a307451b3604a86cb881e02ca364c5d302b21b0e6bf84151b0117ee68d89fb1a1e348c2fd40039afe36042e9800306e11b062ba856f060d1afe6bf84111b011ae64b5897114191a7e4fd8267150613ea33bc85f02b90f2620783fa86170f2418545cd8ad226cc260435786ae17322f0c3570bc117f61ab86770bf9183635c869f0c19152e33b854a8a5b19dc29643118cee0c420c1c69f0305092634f8248832f1a7c0cb434f8d720d3a11dc6b90475002e35c800b187a3142178c35705e10c2e1ab830a8d7b19dc6a746bb8d7230ea33ec6b91871197e33b8d508beb15a42a98218898b0a9c50540db82a2154c26040cb898a032c26080db098916a64fc84490b5108f61ab823d0be9087635c869f04920d3c2fc821c84e709cc5054591940226d432f41a38a32068a2b3c47d155219f21a1c7d706851546500887b0cc508860a88220870334641c08d1a8853318421441e98b2207a407b44e98aa228042b48567155611f20a3c14709d11ae66178207186118866298c5f0c411ade2648a4709891ad61d084508cf3362433c46b38ab237a22bfc80b101a05522a3c4530afd06060c3818083eb151c0fa46b187fa28d41ff46af987e0d34623864c8d53054435446ad890a154c2e446a98536181a353ca6d08791a4e22986928d4b11ac351c0bb0879082634f8b7f023e082209ec14902791a864fd852b06520d72108c2110d3f2d5c0628b588ceb312462d86748d370c3c69345c98a1a172234bc7390e7605521a1c9fd11d60d0a349c9fd05be170a29cc415119214e227ec041007e13f2312c5730c490e2669783891a611a460fb8c7119051a3e1cd81448cf307b46ec428d83fe0a320fbc67903ed07d633c81f483f719e40fd44238cf2108a0cfc679033d1a36218843707ed14e629c81588d170bac28340c981920144017468993fe11fc342c50d09c11a0e0af84d6806f0ffc01b83f6838f34a40e342b9940221ec15c46819402221c24745f7829e137c26345cd9abe35e429b817d0a7e0cec17885f706160f2411a8df71bd215641a38d8d050610fc6b5444798e610a422385cc84431594110448b891627fa33fcd2f10ca34c233ac34d18e10de66f88df312ea19d2066cd2f1a6203341bc4091810e024219ec92906790986130825b14150e9669783a51a6114be4fd852f00ae0d7233ec3b3091d19ee04e846907ed19e664882a1191d02f605e8c07181d19de6a383b31a8919d66f8863d1be516e62ab85b88ce7023414d8671844219be52b821e8cdb27e428582d3067d19ae328865502a900f60ed81d7141500ae01e8045005602ca00fc469003d06664fc844305be066228dc7cb0206146a323cd891b1610fc6b5854e83d307840f482868c171e9c02144218b1a27fa209c4210826319c6348c5f14b2314a302c8eb10f623922e0c00f002207c4179846507ed14f6061853b818a1442219cd2f1a620dcc43689f885c307c42348099086508ce11982e0845708cc29d41f783ee08aa0e5c1cb184d02f605e8c2885c30b8429e42e385c2377a116c2e31b0a3672002c22d0b82001468b457d845a344a187c22d1a210b8e18782e2838736840e142a1854227ba186c2ff06190c9e193814508e215f22f3c64713fd15ae4fe85650ad5176614d860480a702dc02945c793de175c2ec860b13e516ae3ff85c68ac7179c500451d924616aa151c2a313ed123628e89f6864728044d98921133d0c5618a89fe86370c8c2b1402d80a200b2168c31b091a0b42317c8890c5d18f627b863c87f3121c1cd82d507f107460e889f488b311644fc45a58b4a27da333c7390d261b1415f45ff8bfe306a125c3e9049519964e384808cc726dc23e4661939611f232fc73d0431193e4d98a0086d71f5c4fc43479b3e070a112c8751401031606289ee8223043c511811082fb0d1c29d402d816e05f42f6402b805600b4112429d9b1207b61718d9b061d017660c836b1835013660c81ed18350116022805d044900f601e804d0449024600d801900260e8404841b393ee0a740d98a990a210e366988d2f06fa0e341c8c9fb070627e21c0cd2f14de34c21afc391070227ea196c80906bd0c86196832113f620144fc40a981520562326cc5b18e108464f78b6d0421071e0e386008c9700e40ec81ac812309a404843a184ba0e822cec9ef088a27bc060859c8bc7222431b81fc8aff00d419f43518a12178a089c9fb022629841a8457d85e60e6c2be42db891a15fa15ec419057903a616d850b13f10096012802701d102d605a80b7028918f627a815912e618f2324cd8d1bee367c6f481c30ab30b846ee43cb91d615641e546478a560c52322c65d0cb60552321c9fd05ba0f12085c109146e042a1e5c45511d60f1a1a2c9f70cba0d121e2c9fd079628ac1e2464181460dec0ac4345820e040432089f685b70b6c4fc42ff93f627d4027852b06a200a417f408f811e27ba16dc34500760b6a320c7930b42144231fc745139226a2001c003082a056231ec00302b918ee4fc82df07b118e629589fa839b27d40e68a23039d18ce14d82208b2b201c2ca463182ea1382316c2a10441050e32e82c4827f18b400f809902b104e609c8143027d18be32985b08c5b045c049810e8c5311bc312c09d07ed184e08d811d1415) (ReplayFast.packedGroup 6 0x340c2e28d0d038e34a4213852d031627e42c385850136119429584f90942140c25984af0a1a37fc17f858f17e2004403a82cf0d620d9c1d080af043e021c0ac815702ee077c50581710ada10cc15e418b9bfe1a142708bf103161c54118832700ea3554358835d06ce06c40578c19069e0e5c0fa85fb0ae612b225ac14507c204f21dfc167077e0b4c1c989ee877f16344fc8589140224b41f389c1138a15d40b382791bae21ec1d988750cc2314c713852b18f614ec38482a10f2e1e444f78433013616142c38dff0d0a2fc415e84e10e2a01d4314439381360be63888144857b11943968d6b0c5201d417b80bf1bca10f422d844f1aaa340c1a68c3f04220fa405e8c4b18be31cc29c830f0bbe1abc0fb8d0d038e1aec11d841d05e210b41888d770a6e27e46ca82ad06de128428184b3095e37c4130821f06ae023c06e86f50726348c15e8d1b06a20acc17c80070bb607941df44ad85ee17c434180a50956129c11f42798b1228041d98aa510ea1194156852b096a12b425c84bd12420f9c2ba89ef013609e425a897d13f21384169871484f309e430f81630b1e01d41f782cf006e27e42e2835d09c2013c0d881b9074216ca13cc2790df71a5449f89308cc3280423d892d125610843358354877f1ba41dccd9502fa14fc19d820b061608d46fb8de90ab20d1c6c68d770d7635541dc83bf0d49091e50087450cc108e6123823904450aee38a814500aa0aea0f1c1e302b1198e06f80b28c83097c11144b791ee12da26dca010e7a198a26cc5c50e0e0bba1c2cd0d038e34a435d84271aee14b429b838489531bec1cb445d88ba14ac3508367009e19041d086f0847f136c26c84df09520984159821f010e08fc0ac462d8cde18b2398c03102b11a260bf86888e5b0ee41df82d5017e10f225bc9af096d03b61eb80ec831f27e4404818e80db01b410f472b855a01d4169872393f223ac391472985620aea342c17f0d091c560c887148e4f0dbc270472393f20d741b4880110ba16f62de89f88b3305840ce4279857e16640a984c684eb09e413a81588e43177c38fc5f90df11b5602b82b10da91c3e387818b06191c763ce84828e3737fc11a471990da283238bc055033900ae043802a879f0f3c1e8835c8d2f1e4c34b85108c9b311c32681f68bbf092c2ef867c814701f405183688e270974389470f8e1e0d7236ac46f0da9138e2718df08e2b062c0a24713829e088a388c0550b051c3e03a814503220c32386c3a104a11c2e28485030966098411147098e7a1e4c29d4707925616aa382c47d1556086234fc0bb05620274234813e8a771444544848285170a2c29d46758d3e27ea1c6ca01124211ea0fdcc7103f509ce68d83970cea07dc68686011a4614b4211817903ea1bd41c682728d3f37cc206893510b61a7a32fc30f0cbd116e220845b0d4d07e60fc89fe841327bc5b682088627010418945d1802a004c00b85d0897734f4296436b87063412192c36b09750bce19282f28e0718dc45a470188d210922cbc399088a086e23480bb0d4d082e10d820a89db01642764595836e1fa433d434b8cb20d2a146c9f705560a32107c57d1a4d069601c81a480ff083c03f420d8b2e16540aa415b8ade08340ad45a993f20c742d446e18162282a36fc1970461197e693863f9a7a1aea28dc9210c7d108e36e86e0877735e46c6438b88d202740884215818e11e20bcc2150dea05e41c18d1b0a910a3e32d86d884fb09841c5828e84e7319c634827d04e5049e40381270a3500162118004833f067c00242f1833e0eea10dc2f1043514b632f852c8dbb197c6b246bb8cbe358a0e5c1cb0d7502f605e86ba83f732240fd467d984a19f22fec4450bf917be40085ee8c17182c4fb45478a8e27e22b3c5671401171640185c48d571d0449286ab0b3101ee01c811903b2012c03d46d991d603c235ec6130c391ae635c8df285d30ba428346a38db237c2271c96b1be50e160be8d8d0dbd0a3e1c283a0851b27dc147828c87ef0d3c17d42678352287c27141af835e19f20bccd3b0d7900a601483fe82d7027436a805913f60fdc09f81b702d609ec133414782f2051a305c66b0c1510366f88df3066a13dc27a840c8cff11a43514545813a0ac408543759bd217842a28dd91bae0dd436e467986ae357c1418df11be635cc1a384f712ea156400186790bc119de6978d310cfe19da31ec9750c791bfe69186f48dfb031414580428bdf24442f78604883335fc6c084118822106450541a393e600fc0d146fb98360d3a29ccc8703f502a620d8538805300dc01480a88df3308c33e46f7886e365237acd390d791bce1d081590de3021c10f46e3856207ca012c02502b10e161c282608bfb023423b4289854a001a05cc9f701720a222fdcdd70c02197c6b18d6b1aee14dc0be8de50bf617f435e8d7f1b02174c37188cf06f11bbe52b824e82b7056c23046d98db237ca376c34f18911bae04c83a0886734bc698843310d22832374cd7f1b02174c29cc8cf0a711b9e6c48d231ae61b9669c86bd1abd1b8e6b58d650dc10fae1ff83fb05da0faa0fbcc8303ed1b866bb8537050605f436fc3470a7e15646f486dd9bee08d411e46db813a11e22b0c56114150bce17985068db313d427b81588637024c08840b780a202dc18d46d78cd60554189c5eb021903ee18980fb0215)) (q (ReplayFast.packedGroup 6 0xdb46b583b8806f00dc0ce8056808709e46f281671402187c38289b7069a30fc0c480bd1896317c6398539061e08ec20e82f1135626bc1918dd71c4e1944335827f0b560f9c1088d1b138e27142ef82311a4e35ac357842704e607dc188834f1a1a18042ff8d230086108a0b3c257027a015c022ca29052e026c23280a306a6018c0228145017e00c401783a102b2186c06f8095016504f64db85690c3e059c0278055028a000416781550742087c04785230b6204f20b3c9b70ad2028c1a98063008a051405f8410827b027c2e040458c3e000403a807702aa0d741b4848d0051010e21986f4806f08dc12182268023163405489ef0136004416982f88023162450080110e0a26dc1a6866118a630fc29d821107d202f46258c5f18e608ec20e8c7b0a7200144f7809b0f220a8405489ab135e15a41918dd708ca389c29589f91a060c3c01b8043056e19640c287b1180e10cc607842d0e421abc0fb8d0d038e14b402289f911d6280438289b7013602a42b48465055a14ac1b784a10a0612cc284818f03be161c27c843b086e12f40278055028a000403a82cf02aa0ef41d0850f0b6101166ff868509c22fc42c2858703221c541188327000201d4167872b1aaa17bc02781b10d76346c1d08c191a460d3c37a83971abe07d46bc85490a6e152c2aa8d8f0c8e08ac0e18559077e150419d820b061608d46fb8de91bca15cc34185f70956117411f4043806e31ec2c48a0100221c144db834d0cc2314c61f821107d202f46258c5f18e614e4681830f13f208ec20e800513de026c05485690646375c2328e270a5636543968d55008a119429d89ef0b1228040088705136e02a415085690a5612cc27c8043086a07c402a8031005e028c1d0821f01b2059a021c5890cc2314c00889f91a0600dc6ca84650a7627bc5008705136e02a43968d550a0614242508df10a1a2fc42b482a11bfe026c2c3813d18f60d3461f821107d202f46258c5f18e614e418785df0d5e07dc68681c7047610740028d29084e14b435d84f909661e444d589af0646375c713852b008616243308c53002227e401b853b13de280438289b70152140c284850d17e20a846ff8587027a1e4463d89ab135e0c8c6eb8e27138e271421982bc80870f9c495866b0af6010c3d88433057a05e40278055028a01d416786830742379410f8357011e1bd42d88d2302aa171468d417988ca028c031809d017616ea022c5850b0e37fc34284e117e2064438a85df03e2000403a82cf0d5e19ac0fb857b1a1a301c0e38d2904621aec213852d095a31ec5008705136e0d343308c53187e14ec10883e9017a312c62f8c730a720c3c2ef86af03ee34340e3823b083a001469484270a5a1aec603823113de0a842b483231bae389c2b98de5008a013c0d883a118320d3c1cb81f502f20efc1ab40458aea19ac2bd853b0542280438289b70ad20c8c232835d06d217140aa836d0d62011406a813c808b131c09e814f06fe035c0ac81c904860112256c58f009e06c40dc83a11832093c1a78095072e056435181f50bee05e4256458f800219ac03a89f908ca0d742e28155091a18a2287c08f043d12f6051872b00c60514208c0310de50ff64e383e683bf1424259850313f223ac04d80a908ca0ab42958593146a15c4495827f0bde13e421b82ff097a0154193814500ea0b3c1d08227043e090c0478087039e16c4287815907fa077c20844bd8e1e06741218606895b37941ab448d938e0db21dfcdf10d4612ac378436d8b62245c3f486350693226445a4167813a0d2209eca0113de11942c98a350ada24ac335857b00ae02ec30981148153080409e403793f2162450080110e0a26dc29d89ef01361e4415089ab135e15a423282ad0a56059c49683e70b26271c4e283bf056e23ac0c28587006e161c4e3809b08ca14ac25085030966142427c843b086e0ef403a807d028a015401880630de500de2c2843709c2064438a832700ea0b3c39586b1006e016402781b1037205641d0814f02ee13ac10f808f0a1e231420880a906120db400385db10d612321dfc5891402004449683e7138e164c0b389ef013614ac1df84e103221c540f880750c5112363438504877b27e447582ad0d621c8c01b83bd014a013c0ac83a102ae05dc10f81df011e104428743bf8a7627bc2c48a0100221c144db8e270cc20c8c2b489ab02ce24b42c983e7138e27144d7879113f210cc232872d1aaa161c6ca8dd718f60d346298c3f04220fa405e8c4b18be31cc29c8d03061e14ac3428bf10bbe1abc0fb8d0d038e1aec11d841d000a10b41888d6b1aee14dc0be8dff0542128428184b30a1237c427c83bf086a07c402a803101460e8410f808702b2055c0bb81df083236341a385590a820cec105830b046a37dc6f482791bc90efe284853b13de162450080110e0a26dc7138661064626ac0b3892d0b260f9c4e389c5135e1e444fc84330b0e14ac3428bf11bfe0a8463d8dd718a60af213cc2f70d05062e04380b282e3039410f40118842162450083bf0c3e058c4f7809b00220b4c25a401198f616243308a010e1230fc1df888104220fa405e8c4b0c3e301c60787210c4214e462986af03ee15f411d834d083a00144f785870b0a026c33580430f6214ec3cb82a1091a15ec0b182791bae21ec6ca83b310ea1194713852b13f2) (ReplayFast.packedGroup 6 0x142c6818c7b069a314c61f850d17e2062405e8c4b18be31cc29c830f047610741788a0106de04f401b8de50152161471380110a560f9c490892d1256375c6ff81b1039202fc1f0816300aa00c4017827f0c3e018c0ce828507ae084438286c90486177c118856913561abc2fe843303ee35542168d0d0622071c35d853300ce35ac6bb8d8d045606ec2f782cd1b2a11641c2883f1be237cc0f0c40d12d607143978504837735ac29580630d920a142c384650a16340c2818d1b061a348c37a8d5f1ae636240e185590bc237640f6822d1b2a153c21b854b07d6152420781f503ce12a2033c5b106da226c44e8113099a21a438c40378b1219842c6801100ce057c054852b0362026c0e480370ae602fc0a284dd09be166c39840a38e2600aa033c0a9000a004410382030b4a06140d882ba800b019c24380d700ce122c2c4847b18a630fc11d834d083a122424380c5140214ac32a8a890cb219444f78d950b1a084463d83e9017a312c62f8c730a72001402b846b0562026c1c980a3058e11c438a89f91a06045c08c8d550b6a0324042830f0d462fc41eb80e11ad6177c0dd843d0d5e07dc6ff81e1040e13642d1836083c3122c2c4847f0912121c1c98d031bca389c50083e7043217d419189c51bae07841c283d11afd07be0a8863283c3162450089af08fe122424383931a0627e42c68de51c4e14ac35083690e0e21742d086030f2207841c28d8106c6225c44a8977099907866f886a3092a08fa042ca0110ea074c10384d902260d7404283f307ea1c32099cdf11be61254320863c80cf031403380570dc5019e0628c3f047616247138a010a56195432c865113de365410883e9017a312c20981e100ce081c3a2874b0efe1df43bc82ef18a6187c63d800101520d3462f8c730a72001413f82610e4e13646ff868509c2179c5f88d030bbe0c3c35781f708ca026c16381451aaa015401881ef06ba00bc6f282ed07ae0e8426581330ad212c424f84811bae37c42ba89c704a235ac1ee822684c302a4000839313f1089e6bf838480cf078461f823b04220fa405e8c4b082619646ca89ef0ca22a2432a80c50b12389c50080110a5602a41a6858d18f6198413f81d318a635ac62f81b108ca026c1c98c73058e05144fc8d030a72355402a85b5006200bc178830f17e2177c35781f71bfe13842c285870a06089c19185f51bae019c2c48a010a5600dc0f784a3076a1c1c04385a100f2180a033cde504c21afc3648071054a019a130c3851be21a8c251809504be021c10f829701be1b2a12bcdf10d46128c11fc08700f1089e23283b3087a038405142238fae1bec19e41e193de00440e441df8aae08620e9ca0104fe0ff20e4c1b101361c520a4c1490445019e03384c300d201840e94071829e130426184f106a1019e038806703a506fe0c2859883770ecc43d86a483730bbc10c41b1875a0bca0c7c297141505e6188853082e3055c0ac416787420dec130413d8f2e12da076c2110bbd01e6150862c80230ca4008405d82ae0974127401180ba004403c80d780ae122406386e2815f280439e82b880bb01744f740a388ca015c04e82b1018e045202ec0110936125c244846500ba0d346298079091616247138a01055a14ac2c6809b072602fc63d84710e2a27e4681816300aa1604018802f01462fc41d08189017a002c20e82f10162011461f82231896081c62f83e718e6271c29c8d6b061e02bc10885df0d5e07dc07686590e4616940db8185024e0c0c2c384bd033a018c150829714520a7c06f824102b20d9405985ef081e035c08940ed8a5611940518d03091201e405f849d1bae124c6f8847f1bca126c6ca872d087a355417282e71bfe06fc1c289f91afe1afc37486c907a20f3c42d815702ee0da40f08394816321ec44188810766168421e8709015f039c0b8405d8b120044245847a808b280439e8043936e1c12015c3a100560562008c0110daa27ba008c01101520b4c1c989ee806f15cc13c40118b12280400889f9008627bc4fc8589140200443a5861f0b8a058c1d988750e7a02a4103866108ca14ac04d8587028a01d4167835d06ce1ac402780af074200dc257870a808713644f785891402004439e80a9040e1984232852b0136010c0278055028a0b3c1d08045006d010e054852b01460d7403a80bf0e2a05142708031096612bc0214045896612bc11140438742088a01bc4e1037606e412a40118b121194500852b00222a440ba86c70d8a18c46ff84210c3e16142c387050d0a0c54250850309662fc44fc8d03015227bc04d80370cb2095c0218011152214ac2c481750d8e1b146ff84210b0a161c3188a010c3e128428184b30d0a2fc418a89f91a061c144db80a9055a0dbc4f780370cb2095c215843b11d6026c2b484650b2615b40ef892b052e28a42f78a0b05fe011402a814500ea0d9c1be80b101da1332022ca35055a14ac051872302261c3c1d083db016202ca021c13d008a015a01bcd9518f6280430f87050cc2314c6f883231bae301c2328e2701361cb46aa80431b2a31ec4db834d187e062405e8c4b18be31cc29c830f047610741788c07181e26ac4d785690c3e15d42c985730ada24ac13f8de50cd6169412b87b10f4210cc2168311006e0a5c20c8a0b02da017437c86af03ee34340e386bb06ae14cc37a8d231a36)))) (q (q (q (ReplayFast.packedGroup 6 0x554162852683bf14ac34241bb8a5606ea0ecc151076d07264008604838f0fa44fa8c07181e1c820dfcc470c42318422341bb800a1a144f941b193e614340a8857702fe039a0cec2f50c49063e1d980bb089200da0b6cdf702cf08d411e41538b120f9a099c9f303b200e427241278136037a08bc1170635044e35c8df081cf099c4f940e5810207ba064c1450aba032206fc4710969035e31581fc818f113c4f740b19832306c4fa81eb03c502660ab8460810b15d404e809880cf1d1424740639402271c3404055876610141e2404993e60a6c024403790f611a4353400586520012018c9f912fa0c92002c5891402001439e8793008a220444185a1006216245008005008a220c44085a10e7a1e4c062858d0e12120c0c2805703e500c62c68510805f16843844011940226cc0ef4005800a015c008802f03621b8c05480c6805f121c06b402990021b62002c9ef006e121c24480b10b1200dc245847b0912121c05f8a0100ce15d4232809b08e21c540b18055006200bc002820713320bbc26c80e70d4100162c48037091611ec2c68c7b18a6280403389c7013611c42da8bf100aa11942448487017e1c5401782110bbe1abc0fb83e9017a313431085390afa0d3461f823b083a0e4c68182f10062058c6b589c1138a15d423f8de50b0a001471380110a5616940c287a1037e018c0ce82850b0e1b2404283230e0a17d46eb89af0bfa10cc6aa8dff005234346948427038e14b44e38d6b0d9214c435d8d771b1a08ac2d287a10aea122c52b824101be37c46f983ed0d4612544b584f3010e0c2410f816d031d037e29f83850676365410584370d1a0c2c04c81b7046a05640938df7010e37a40a985590bde070c68d86e680530e8c00d82ed0d460da41c286f7005102c61c989f8810b11fc6f2848b076621ec44088830c3e10f46ca82c70b420cf40728d551bfe375c0a98385092237c2033c589006e122c23d858d18f60d3461f823b18a6107423f8de50912121c05f8e271402004429583e7040e1d2c3a6846501360e4c23887151a06058c02a80310b6a0bc40aa861f010a08445f887071bfe0c1c2408d6b07d2177c3508dd70ad202f462686210d5e06dc17687130a7207dc09381590d9217f42be8d9502d235540998384806f0044054803713f206c41c94037806e004429581c908cd00de01b8de50b1219842c68c7b069a30fc11d8c53083a02a40028a01002214ac285850d1a062fc41788189017a312c62f8c730a720c3c05880670aea271c55581b108ca026c0e480bf028a058c02a8031005e08442ef86af03ee037c4cc82ef09b2039c1ae40df802206c42c486610152051402a84651ad6389c29585a5030a168c1d182850d92006c17686a306d200a41d983991bfe0c8c6aa84371bae089a033c0b10a06162405485851402004429580670e961d340d884650136072405f814502c60154018802f05de09fc30f87070902044c1ae85690b0e0bb4389816700560564514829701be1b32073c1b705da049c1d08251012a0f940ac843d029e0394073822880cf02c42858d030b1219842c68c7b069a314c61f850d17e2062405e8c4b18be31cc29c830f047610741788a0106de04f401b8de50152001471380110a5616941f381850f421ec4490892d1256301c6eb8dff0362026c0e485a3017e05140b18055006200bc13f861f037e0a1436483d704221c142ef82310ad226ac35785fd0866019c0fb8d551ad634340e386bb1aee36340dd82cd0bde11646ca883f107220f41c281e1060906ee2d186c91ad60d3461f823b18a610742c68c7b0a16340c178850d17e2062405e8c4b18be31cc29c830f085a0c44298822b0a560674232858503760d741868a35046e0f6c043866308a102c62858d030b1219842c68c7b069a314c61f850d17e2062405e8c4b18be31cc29c830f047610741788a0106de04f401b8de5015216140028e27002214ac1038a570b4a06143d087b1180e07d42ba89c7155627042c38d6b036211940e480bf07c2058c02a8031005e018c0ce81bf050a0f5c10886c90482177c11886af03ee02c419185f51bae17f46aa822d0246049411182cd0bde37fc22c8d95107e20e441e838503c2256a111c5890cc2314c01b8de5040e00142c685a50f421ec450081f50aea271c55589c1002206c41f0816300aa072405480bf006200bc2868bf1180e1194108823118f6177c35781f70b0a0d3461f823b083a142c68182f1031202f46258c5f18e614e41878a57030a161c2958063037e0a14364819d048202c46b5836f027a10cc2168d0d038e14b429883231bae17d42fe8d550d7635dc6c6822b1c4e088a0f0c1e11be108b6002858d0b4a061429580110392018c3648d6b069a30fc11d841d18f6142c68182f10a1a2fc40c480bd1896317c6398539061e1624500836f027a10cc2168d0d038e14b429883231bae17d42fe8d550d7635dc6c6822b1c4e08b438382cd02aa37fc22c83651002095c113422d800a16342d281850a5600440e480630bfa355463d834d0b0a30fc2c48e270445089e6ca8384844737fc0dd41538d8a0d9415f815300f102c62c48a01138e35ac555850b1a060dbc71383b310f6220455288830c3e0cbc6ca85a1044635546ff82bf1bae054c1c280b1093e37c20fac0050b1219842c682070b4a301c3d887a1030a) (ReplayFast.packedGroup 6 0x27f20e4c65903910d86232842486bb14340bf846686b727ec4fc83831a32340c1878d271a7a14b46b58d0d1a461bd421143598b122802186c525061904864fe845302410a2e14584d2815f28040578aab0aa1050e4fb807f0cce050a1abc469021d0d4e23480bb022d05b6500887509b503d62ac816c8073046401c80f4869f162c4fb434380ea19ea19ac58d13ed0cbe4fc803f0a2a112418e842e865b06fc29c432b896212e4368432580b20d6c16541e3864a078c08542b791220ada193c427085a0e046934231842208c2192c05708d6042a052c07d014a0ffa191cc0f0df10c6e4908062857727f415d856a862b26d449082b485e705cc16642a7854e1af2174c9fb1a320e0c37f42c787660e742b342b58aea15bc24c429f8bca0bca137ca010e96018a136c25d0569068e4f98151034508d62b485530441084e4fc8453007e0f7a027c1e9009d07de4fe83990b4d071613f82c683370b3c1744199859e1a2a03fc88f112227dc2d0807e805f00bc4fb4113885627e44fa832313de27e414f850b0402080c136819b028a0b4c23889f513ee06644fe800513f634646aa85a90b0a2fc408989f90a160804101826d0336051416984d508e227dc32c89f5033227f400289fb1222081c2d287a10f6221ec10288d711da07144d585af04de260427d81b703e20fba0e2c2070441044e2c38431086e0fbc0db89f70cb221ec48888e51bfe203426a86b71a0a31ec1a68c070396002c1aa8c53083a0bc410385a50f421ec46eb8a57040a088406a8045099e26bc4d585cd07b230fc6f285af0426053c0b485d3189634c462f844b18e60c4429c830f1a4e34f435d85330226025444c841b0166009c2b6831507f5044e6988221135626bc4fb80450b4a1e843d88e2718f607dc19a811309c607120fbc1f706aa314c07686ae83ef07dc6868d230dea357c6bc8d8d045614fc19d820b061608d46fb8de90ab2070c6c48d731ad6074c4e3831a864715e44f7431b8c6a22d218ac62f03a507160e28500833727e4100820313ea066c00780c8861b11fc233419b806a27ba0ccc9f9053e142c100820304da0b7c0cc854713dd06664fc84430402080c136850b0332159416f84710336084c0a78476853f27e410282070342016c4f7416d9bd215040b6428b952213420d0c87b064504e62b98622826b27d40c88051053d021623a89110d4d016e34989fc806327cc27e84ff06de068200fc9ff10ea22041d988830d3a24842c4858d13ee1cf43c985a108f60a2c0a982570a22120c2ba8185003e02742348037010a043c1fd80c700b6056412e824f02c2199c2dc8139026a27bc224803084e3175c0184101940224842c840d58ad215942a989fd10f60882055c101065a09c2013c02701560fc406a430988da184a06ac0d50dc10c1e4fe84450c310c0e13f806284330e7410c42ff9402220400842f9809603e2016c33300590bde28f852914150bce42d8280829b07540a681ac855f27f41cd82d505e60abc1e242f385aa0eda172ca0110f60042113c9f90a2a00fc217410993f611bc17b852e8083221c484880d044e239402080590bd60422020c2e513fe01042c689f685cf0c744ff4041808227e436389f50af227ba172c04113f2089c406810d07ae27fc18e845502c619b44fa812713dd04264fa82b1013a11a421d8108849b1bbc1264137840e04da163c9c704862a5c24742278cba27dc2c689fe808301044fb858d13fd04de2a6848e8083203432e822713fa0e6440688870cba18244f78227026e27f4046804108aa183c04681070202041405d85c70dae27d4158846907c6042a15dc2d501bd04de443880d0fd224244e381070202168409b89f513e627fc0bf85ad058e27bc4fe848b090a0aec24742c78a1a119a15dc2070e7a0aea020c80d0cba016413889f3110e18244f7822713fa1154086804108760dda138c6c70b3d02e64fb8a510171022e138808a8587029405684be8013261c00441c99222072215fc46507d5002648d8008857b06dc3f486b085770a6c2e542b993e605340ea80e6856f185c31381fc832b154c0ca8a0084f709ec14042a988ea0d6416541cb8396306405e818917e62fc45298c1a809f013c4fa428f90ee0a3a064c715019106ee0dd89fe8107020c4fe4085938e021214fc72913e9077e0ef89fe806f0ecc01b42858a4a1a2213ec68513fd09e638489f6805321c40144273868627f2133ca0109322a9c10c4261934e2802032c3ab00c904f64bf813c815312240544259865616d212bc53b13ed094644087068487199450042418b1227fa11fc017002602c200cc01d003202c2075c04101d508f6158801e846f23542de422d8dd60962114c5750ade15420d4c5710ada00f2011c4c7004606a2113c8710db1007e04e801e834306844f9406780ce28020dcc1b91401088e4fd82c3144e0d9a110c705140107662b282d503b107d62c689f683e709740ea817682e305442b2866f0441008e01185e8824327f416f856a81170aa40908006809f0d4c0e7804f02e1020e0458409078d01fe4fb873d068a1a5a037c73d136a1292032c08300fd0186030821f00de01940e8411d823a118c0874069814a1002030c06100d2074202ac87b13fa0b7402a41eb84ba097c13e8387071e05620d2c1a502b107060e0846683c7016428b41e184fe)) (q (ReplayFast.packedGroup 6 0x2ba02fc39d13de27fc03580bb08d210944fe813f073a01ac4f780bb13fe11a421289fd00be04f46eb801f06cd04fe0c78366827b27fc4f7806b013a02ec4fc86d513f611a42c48e27062e045c3518dff0706365468c8b7f072e047c6f28c7b16da067c0c1844b032e04fc5bf839713de027403580bb13fe11a421289fd06e6086c5b68183032e0d746aa86d513f627e41c18d19033e112c188839d0e7a017c3c982510b120fec2d0848308ae389c18b81170d4637fc09e8d95023e379463d8d6b0836098c3d485d71006301c16b824906c6101404b413f98a60ed429c835b064e301a04bc531085205f429c853f07520fc2035c05f013a0ac41ce806b027e0402035c06b13de0e7439e8097015e016a080c73d068a100418a869d02022244447842a827f16244ff40b5873a027415880b50b1227fa05ac73d068a100418a89210202050c0b0824c812f16244ff406b873a1cf403589fd06f602ba035c3371ad627bc36a89fb13f20e0c68c8c7b1a062dfc1cb800b073a02d40cb835d08260bc422589ff00d6355c1888531012e389c02f8dff1bae1cf41a2809d1bca0e6c05d8469062e11141cc8051022e1a8c1d784e9027e27fc4f7809d062e0e6c028839d00d61cf427482af024d04fe1bb8bf10162082437684290a720ea46bb8d8d045614fc0b38df71bd215640e185dd05d234341f582d902ca0aea05acb7f072e2db40c140978b1227fa035c73d0b1202ba02fc05f012e27bc05d89ff08d210944fe809d05620d5c1ce89b513e605fc39e82b5044e0dcc09f821b02ae075407180e1049e01ac0d5409780be27fc1ce873d012e27f42c481a0812f0e7402f89210e7a26d410c831513de27fc4f9817f05721a7a02fc9ff13e614344f7817f0572017c4ff89ef012d017e4fe80b5073600b40d483b103e211c40a3805f08ce06d407341a98562027405d811d06ae27cc0bf82b904361a7c22680e301c206a427240b593de0e7439e80af04520db204bc9f302fe0124054808d03b20dbc1c880b5012d0ebe470807e8753340c4fc89fb1a320e0c32f439d93fe16245004065816e019207acd191a1a348c6aa8d6b061e0e4c18883a90dea005406686c9081a03d2149c7330f4e0a4a0e6c39908d214940af8587013a07342904327864a303c2118249080a0fa2141cd6b05060c9c6bb43959ad614d42988d77066e35541c94327872a0f441ce40f5864e083c18880f4842b02742348214875335ac6bb853502fa355433c89fc86330c641d4420f9a3227ec107842c875300fc28c82d30da10dce1d783b3008908b61f0822c84330ea410c42638f1e1c72096cc6904c6319a066c12d02620dca00ac013002a0332216c63f06d60e4a215c5a10b720584126442793fe149423f831a88471c7c10844018d56100220ec45b0079106e1fd837e84cb099400341d180b205840e8441983f214ac27d44118e7a28021f5cc5307d5101612585f90dd9100616289b50a350fa662d83e887ef1bd41ce43939a1a0e4a1f5c6ed07d50f5e37683f687270e4c1eb43fd9402187c02243fb910601121bfc27f08f50d060608046862f005c00a826901760c5a0c0c9f3028a0604024422786fe0e32012c9ef13f200fc28a8227004a0d021fac37f07cd0fce1a6864c87e335dc324816687d7316c1f4c34d0d2103d66bb85331b1a05f41a380f487cb06444fa43e38916018a1d2c37b04410ade15b802e857327cc28682b8873f0a6c0a8850d02b705fc325406580ca056c0a2437586ea27f206dc50d01b50e461cf868e80e7001412c89f280db01cc03643898a4a1a0a0f5c9ef0b3a07aa1b9c3a50cee27e41b989fa819b03341c48390821327ec194810887bf27e418e821287af18fc1d583d18702348a135c5b103a5094e04a856d04d6094a0f5c09b028903a607481eb13f10f3e2ad856085f3046417c43c58916077a108c2110cfa301c118424192420904500404f809e27d21bac4450ad5065e37c85f9032d0b8e1718374809f1024202804e851b240447488e482f705ec14643bf8aca19ca1dec9fd073217ca1dcc97d0b7d0ede0ff8112839b27d40f481cc84e309c44fc43b586ba1882196c909111222d20cbc1970cfa301c36f423b84760cb21d5cd3f0d750e7669f86dc872b34f436e43278afa0c9a1c9c57d1a510c3e18783268397072c62540bd817a312a1aec0bd1899002e05e800a85f7183417d424b8c1a3122108c21104950c9610883e8832f065c12541c5838a2802181c30314010a3e400828e86370d744ff430d8b1a27da17fc30d13fd0ade32982b685530c6c5004125824a0bfa055c105015506860d08a0080df01bc500428583f20c9209bc48b026d08760fc82a8838f0a144ff4103900223ac081834a833f31ec10883e9017a071c1c9819f0a720e5410e40f1900203c210ecc0713ea2dfc08f821c873711a42a2432d88260cb40cf4397832e0fa21cacc4d189210a21c9c00b189a104a0c1cb7f023e060a1c7c1cb187e002c625841285170a2c4f943878b4209f44f943858ad2154c13042b592420ad21bfc58913fd078e15881e2859b27ec1668a0d130213ea1bec1f906ba27d2164c2d305910dee2c489fe86ef27f4202864286df27cc0ec8049028900c62de803080470da4011431780960c5a1b6c3af0d3d0da605384c086cf162402242ab830a0aac2d24365800a) (ReplayFast.packedGroup 6 0x31e6ff80c6820312ec0804177862204020bac4bb0a6105ce376842881d703ac4f7414382862802018c03113dd042e0ab810a805f20240174049809227da055c31913f1003600680aa823314e411d8118827302ac234809d027105be6b583370b6d059e5008167091d05860ab816082db28044e38921136621d41304167955211f20b2c337077505860a581f28037004c00d859b14921b3a0aec47901bd042e0a881d50215051e126815705c1050e17781d28117075c14a808a825b04b4348408393fa0e642b2808303ee056200acd73002a1b92085c4f70215048e091874705b1050609285c0827b0d340fd41258aea15bc1f3411f8aae0fd2085c25d02ed035e6aa83a880f70b742e14021811a0082032c469022d015e2d784ec80a32dfc08f8064809f051c108402f8cae0f0a00fc02f003e049443880450b1227fa017c125003e00bc4ff8097090a1042017c02f13e6013c4ff817f0a1a14ac233404f824a27f401789f313f601444ff817f0572143400f87e91212013c443873d09d2111423383df0832217403d83bc809f013c500405186422004109404f8b1227fa017c125003e050c39e802f012e27fa017c9ff00a214ac017879302861cf4092811b0cb227f423384210a12169421b8587030a0234027860e80a3007c0a189c7024a00bc44389fd13f611143f480410b12071431a832d073204f2017c143024a007c028802f110e27f439e84e913f20b7c22989ff012e142c18e863b01120f02017c02f0562015c237809d021500be4ff858d024a050c39e8345056227ec400801f121227fc04b8173110e05743f481c5013a088432d89ad032603c42d288e9086210e40f1810b03f2261c1be80590e4e0b341408141103e0a2c34c875b01ae00ba0aec58913fd051e2fc8322819b35cc06686e4828728042c489fe827f0b541e6413d811a102c1804125824a007c50089c702da27f44ff8596824b16244ff41098a86042417e8de4820f3764083411b831a05d412b41199a3227ec225836b061d012e4fc8d0300950456607867c821315642a041078ab237aa080cd770a6903d66bb8d8e8017002c20940c79c4e0cea05ace27061502be1bf8a008157003c10a4097890a0f8a03fc17b13ed019603282fa80df041c092406b8cba02aa032c2110495017e0eb8299054a04a4132405180a227fa02dc0c7089209c2028c01f0b12280439e89b50482099a025cd0d05d2357a024c6590f4e1692017c9fb1212200413d401f803e16344ff401f80960e7402489ff003e27bc02889f908a627fc01782d1013a0ac4025839d009224844da873d0432086c1a2840100ca040200fc9fd003e0d9a028c04900961a741ce8921136a00bc4f789ff016a02ec234842513fa007c1dc8589128201ba025c9f3084e00ba024c9ef0096016c02589fd00921e4c4ff802f073a1cf44f7805104ae05d417f850903990146222839913f211fc2b985250daa0e6c02f82b1013a04242c380bb08d2165410d805909be187408e8521075e20042c2811b080e13a407b81e906a213240b7835f055a08dc277404b809200bc4ff847f0a4a0e744f7804b0a1626dc3c9873d08920c74318853d006e0e92025c04913fe00144fc89ef073a01ac017809d0562057c2b9839b06e611a40258051033a08b202fc3990d3d01264f98427005f00bc024805b13dd0126024839d00be09e436386c513fe16241fe404993de15e4017c0af13fa017c4f789ff005e1964062842508d100be05789fd13de11144ff8399043627fc2c28587015e27f41cc839d0e7a01242d2805f05460aac2c4809713f600244fc8173086201fc488880104420a3414f89ad037a0b3417987df0fca0af4140802f056e07a433481d10abe05743ad875112d21c94273409793fe27bc02f80af13fa025c024839d00be09e439e82ab02ea02bc4ff852b13fa27bc1cc85870b0a013c046860e812f196404b40af809227e402f839d13fe00140354073836a06b2035c9fb04a200bc2c483fa809301ac4ff804913fa0e644f78445043501264ff89ef009227e4035807313f6046407a8dff070631ec6818bf30312002c0d7835d08260bc411383b50a720c3c68c869b0976389c1b98d9513e607746f28d6b180e02bc1f58d0d072a0ba4141834704660b8c0f68d891ae6357c6aa8445043503d62e986c3036101ce4ff89ef065201cc0dd8487024d02be5f98230809301ac4ff89ef009227f41cc84450435025e0628360809327fc4f989ef02fe0ae46eb8c7b1a062fcc0c4800b035e0d7420982f100d636540ee8de5022a04647138dff180e04f407a8c7b1a062fcc0c4800b073a017c0d7835d08260bc44fc80af0706045468c844b027a3554188806b02320fec0248c07125a08bc128866b13fe27cc245837d1bfe389c4f7817f0572375c6ca81dd1bca35ac14985d104621b2433a86ed012d03d61da853901e904f64f989ff015207640f5404998f62fcc0c481af00d6045408c847b076a14e46ff8e2713fe27cc4f7817f0572375c681800b06ba104c1788d9503ba379460380f513fe27cc4f7817f0092076409340f581ea08c41f541198b1227fa08ac9ff13de0ca403981bb090e049a057c9ff13de27ec19480730376121c093406b93fe27bc1ce89f300d605fc15c839f13fa0234183404b813a046402580bb08d20452035c73d0b12))) (q (q (ReplayFast.packedGroup 6 0x27f446f888f1122111404685a1020203ac44788910b4227f43a289c90d5606bc2b282c5050e043402c80608053014c0c2801f004227cc2c2858d0b1202a421c809b0b0e27dc3a282ab0092003405d8469013a07c406f8471071603d401f8029033209a406a814f00e208e41a14029803e014c19a87451392221c4848611032a091c0348909110e272401480f113fa0f2c205805c80d327e409087e9033e18dc1a485e280bb1fa4381819e80a71624500401f803e19642c689f6808f280413f8242803f02e432e801f13ea003409385890002010e1778a00803f025c00f80c50cb208f44fa401f80860e640468445003e01b42e185850b121594029806908ee0f341ea83dd080616342c389f70cb21974172803f00e1010e21b89fd008e15d4470858914022724029807705d6271c11a804300fa196404e89f50562017434f407d93ee0a440964077818a025c32c846900fa27d2034c09b08e2025c32c800d13e9014e2c48a01008e15d44e3867a803f007c03a8077008e15d433d89c706b1007e0478053003e27d2029c437008e026c2ba858d086227dc32c809d00d20e840298145001a27d204bc58d13ed023e470823480fb027423c812680d301f4034406d8cb602e202ac3ad0331014e1008148808f162402388e1091e280432d865d04fd011e2c689f6804300842c689f6808b0a3c0208038807f03fc07e82a6807309440a14021804227d2018c151077d00be0c380c10bd900860108589140100960608046804327bc0c2829b02fe015401c89fd10f6014c2b4808f004200c401c89fd10f6014c2b4808f0d820264018803f13de00e44fe887b00a615a404786c1003610e421b829b0d3e009401f89ef086e00e44fe887b0d821a7c0298569002e0cbc13981c9082a0afc4fd402582b201b400289fb039227e40228449042e0092010c0210142054428680d50d5206c42bb80010156056c0d6874d05de001435a80d301b216844fd802f071501b614d817f0265014e01c89fd00aa10dc029818513de026c21c829b02a214342c480df08e2056c0d0819900d9014e01c89fd030a27bc04d8055053605fc010805302a2143406f8a57043e056c055808702b206c40a6800501a603644fd81c90715023e1038205044101b610380a2807306144f7829b011a05c2018c9ef006227f421b8565030a0a6c4fe808d088a02ec01c83c7050e052c339406b853605fc1e981a4806321ec2c48067091627bc14d817f006219642c68355034627e418d81c90c7100c623489ef017621ec2c4806709161d144e4847d0ad2059c286818502a21304156817f0536192c2e481a900ca05642bb81b1029a01b42ec8005020a24ac04780d913f227ec322811111d62004302809f006220cc0fe806b015d01564f7802c807f27bc02a8201040600fc04b89ef030a05441df89fd00aa08141038029051e1974181409780aa081c04b8201040615740ef89fa807f27e4055803f019102864f78185053600840a8850d01be056c04086b480ab01542c48a01110e02844e38053070a06543a6819e81431fa44f78a010552221c020874b0e9a0bbc106851d0b5101564f789fb04b20ca408b81de80a727bc0c2829b00420544286815b014501164fc803f065e011414d85150b1a05fc0d685770c0e08140898a00804310c40508485140227bc0fa850d02a2122c010826f0e96035402a8593086e0292010c0a1022e27bc2438489017e07d402989fb053612145008163065e007416280210db627d2010c80113de0d2c0818455004102860d389ef065e07d40538a01035203543a5856513fa1434128812905de11a40b181750d6e028405684370d61069e4fd846505da14340a88329034e088c4fa4175859e05d406f89f4835314340a883690b9105d604d89ee822f27bc04d847080a70ca41f2805282030a440d940d793e600f40d440b193f227ec1c18d191a0635ac34d817502020cdc06b40a585860ffc05280a1097d024e228821f0ad2081c23e404d93f211240a28615006a10ba00ccc1b1832079c0268019047e02c4134811708e6024a0d7c9fd0aca0b1c1e3407b80f627f2049c087022e103c0498463016609d450541ab8aea272400d41a9874e039a09ec3d70279019e50089c900cd063631f83ab0702063208cc1bf023106465008745139221ec0b34185803e27ba0bdc2a10522144a096c1ff014504764fe82d506e9036e19882da808f0ccc0c88046804327f40108082802b340c68c8d6b1aaa0ea40bb817d0a7e031c10580b502f61acc1a3812d0029029e35680a701b5007e08e801f13ed060e0bd8185030501160d48045076604744fb836713fd06a64fe8399008904c60b78014808b27fc4fc8131023a27dc2c48a01008a063a00ac0ef1ad60052098c12113f103360668346825323ac443864501e104762c689fe802b0334098801481eb027408e40159ad635544fe85b701ea005437440cd9aaa0e4c0778d5513fa16dc07a80cd06e1008e286815100461722044cdf11be60fb41bc84f3011210240d480b30252282a0d4c089083e04ac059419f808209fa021ca0110f6010a0cec3f901bd065e1a381658d6605ea091c5b702ca10fc091419382ae09b41268207056906361b580ee830b0bf46f285ce8247355c372410594020414091404f864a013c4fa41839bf21c6a0bdcdf70e35) (ReplayFast.packedGroup 6 0x19c062805b001a00ec071838a80b727bc01b89f713fe02dc05080eb046a054c245801f00ce169453680c500b6053c013405b93de27dc4ff80b7014203ac0c28235003e019c02d89ef001e27dc4ff80b7014203ac0c28235003e019c158820314ae09140498469021e057406e83ad0879016e3898026803f27bc0c289f301fa007a01bc58d13fd00966ca800f93fe003c186402193de02ec01b809900fa27e4401805a802f00944f7401393de054414d86a901b6081c2fa400f93ea27bc4ff8079004227cc00789fb000a27f408182d50aca02340098017060d040e4f789fd088a10dc2b5400f93de003c4ff407993de27fc36a800f13f5005e4f789ff0a56061407889f302ae053c3898079040e0f8408d82b10e2d004e4f789ff001e27bc4ff8017002606c44fd800513fa0fe4012c025024d01164f7829703ca04bc06a402b808a00aa068c04501a1014e022805281eb011407a406d808a01b2033c04500cd04060228276806f011401b4097808a025a02ec04500b9028e02280a28073011401c4093808a024a050c04501410056022801481ff01140c98a0081f701140b640af808a02ba037c04500dd0026022800881f301140dc40f3808a098204cc04501310046022801081df01141c6408f808a023a041c045010501f6022807c81d701142b14077808a01da021c045008501c6022807080d3011403440b7808a0b02043c0450449018e022806280c301140304081808a193a03dc045093101ae022847c80b3011402c4033806627ba032cd1913f627e4681838301de01ea023c9f30aee01aa022c58913fd010609d88b4805700ac4fc89ef010209dc4ff848b0912121c238818102c600144fd80970086054a015c9ef010227fc015847113de27fc05b402b93fe27bc2858185010228a411280450082021c10380650086011c00080a901be15a438a87130055021e4f789ff02da021c13b81950a160114224831d07b2020416980b701bd00ae02680eb005501064ff89ef0af200144fd8041015200fa022c9ef0af227fc00289fb008a02a401f40d193f6025c11280ff00da010c135405393de014c05d8277044a0e1424584670ab627fc2c287e901a203ec23a80f30612117c14284c501f103ee13b8225070a122c23380d10ab627fc4f780fb036a27d207dc4670b0a027407d405384ee08941c2848b08ce01742b4809713fe27d4295806d00a6055207fc5c50ca200e207ec08701e1008e6eb81070212060c0114091881e024207ac64f00a503c60a8829b0cde07ba06dc08701b503ae18f8340803f27cc0bf801e81d30e7c4f740a59ad63464107813102ee029203dc3f700f5039662983f281b7097c10f40d584b60a22064cd191a0602c409880a582fa0292063c53f018d029629f80a4818f059401140c387ee06340778d57000a3462052c1970047029401180c6817305ac4f74089811227ba035c06b13e502d62b782b5140100be199802e81670eb406d409f830a27d203dc12302dd01b6036818513e901b64fa89ff0bd6058c48b87e913de089413b806d13de27fc173804102c602a4224803a80db27e42e282cb13e60df42458471070a027c072406780ce041403d806d0cd502b661f813c814b029410540ab980e27d40c2838e814f301c4fa8185187e072a052c023016901160228a008147047c500403980722802050c9c91401027e09b8a008013002450040418082280204cc18f140100de01b8a00812f0944500408f8b722802041c33d140101f630f8a0080f70d545004077860a2802038c9c1140101b64958a0080d3220c50040658e9a2802031c881140101864908a0080bb24b450040598e962802029ca010e9a220c110403f863a112405b803b83e219fa014c58d13fd008e2c489fe803f27bc4f9829b0045003e0148439001e081c00f82b10b46009e006809b08e2016200fc58d13ee014c007874b0e9a15fc013887b069611540e489f90872007c01089f30a1600ec2c689f700a6003c3a5874d0afe009c43d834b08aa07244fc843902c600d419f82ad03c100ee09380010cda0bbc2d08312804f003c1038185013627f422283990aca047406f8713004a020a007c053030a00a42c689f7004227cc00f82ab0b12026c21c807710f6068411085690152003c2c280290b0e1634029848b004e053c2d1825d02ae01a405d8469013a03d4127803f0ada0d4435e84eb098d009e01480a90b0a014c2c689f70b0e026c21c8059039227e41db84490a1603a421b825500ba018c33683ef05a600ec1ec84d50d6e0e8c043809504a6009c03040638a16037c38a81c10b05003e1f3812500c601940e4806913f21c4c0d5850b00da003c012807080ef014c4fe8399030a0234222802113e6007c15585870136161403d860f01aa04742ea8407080607a406f8715004a05641d0814f02ae073c10f829705ed01c6026815880db27e428584490152026c0f8812708e20b22032c00d01760274032814680d327dc0e4811280c30f6c059405d8332013202cc0a9001a01240f88199024d012605d8269071500a6029802113e60164014858b069e1d140244029861a014c02c80291392007c01089f30e8a1e9c0c8804902ce05ec4fe80c311be223c4488445011a168407586ab0dad016602980290b12061419a8745004227cc00f82b101760be44e4819102ce)) (q (ReplayFast.packedGroup 6 0x161c2c289f303620c6c02e80950a3e0f2200ac9ef0006001c02482b1013a03fa009c05f0062000c03085a1002a17144978012802b017c018807f000e000c2e283390771004e49f808e802301fc001806102a5003603f800300c215d40a9800700fe000c02f803100c215d4079820700b20084005c9ef013e27cc35481b0801327bc001800700fe017c093816300161b0400480b4801727bc001807f00be049c0068017015202fc04d8715030215742c680f501de002c02f803100fe027c4f7800302c6081c021801b012e05644fc8713006a0caa005c06f0009002602c807c800b168402f807f000e000c4f78031000a002403080f502c601bc051801104ae055403883b30f221e5c0418695129a24fc4a883b913f211243698417010a015a003c003010201fa001c9f513de01144ff80070026049c001804717e2062405e8c7b0a7208440df40038006379409a4003808e00c44f78037004a001402f807f005627fc0098127001a00ec1c1804518f6014c681800717e2062405e800b05e2112c0018d6b1bae02c434d817d018e0d1c00a800513de00ac4ff8013024e00340b18007003e01140298d6b00ca010404540159aaa0ea405285b7011635fc6c087a7119e0062009c9ff090e001c5f88045005a004c2b280151bca15cc05982f5094e0e22009c047013e27bc1d689ff000e2fc40c480bd0b0e011463d858501da06fc29c8013008e00dc4f7805f0062001401280531a061a6c4ff8487005600ec1c1804518f6001c5f88189017a002c178844b013602a42ae801f0006375c0a780270b8a010404580c3019237942b980b305ea12ac1c44013805e140c0118de5002a111404682d50ce2004c1e6402f808e011463d800717e2062405e80ed037e14e401583ad13fe121c26082d500ea00546f285730cf500b60258c068047121c2928078802b011c01b8005004a017c0188d5500760e0c0228c7b00a6340c0038bf1031202f400582f1089600ac00f80031bae029400a808b00a217140204007813e27bc007809b13fe02a42ae858505360544286817f01d200b403f803100be27bc007855b0ad200ec04d89ff0152025c0bf850d02a20a6c2c38585000e122c2438471017e058c01980f9035a0ecc20e400793de27fc0bf850d02a20a6c18d802f001e27bc4ff85870b0a156c18d851f013602a42ae81c706fa03a402a83ad074200e400389ef012a01742078023079d001e0ac810b02c2129c28381b700ee001c220821a800f27bc018800f053627fc286817f02a206b418d851f0b0e00ec2c280cb0566001c0e880cf01c20874353402d81e2036c01e89ef13fe00b201ec12708e207c402a831b0b9205642bb84f1029a036406980d508b60bda017c127005e00cc039403993de075c2bb803d012a103c011401f93de27fc04d89f302a2143453689f5015205fc0c080e7090e01540ed801f0ab600e2025c047031202f463d8539037e08c408a40458b1a27fa001c9ff1be237cc1f684f309ea000c4fa803993de27cc0a885850b0e06c40bf825f012a017420780d7004704ac01c400393de37c46f984f509ee012c03f805f006200dc012802918f600ac6f88df309ee25d4001803b09ea014c681838313fe16146b58dd70b8a27d460380a70156161c0118df11be613d427b83ed0b0a161c02789ef0b0e0e642b2808d088a1614022801701ee04fa027c159074205a404a808880470bc46aa844b02f2013c0be85390046016c014804080b7022c074815900ba016a025c04913e9008e03f8005004a00dc6aa802b1be237cc27b89750006014c6818d6b009635cc14e80cd0045013e023804f037d014e00789ef13fe27d4054803e8083017c03f806700d202ba01dc9ef001e27fc4fc89f5015200fa015c9ff005627d201cc18b13dd00ae03f802b0202021c029803b000a017c018807f012e01b4021891702021fa404380d1007201ac44c80408077003c4f7809f0152026c2ae8027001a02ec12e814f00760e2c07180dd0125014e4f7800f13f202a401f402b8062027c4f7807f00be27cc2bc81510a1a05fc4fc80e700a6007c01580f08117011c63d80e517e203b2028c9ef008e2db4028407f801e27bc03f89fd13fe1c0203fc9ef0175018e00789ef13ea02a401f405f93ee16344ff4047987e027a01bc0051a3100c64fd800593ea27fc4f7809b000a27cc2c6803106ca27da018c9ef001e0674060836080270a5c07b400593fe27bc0c2803113fa0ca412c83c5002627bc194807f006227f4002850d0152096402f80468027004c3548087012a00da02fc12703e2121c0cd4031830a00c202ec05f13dd016e4f783ed01221a8a01bc20702820f82018c03113dd006600789ef004a00dc4fb89ff016e31ec0508185187e016c1d9808700d2018c04d858502a629b407780af091601746eb8163037602a406f81990032003c4f7803713ee27fc53680a1016e054c245805b010e0ecc077809b00d202bc0b180df033206ec4fd805d0b0a161c0fc851f01760ac4234809d0132116c4fc822f0116171435e856d0171022e4f789f3003e06c404583ce803309f41c38bf10dfa182c1a981890422082409c801906f202f40b980ad07ae1c0404c8de50232005203cc15f0ae60bd405984a109ad016e00789ef006e27dc4ff80b7014203ac054815314da08d4245801f0b4a) (ReplayFast.packedGroup 3 0x13fe00c44f7800300fe017c04d8001003a00240038a75090e1224238804d017e15740b1802913ea025c0138715008603d4002400793de000c018807f00be001c0048001003a026c4fa80a90aba018402a8027024e058c07a800b012e010c009807a801727bc000809b13ea02a42ae805513f2142c0264009801202a44fa400993de000404d855d0302121c02a400193ea017c01880090002003410380b70086002c00a85c513f2018a006c00313de003c02f807f001200040548011014211a407a8015001a004c4fc803e801b01fc00189ef0012003407d83ad090e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000000000000400010000000080000200880000000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000000000000400010000000080000200880000000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000000000000400010000000080000200880000000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 87, 91, 101, 123, 156, 174, 231, 234, 250] 0x4000480000000000000400010000000080000200880000000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
