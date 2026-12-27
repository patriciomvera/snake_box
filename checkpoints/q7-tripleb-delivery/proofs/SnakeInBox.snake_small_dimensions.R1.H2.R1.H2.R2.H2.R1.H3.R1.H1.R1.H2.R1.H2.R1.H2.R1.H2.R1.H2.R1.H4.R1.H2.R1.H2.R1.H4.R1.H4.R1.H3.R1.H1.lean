import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee19c2b847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10a60d264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12363f272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122894)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758e3)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1348b8)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc157b2f4)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x13c848)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea19422825) (leaf 0x101dfc260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5388)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdbdb024a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xbd5732e4)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x126e46274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2344580d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xed5d3254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfbdf03de)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xca58d240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128820)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13683c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xba56d236)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfadee25c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe7dc8250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10de14426)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7)) (.fork (leaf 0x17e27c4d897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x128e4a276)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12163b272)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2b45282d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x113e2026a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x104a07) (leaf 0x130e5a27a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea19431825) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6d05a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12e82c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11e88c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10d613424)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13b8c6)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee5d5254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb5563234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x139842)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1358ba)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfcdf225c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11f88e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x12fe5827a)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x130830)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12589a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10c611266)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2844f897) (leaf 0x149862))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3de0258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x125e44274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x610a212422843084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc3d802fe)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcf597242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x129822)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5602c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc05792f0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x129e4c276)) (leaf 0x1ee39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11b806)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11462126a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219431845) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc037e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10a60d418)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf15db256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13a844)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd0d9a244)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a22c448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11e80c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13b846)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10760740c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xeddd4254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x11f80e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10114b) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1005f93f0)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1338b6)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125643484)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b4558a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xced96242)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c5786f)) (.fork (leaf 0x16224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x12964b276)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6d66234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x113e2043e)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x13165b27a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb9d6c236)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x124e42274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c651278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac678cb)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10de14266)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5d64234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1398c2)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x15a2944682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11361f26a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf23e2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc658523e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x102a03) (leaf 0x13065927a)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1308b0)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdb5af24a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbcd722e2)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126645274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xecdd2254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5282d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2402803004003004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfbdf025c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13d84a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x122814)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x134838)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf05d9256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x114621440)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac3e785149e971d1c3a58ea29e9309341258ea09e8f238c3b28e890ed13d1611f823b1d413d0e114822b1d493d066c28d949deb3bd45e04f3f9dea2efa79ecef517793cee77a8bba9e733bd45dc4ed79dae2b5279bced715a53cd676b8ad09e673b5c5674f319dae2b3276aced5158d3cbe76a8ac49e5b3b545614f2b9daa2b02794ced5157d3b1e7638aa89e4f3b1c5534f259d8e2a92791cec715453c867638aa09e3f3b9c54c4f1d9da6292278dced3148d3c667698a449e2f3b4c5214f159dbe289a76cced9142d3c4e76c8a149db73b6c5044ecf9db6281a70fc9f91c3e3b3c4f54f119c3e279a787c8d900b53c3646a804a9e17236401d4f09858e2392783c89d09021842782c8e911663c0e35487e09e03091c7504eff8a4a16b277ec5b30a36161a77dc4fd09fe23d277cc67711bd3bde5e986ab17a93bd65da8eaf176d3bce555851d15593bc631a86370c7218ec7538eef8e7e1d0c47a4eed8216237a775c7d10fa63a8a710c8470fd53b2e50f848314413b1624a805911c13b1e54e8ead153d3b5655d8abd1da33b44298853311c202b44744ed191be02a405588e10a6a23a2766caab124a2ab2764cad715b2033406c88dd0aa6237a76bcac91d6a2b2a772ca8b1512247c5304ee9810229d2773cee7150a29d476e8ee71dc23b4c5428ee91472292452c8ee71da63b7c5428ee9150e29b45378a6114aa291c7728a369dbb246c5264ee994ea28bc4888a309dcf3b9c7748ed314963b8451e8edd145a3b6450e8ed71d923b347688ed51d8e3b146c98d9113593b1676289ba9d8f3b1c4e44ed59daa274a768ced113c13b3676689f09d933b245004ed79dae283a774ced31dc23b7c76c8edb14ba297c5268a49147228ec5188a29142e28247748ecf1d9627a44f589e513b238844eb4ee993f2135c4fa4ee79da63b8476f8a7114e629847718a59149228ec772ca27143e24345104ee394c2245c5264e1f9c3e275475489d69c3f3b2c4ec4ed3947e3acc5204ee19dbe3b745154edf9dbe3b847698ecf1d9627ec4fe89f513d227ac4f289d91c3e275a770cedb14153b7e76c8a189dbb3b7476d8ed714193b7676c8a1a9db7280c7588a049db328447558a129daf3b2476989fe9d933b3476489ee9d9b3b4476689de9da33b5476889d09dab3b5476b8d911b1e26aa76bcec513713b5676389c69da73b2476789ec9d933b3476489dc9d9b3b4476689ce9da33b447698d8f1b1a26a2769cec5136d3b4676389c49d9f3b2476589da9d933b3476489cc9d9b3b347678d8d1b16269a767cec513693b3676389c29d973b244e58ecb1d9a36246c389a29d9b3b144d84ecb9d8e26fa764cec91d96362c6c489a49d973b144d94ec993823b1e46c89bc9d8b23544d74ec38012256c0054ec1801225640054ebf8012255c0054ebd801225540054ebb8012253c0054eb9801224ec0054eb7800a24140034eb5800a240c0034eb3800a24040034eb1800a23fc0034eaf800223f40014ead800223ec0014eab800223e40014ea9800223dc0014ea791b6235c4784ea591b223544774ea391ae236c4764ea191aa23644754e9f9186002a74ec86500153a6e431800a9d3321840054e9790be002a74ac85d00153a4e3e1800a9d231afc0034e8f8d7a001a746c6bb000d3a2e35c80069d131adc0034e878d6a001a742c6b3000d3a0e35880069d031abc0034e7f8d5a001a73ec68b000539ee34480029cf31a1c0014e778d0a000a73ac683000539ce34080029ce315240034e6f8a8e001a736c545000d39ae2a180069cd315040034e678a7e001a732c53d000d398e29d80069cc314e40034e5f8a6e001a72ec5130005396e28880029cb3143c0014e578a1a000a72ac4a5000d394e25180069ca312840034e4f893e001a726c49d000d392e24d80069c9312640034e47892e001a722c46d0005390e23580029c8311a40014e3f88ce000a71ec463000d38ee23080069c73117c0034e3788ba001a71ac45b000d38ce22c80069c63115c0034e2f88aa001a716c453000d38ae21380029c5310940014e278846000a712c4210005388e20f80029c4310740014e1f8836000a70ec0070832001270dc007082e001270cc007082a001270bc0070826001270ac00708220012709c007081e0012708c003081a0002707c00308160002706c00308120002705c003080e0002704c003080a0002703c00308060002702c3ff0011380e1fd80089c030f6c0044dff87b200226fec39f001137ee16f80089bf307a40024df783ce00126fac1e5000937ce0f180049be306cc0004def836200026f6c1af000137ae0d680009bd306ac0004de7835200026f2c1a50011378e0d180089bc302e40024ddf816e00126eec0b50009376e05980049bb302c40024dd7815e00126eac08d0001374e04580009ba302240004dcf810e00026e6c0850001372e04180009b9301ac0024dc780d200126e2c0670009370e03280049b83018c0024dbf80c200126dec05f000936ee02480009b73011c0004db7808a00126dac043000936ce02080049b6300fc0024daf804a00026d6c023000136ae0028021000d36a6002801f000d369e002801d000d3696002801b000d368e0028019000d36860028017000d367e00080150005367600080130005366e000801100053666000800f0005365e000800d0005) (ReplayFast.packedGroup 6 0x296c5368ee915013c6e78d8a551e3e3b945344f1d9e3e3b9478e8a6d15063b9c54d4ecd9d922b8a86dcaf715ea436c5728ecd15cd436e7938ab51e5e3cdc76dcec915c13c9e7938edb1db22a0c86d8f1d14dd3b6e54b8ed914fa29d454a8a8b12422a2276cd0db14d629a477190dd9e32294286dcf191e36295a78ccf1921b6437476c8edb21b2387a86ececb1449436e8628a34a1b327cc22889f4a1af2e9c75c8ba8a1ab2f8475b8be2a1a72fbc3648bf0a1a332c43e08cb2a19f34ac41d8d2c9f8b3f144734f159aea3b046bb50cd9afa3b0c6bf4f1d9e36296c78e90c51dc228e278dcf1b219a3b2c78a50cda18a28da77bcbd51dee23a40f08bd2a197057c47050c9813e046408950c791be047401a8f62a18b28bc7628a30a1872a24545850b0a0a3a9a860cc1f186630d46128c271832250c60850bf887e235401650bd9d4e42ee7598ea4a17307540fe81b4a16f14942d550b58d2a1c1a859c6390c6e3d5a855ceaf03e642aa858c73511e942be389871d088a428c753872d11e9428e39590a2a15b21044198828a15706f40da50a99056265c41250a78ff61faa852cd090696342a851c7311d4d4286471847f0f4a422a84fc4ab085a10a284ec74f08ee11ba84dc4cd0985426625484ab1d45425e7b58ea2a12b11f4755874f090a3f4a849c89d0c1142467418e7f2115423e7318e5f0c11399e71e8ea71cce39b4304508d91be16a48428e3d1d4d422e471908713321daa844d0830c823e52843c76311c5421646f904d1cc216a2841c6450c923d5a840c231045e3a9283fc8df0cee14a4826507d80a23a9283dcb5f0c9a2d8283ccc7718f240343d188e2a0ef22244cc88909e03090c780507582ca2382839c825130220b2838c8b30f8e22226f9c2831be60a22837c1df066541b62c188dca0d7237c72f8e670b4d41a62748e4920cf13d47534f09858a3c242625065814a057a831c6cf0da23a8a830c8e706de0bb4189505f91ce0b9c18a905d868a0d1c752505b86020bfc750505986d20dc44794e4989d2392427250578eca238a82ac3b705d60eb2829cf4f050a41463cf87a51d4d413e04a8f8ca09b169446f504b91ce0d1c04a8316a09323a40e98345208f0cf44948336a08b2d7c0b78b60a087174c2e788f4a08317442eb88f4a07f3764752503d91d22384810852f116a3d643f0503b9ab60f5c6ae4fc59aa635547e2889f11c540e63cb87931d4d3ec63398fb0a06f249c0884fb3908e3eca81ac7ef0fea23d2819c7cb0f923a8a818cf570e0140be5898b28a05b13dc27c8ff2a057133c26d84c4a053121c316501b91d214b480d502792ca13ba812c48111c5408e3b688e29cf71aa442a8f889ceb39d473d86fea043238433b848d0be63eba808c6a720213ede7ac8fb69f5322a47d4501f9ca6394425e501d91be3e744948f62a03723a445a8f5920331f944c787e89fb33f6446e501791c223747da8fd90c5d405629587e0a0131cec80450138996135c263501191d222cc7ac87e4a01f34fc75e8d40a01b31dc14c8c78a017342468587fb0ffa3a9a804c4f90f89401e29284f709f23f7a802cea70d2a1db2801c551105140066248c5e9fff154442886c51f953ff665f8ebb19813fde6af8ff69ff718c44704f878e021c847cc8f869cef23a43528e771fe13fe67e88fb51fe13ec633084ad119a15647d8865a9f7f3efc6b44ff79f7e359a7e7cfcf11c53fd62a5852b1ee53fce45688a511e93fc63f388e89fd33fa42754fef9d163a3c37e4fed91ba16442cc85829fd739fc74086fc9fd3258c2764fe391c205247f14fe7838e239a7f2c8e90f8e22d429387e09fc718dc3184fe1919622b433a88d29fbf23a47ed87e10fee22b447a4fdd91ba160c73385809fa33f4446e4fdb91d21f8c4cf87e69fb339b4734857e9f6b3ed446e4fd78f82113c7d54faf9f5e23827eac3b911e53f4e254846e9fa339bc735857e9f9f09a449e826a9f9b16d42d64fcb905226844134fc98b6a16e447a4fc79a120d246854fc59aa60ef46aa4fc38dfe264c37e4fc18f2a23d27dfcd631d7e35927dec52f0fc13eee33b8fae9f731d4c7754fb78fc23a143f44fb59cbe39842bf4fb390721b147d24fb18bee17d47514faf916a14bc3134f9f8ea63e7a7d6c8c911a53eae272897109cd3ea645888f49f4f17cc2f88ea29f4b233c3e3882c9f4723a43e38f049f4315444174f9f8ea23a8a7cec11511bd3e6e4708631131218a27ccce531cd23a9a7cbc5a512f6169a7cac7230e4a23d27c9c4bf12e212f27c8c6ab11d13e3e46e858112f615fa7c6c317127a0c627c5cb5f02d22d827c4c71513261c4a7c3c8dd0afe1c047368f569ea33d444714f858672250419d4f839072154442886c5104d3e0646e86610ab23dfe46e843b107216027bec1f103d63a827bdc8e706260c6c6ee83451d493de646f80a707123bb27bbc389071616927bac8e1116e189a7b9cead0bd2146428a4f71814e0cca7b7c5e9113a222a7b6c52d1d453dae46f852b0b493da675685190aaa14527b3cead027a0524470852d0a293d7e7af867e9ecb0a5c1498ea49ec7043c46f4f618e461c94303860f1136226447a8f5f8c823d7631f8f569eb71c5c4c7871a9eb31f343e78ea29eaf1c9c3908ea69eab0b941d64f4f8f0e3d3a7a9c24f04a23a827a8cf470ed23d3e3c58ea69e9b)) (q (ReplayFast.packedGroup 6 0x348478851eb9a3e3c428f4cce121a3479c6684ecf995e3b3a789ccad1e253ff66558ffd21a232e27fecffd198d479e8f291e7194a434465a51e79ffa330a8f2cc8f23c731ec8f0cc6523bf31448eecc3f23b730a4880cc131def434c5ff4f2397a23c8a795cbcf1e553cb65e68f2ca1ab2f2479a50d39e72434c86a8bc71dee2f5a86ad0d517c9434e8698bf29deb2e5c77a4f3f972a3cfa79ecb931e79435e5c78f3a9e73476479c90d7171a44045ce50d7a1ae2eaa8eccb7723af2d8c8eacb4d23a72cdc8e8cb2721632c44790cafd1e533b245744f31951e4312764d0cf1d923cc47948aaf151a3c82764cec915b5433e53b8f15949e298a78bc9e51e2d43364f18f169e833d048668f151af543368668d829e833d048678f151af1433e8668d80a01f403c69e90cf1a65403e8078d46a1b3436469d90cf1a6143668078d449e233c4469c90cf1a5d3c468078d429d9f3b3c8688cbc9d9f3ff46654f139e26434465d4f139ffa3322765cecb21a232da765cffd19893c8e7918ecb1dee2f7a765d0d517d93c8e8698bfa9e573cac7918ef717b93c8e86a8bea9e57434c5fc4f2d9e5a3cac77b8bda9e5743545f44f2da1a62fda79acf351e5a3bdc5ec4f2da1aa2f9a79ad0d317e93bd677a8f3522022e9279ad0d717653cfe79f8f3522022e8a79ad0d717613cf679e8f3522022e8279ad0d7175d3cee79d8f3522022e7a79ad0d717593cce7998f351e4a2acc7964f339d922b7a862d0c51e663cac7918ab0a18b3b2456e4f179e2e43147658f131d9e3c4486c50af8c6a18e431d8637215e1a7c75384450e2e428c8584f879ca63e1a7afcf571d4e1c1473f8718a13f387c8318ea30896427a75cceb91ebd473e75680d30142023a87dcc7718f241e487d50a791d21a7c85351cd9d5611cc23750b791be16cc85b4ec19d82231c46850f391d20f2487950b99d5e42e28e5cead05d2024c047509d9d5642728e4ceab095242728e3cea9213d413e4738347209d3eb675680d10146023a761cec31f5947167558fd2a38722cc47488b711723dc44704fe19d863f827f1c13d1fc54706419883f105138860ed88e903ba388277ecefd11b93d367568f4ca37f2a2c27d8a88a37b0a244a0828aa3770a344878286a37313044b484c6a36f183c4b5860ca36b3ad41a3809f0232025405d51b38cfa3b0c42c87bf11a53e367c688e69feb1f3c7fa51b18b52237a8d7c5af11bd46b619988e8a35718bc47051a98c5623828d3c62d11c1469631488e0a3473ae433f51a18b56237a8cfc5ad11bd46762c488dca337099447151999d5e1a3275ecebd10cd465e3f188e8a32b1fac47451938fca23a275fcebf1189464675b86c0a31f1f84474518d8fd223a28c5cec107f9462615b88e4a30f3acc25351858ed6238a8c1c76711c53c3e7628f0ea3033abc0da517f8ed2238a8beceb108c945ee18988e6a2f33ab4047517784c6238a8bac26711c545ce13688e2a2e33aec170516f84d6238a8b6c11111bd45ae18d88e6a2d30c5c4735167862a239a8b2c33511d1458e19e88e8a2c30cec474515f867223a28aec10d11bd456e07c88dca2b303cc46e515781de23728aac0f511b9454e07b88dca2a33ab428a514f82c223828a6ceb9034d452e0b188e0a293161446e51478afe23728a2c58711b9450e2c088dca1bb3b0446851419d86234a76eceab08dd3b6676184009b5b36b46d890bea247238431b8f9a9e4b3c948918a93151213ec5455123a2463b6453a8edd1db229d4891914121ba299c5278f17218a3b2c7898ecf21b23c444f1890713c93b765308a651dba43728a0c071149944fe63b903918f144f6240889d0a3a181a89dc0f111b944e60fe82031d4144de45a85ef20ed44d647483d311d2029c83751338cbe12042615131961a16ec587512f85de3a82896cec307ca100277fc8df0b663bfa895c79b0f4223d2894c849224f20ac4ca8822a1b343644fb4ed99db229f27e2cfc51ab144967e28d56a2473b6453f4ecb9d96288a862d0c51465448609085c911bd447e41f882aa23b238402b819f2195446e23f9116a233169c46f51178c72182a74bc841105a3a5c38c51159a6a212c69b5113984a08b461351119d6611fc3d284a6a21f2d7c31e8b60a21b18dc28d860ea217238431b860f1cbe18ba884c8f521d618ec305510798ee1e3463c51058b8e04dc75391039d6e3a92880cb9b1e3e2e6287fcb6d16de2d7c5b08b5312722d2a87ecc250e52309a87dc79d11e943e631388e0a1ef239448a82b6a1eb215c1c588e8a1e7077c19e4dcd9b9a372c77650f191c63d94877c8e304660af413650b59eae42d475350ed8226237a875c89b113223d2874c85120c6208a873c7890f0a23d2872c8e7038a0edc18950e387a6432a870c8e505720b3415b4f7591c2124c7ba50df872203041b14e1f8aaa156c7514f1f833219ec4704ee9828e05147504ee385b20b6c24984e49da7237c297904c9dc338cc71d86fc9dbf0ab43c688e29dcf159c2b48ea29e37239c175836d06253c7619b88e8a0df0e5c8374ec79d5210a276ac5630aba3a8a76bc8e10a4e18dc3154fbb9f762382766c295052223ca86dd0db1d9a3b5c76a8f2715723b1c78e8f1b1dce3b7c7708ed315322a2454d8ee31dd2293454584bb14413ba65138a3b1dd2293454584c914613ba65248a37148e) (q (ReplayFast.packedGroup 6 0x4cfe355828ca5bb1c9c96e533d8fa24cd2828cc7720a231e2723ce4d1c8e45fa728ce551ca245fa99dc84d1d854ce641c8824a66f148c89153358d264662999c39911bd4cc610081fb1d414cbe09c813b1d414cb638b898d0e314cae2228716a65314647514fff90723ffa993cc6b189e315a992cb0d0b822c3a991c8e919ea3f1c9108d011a2a4baa990cbc31fce2f1298fcbc30d2e2f12974c34325d14c7645b84931eea398c8d3531b911e268444653198a5e212476993179c5e467a98ac7c1088a3d6a979d2192486486c64c921d1e264bca989cec505054c0e31a9302a61b4c34474531192c21c12987c7c1089e1c5a94ec8e10c6e4a72986c1db208d4c2e0ce83951db14c26751851722a14c1e7538f4f260b1a743c153038c7623d2980cc6f190946be71e8e31235d4bfe0ec91809bfb37f447952fd9eae3a9c34e871ca5f7450c71a9144a5f320cc41b88f4a5ef387c41252f592e641b2979d22119b24bac978cceb1a023452977c6a9108e1c7276fcedf1d494bb669a83991a6d4bae91491ed1f7e47c479b8ff71e494ba61a088f2a5cf18e475352e58c72461a965d2cb11d14b8e0ce88f2a5c308040fd8ee8a5bf2cf45a952d3a5a6263496c52dd88724b5a96dc8390e014b6622388510e314b5e41c92d58e02262c38152d3888e214438b52d188f23b7273dc44f1cf54b3e31c91a6a59b146c30352cb86820e0c8b052c98c72122c8d352c58f764b12963ceaf1d454b16249844f09c94a9621b8701254a38ec4b384c4a58711d476e52c188721c0471e906ca57f238429192bd8c6e46aa95dce711cca46aa95cc4ef12de13a2802c8e31ea23d3c23f9004a56f10dc27a84c4a30b3d3c753869523093f8e09e8fe311c14ad61b790dea567123c76e52b186fa0d8a957c7ab08764aa2956c60b0c0e4aae27a8f98a553120433384be9fc7148c7f152978cc24a5a953ced1231d447647083d3014e4472925c8a32496238a952ce3b1c6e1302951c7370e6623d2950c4f308f6130a939d27311c143d687a83910e254a7e47088b524e642cc7ab929d8a4e46aa7cdd1ad05063b447628f9aa537210494cc83110594a5e2a6865aa4cb0edc932515b91ba4564491915aa52b238c0e1829322e54a4e06e80df1e01426e23b909b23894a4624384f309e14a3e2178ec6a51b031c7505019a03223a2945c7130e2e3a048465289a30242e40ee8712a50f10cc763528585d20b9c7505283814645e2940c56110a2208a93fce4b1ca613aa93ec47d09e6130a93dcea71eae1a7c38e4ffb91c2237c75984870c7249cc7fd88e91da20e241e4916d235a074c92852798cba49de2ac865aa4eb238c23f860b1caa45fa939c4870c7249c67fd8979234d49be1e683d7111149b609181291ec949ae09c91cea4d3238c47381c522f645ac6ee90f0a4cf23848a5891320e940de46f90371ec54996925888aa25f0bb4897526391d222d447052618376460292fc1db2301497604a9152a4b7050c0a08ea0a4b306fc8c05257823204747b25255814245e2929c2fd05f63a828abd157125a44ea928c119023a3a92927c2f3249b0edc1d65047a08e23a2925c3bd11cd492646e8027023a4552923c4b51db9491610282071d4139f673e8e79231d490e6428c87201a31ac920cc4d18ad48fe47483d3014a46b291ecd0d1e2148ee6718cfea473338c67c4ecb99a6329c765523798fa324291ad1db18d948ce6298c6ca463314c633522f98563102916d0d3182948ae6008c14a1ab300460d50d7a1ae4352804cb6516f147465b28b7ea3b342c45a74f3996722d3a79acb3916a93c867908b289d933b245824f3b95d62c128eecec915fd479e5758afea3d3479468791e919ed479686891e919f5434686891e523ce3352868d0d119c947968f18ecb23ca32a28f1d1e123c6324a8f0d1df23c231fa8efd1db23be31a28edd1db23ba31528edd10123b6310a880cef7220230b277bd0d31dee305a869d0d31e763cd479c8bcaa1a7434c6014f3ba3ae3cec8ec8b90a3af47548eb8b7aa3ab474c8ea8b66a3a742c48e98b50a16342c48e88b3aa1633c848588b2a9e433ca47908b149e533b247948b009d933cc47648aec9d771ea475d9008a17b08c43978739045e42f2882c5c1026644127e9c75308ea3aac2f5848f1fa5406e7068e0920353f161ce81ca9e2b0e7401950cf87f200f278cc3f7005d3c9e7938f18a18b3c9c53c90c5219e2a42798cf271e623c5453d500fa01e3f128f7d1ef1f8947ce80791f2a45347bc8f952279a0e346a912cd051a35488e6838d18a443341468c521f99b633c290eccdb19dd486e64e8ecea43331d4645521798e6322a90acc751911484e6398c88a4233124630520f9896317a906cc21186d482e6118c36a413308c61c52079e46303277acb851de948165c38ef4a4072d745b8520196b62dc28ffcb5d16e547f65988b44a3f72ccc5a350dba1b62c828fcd0db163d3c6653c8f309e4f3c9c78c8a529e4f293c5334f419ada3d02792cd6b1e813cbe6b68d709e6f35ac6b851f7a3ee2c2276dd1f7160d436e8fb90db16153cce7998aeea3ef47dc76d8f371e5e3c947938ab6a3ef3ccc57951f59e662bc27a0cd6f1e813efe6b08fbe9f8b35447e251f39a9e3f12892cd4d224947c66a59124a01f34a480751ef9a4e403a86ccd2521b147b669190d89e23) (ReplayFast.packedGroup 6 0x44548f751e5a8124bb478b931f1de6479290dd40924353b2e97694091d9548f688a923ca3d744548f550d19de64bb4a048f17263e434467f4ffda8123ff28facef323e9435e98f90d6a1a73bcc98f8f1721a6306a796d31f1e5947567798f1723aa2dfa795d31f1e55481e98f92069db73bcc76d54799de63cca764cf171de63b228fbcef323ed476e78b931f1de6476c6334ef79de64c7c78b8ef6a45b3c5c779931f245947667798f1723b1474e7798f1723a5477e78b931f1de6477a880cf171de64c7c8808c40a3bb3c5c77991dca3af3bcc78b91d6a8ef3c5c77991d516f13c867798f171e413ca67798f171e513cc67798f171e613c9e7798f171e4d42c67798f1721622d528fed1f923f947ee8fc91faa46b3bcc98f8f17246948a688a9228a01f445480751f3a22a47ca86cd11521b147b688a91eca43f4bb490f521da5da4872789d4091e253b3ea048c9f1d9d51d69768cd6a8e74bb466c50dd8f6243727f3c6971fce238aa38c4b109663baaa37c0a522f151b61ab883b1f9551ae7508f0103b60a0aa34c65f288936d689d8db522a5519e06880d51d41519647181c5057a08cc8cd546386ae20ec7e5546180f601f4897545f923a0622a2ec4ab0ac63b1aa2dc8e31d4650fc3499056a8b312ac2b1928ea8af037406f8ea0a8ab159487454538bce177c4708195123a0622a28c8dd06f244ec014802b1f25511e216843111ba0dbca23544fa1fe513659a8b3ca897385c2219068a893192c3238ea6a88f032c89d54458ce6158432d4f9183c23e42a21c6a5266951068c1898b22fd50fe3a6874f1d4550f61c480a31dd950ee8ae892f1f3950e647182331eca3f3a85ecc25217a309aa1bc44f10aa1c4aa1ac29d054a23caa19c1f303f23a82a18c5ef11c150be47088b50a5e46aa940c8cd250150b654584fb151150ae2578a4ca853238c627900d26c1509e06b9425832a0622a11c8dd085a50863339142a83f3c5c7798f29205e3c848988afaa83b237c0ca941b814e43b2a0cc02906f203eaa0bd113183250565fe8c04a82744546819377244e47cc8f694119f7e47c47fb9406a34b46944c290f8a81f23a4423918f0d4a503a772c6710bda3b92a07d40b281b3b9c411540b8d861b1c75152f790724bda990c639090e46a286dc3f507da41daa02c6c5105143361688233050547e677991f9219a2be49d9940521b5433676d90daa7674d4c57252ed999a1f546674ef391ce2aac5568ef3012e237288ad11511d234dc97693b29e2f3c5c21f90cca63f4c7c99088e2a813328c3d98ca0a80f35cc7a054059e6647da8c2d18511c5500e0659401870e0d8a9ffd13115cd4ff647481df070e46b29fdc88510f2463a9fcc07311c94fde471847f0f4a421a721ce431c821392837d06f11d14fd61cc8389104d4fce06b80d91049497608c925ca7e31c9c96c53ef90021ffc8ca53ed9d8a124c14353eb916a1f1c44a53e987320e2441653e783a60a4c8dd53e58d1e4f8e34d9198a7234e448c653e183be0b441464e399d4640cc2968f68a5934b2447052fb91ba3a8c70f851925f538be7178e3909cd38b62758e2d09c94f7e45b931aa7bb120c240916ea7b713d471b84c4a7b322dc1ea828ca7af13d421b92b727ab259c26052cf91c2121c96753d3891a4b0a9e8c4f709f223d29e7c73d10621c1a9e6c4f3090e13ba9e5c8e30d2e120482b502392d2408a9e4c48309023f3a9e3ce8d1d0e460a9e2cea7088a41a29e1c8df10a2113c76a928aa78313cc24384eaa77f0b443e08f57262a49ea9dec38906c54e0647088e90f8e22d44238527270246329ddc7050e0e10fc41d913aa77312348e253b78cce10ec7c953b585a2214498753b390a2237a9d8c8391f414ebe40f881911114eb635487eca75720ec38053a989ee198c26353a78cc619a47ca53a591ba10ec41c8e1f1fb93b0641a8ec0a61323a43e38ea30a42463c4079308a74706fc9cc53a190a2113c389539f8e023a1c37f539d91be00e446f8397014e0354776538391ba15449c1539b9d463b5428f93089cd3181c734860aa59b199c966539983ae46029cbc44527294af6470908f25794e562498faa9f2f3e5c46f50439cc6446277dc7bf1df61edc821917ca72741747c253919d0a463a9c7c3bf075e0eb29c6c2d121ed4e2e8d6916103a637847525389988a4bce62e8c6f25e54e1e47088b525394c469888706a70b0f2c1d6538391ba16cc28d8efd12c246729c0ce7123554dfe03988e4a67722bc99d537d8b663a9a9bdc5b523614de6681922725d64dde68a8d171f8e4dd66798cfca6e707e40f9932ea6e31a448cc536f891a3b529b6ccfd1a214dae586812f161d4da6474809f068e3e129b3d13115f6479a9b2c3bb23154d8e9749046a6c3315c9afcc6b1901431630489730c1540a64708f57216640a2772c48d21f13c9e7938ee521894d766028c18a6b72c342e68b0ea6b3123475153578a363c1e3338f06a247423c8915355903e20644455353961a0484587535198ee0a9c63c534fa5d245aa969c72725a54d361e981df0506253414753099dd64c229a5c8df0a4a4634737919ea69339b48a2534791ba146c2e69144a293339c67e4e5191c6394423f9092a6334c6446f52f5a5ea45229a2cf371e494c5e46f8ed30a5e4c5a9a1cb0d0b8e2c3a9a0c3d507924c6a99bd33711c1)))) (q (q (ReplayFast.packedGroup 6 0x2c3c57d893315f156b661e956d187556ae68494a71a1556a68b591671246526c46e86670c0d569e999884711d15696259928eab47179c44e84812936197c30355a18d46112c751559f896a12dc751559d823e046c479559b88ee3b72accc8f50c7622843055597905a25f44115595913a177c862506f91d241bc1cb81df12a24592a9dc89d0cce17a4a9d55938af215ec30355919dd2543c8bc558f91ca08cc1689566ab1b2b9c79d88dd162e2c649a98af923cd562e46f8f1f089e46c2ab3c8e503da559aac4ce691d4d561e46083c9231d56161b492b0ab07238445a85df253a4b9c8d5558191be3b54826557f91be113cab2557d8c7218dc9df557b9e3e06548d35277919a19c42569276aaf323347738671095a196aabbcc811906441c6319230aaeb237c7d0c8511f413f063c88fc0aae721249be85510b6155c6474852f1092463aab7c66d09ee13baab6c24911c9471e70591c6aad7419ca4654cda0c65332ab4c2c311e5559e15e9188aacb237c33b8ed2aac711f427984c4aac30bdc17c9522aabf1eec9ca51ff824a04b47b251c79c3e471a901d20323fe2d7c5b08b57169624e45a44e4f8982393c25f555d9b32367c78081d505a20a0aaadc88b1312224aaacc4b5096e3baaaabca7528563c9a796c6cd0e4a2104225932ca8e730943a28c269df7111477d521ba43651ca767cecf28e54876767921c9e7b3cf47964edb9db62c6a90fd1f7163951cea39921e9e4751cc67651e39d964c7c78b8ef323c53cae795931f1e46303aaaacf2b181551d67958c089ffb3ff4a3a4f1399363c4aa91c07b2a45554e80688e320a217142e190faa667216c999538ba71623a2a68ce110fa251fa9d8c8490f8e4ec289cd1391d4244bca685469895a51a29a5d34b11d1554616888e4a74707ec11d93a2aa271d24a894f039e0623a2761c84f1d85372e6e88dcaa4bb497446e5321a6422382a25ce152895510e3619442a87b034ca1e4deb9bd6379c12a828ca63b4c74470554f85ce4e8a99ec6cb26794c3e168930ea62b0b4498a52478bca11e4923554d85ce076c92c553583fa54d2a2cc6cd28b138e67088e38a4c307d417b9260a9971124a6550818e5e420439c9484a94f0d44a5353c785da08d40df90b8a5070be49415441a882238aa1dd43b11bd3b9677288e0a6771ee499d50239d0e238c7469023278d552e173824303b642aaaa4cfe711aa0722786c4831e193cee8fa8f3aaa8f08cc9f051a5a34a2382aa2c8b31125550e41c939eaa83237421d88391f1d54fe2f3888aaa7b10dc382553b8a32181aa9cc2f511d154de03e932eaa6b0bdc9cc553399323c4aa98c7d31edd54be227904caa5b237c4249084aa5720e4a94c43b0dfd549e3a4889d27bf177c9ef55198e925462a92c8e507da01f4a86552380fa3a8286dc7c721b551662249458a0eb23840ca80a120e95486224928ea8bb1124a2e551fa7223a9aa8ec8e91da23c163e388471e09546e23b91c4a69f239c8c5934eaa333baca895517a2ce45aca4d883b2285545609e9384aa272274a5dc5df2975544671c8ea2aa1f0bc41798ea0aa1b493492782f11d41538ea7186069c73383470485db1c71542e90d921caa133ca4790902f26a62be2a83cc812a0b51d464a8ffcaa072c340988b0eaa03130c4ae84c4a6fb16dc9be54ff8ce2196aa7ecfc7201623a2a7dcc251286309a91bd2371d9553e64798385023e3d8aa7bccfd29eb337c67354f3889e1c5aa78c3ef11c953be362883b105953b68d38975235153ae2ee849125853c0e4238f02a9d303140648ea0a9cf2124a72ced51045538e4c28604a9c330f41208c3aa9bf23845a4910f29bb2d4c5b4542191ba10eca1054db91d20e248af89412979536603d92449f1701e452652f1a8e64bc2864d0c911bd3b0e33e8ec2a08b41147c588f29beb46b46fa9160a9af237c2928855223225fc8d054d58cce443287fcb6f21fe2d245a951af8e024e7c8d78ea6a9a708dc1e69054a9a3075411a9258a99f0bdc92f54cd889a153c2168ec6a997153c8e3506591c20f4c83254c996be51245b0549ba936147446e54a786920d3c4748ea50ff6529aa63cc851a2a32646808f13298b51cc67554c3a54e45e2a60c8e9071246b2a5fd06709d952f6474838922c14a0e0699282a97722dc44a54b9851224fc143503fa2a636d481f533f8d4e4cfaa5bc67121f152d6474919512ee464aa59c65f090212faa58c5e7113a2252a57ceb105463a92a56c0a3235952ae3cf8ea6a953227430354a79d623a9aa52c6a72331528e46f916d121243b2a50c839105d527e42a8f049b97372c8e780a324c5527646e91552937025c4735499a1fa30baa4bc5e1027e23829bdc8df0cde4deaa4ac3652561524e3d587b311c608cc8c45491961a2c3c09981371d49419e2799066a91f0714473548d89d225b4276548b9da214bc78e5261846a076c93054899bf23a92a43c4af0985501e67a922124523efc9918d011a2a47b48f88ff7119e501a943c4b70aae112c943517791c645dc4a2919aa90b3ad475354838f521ec447a548191c622749e5547f9fce502c8cc547d90861c94996547b91c6408c8c1537991ce44549bc5389a22a50249768c35188e30bc9c44f339de62bec46f88dd15ce4d4c7998b03162d4bce88a940925da4bca991d11526454bae88a92eaa3df) (q (ReplayFast.packedGroup 6 0x5ab645f9570aba3182c8db924b2ba15aae4748dff0c0a39ac72f9636ad53408c7a3930f0f664622b53d49b0c0d5a963dd93a0a203026c8bc4dff9cc639c47f84dfda2d237f48bd8dff22d13bde9f195ad28563bdc91794fb2201504681d91f328215a8e3ea87c7277a23a2b50c07311c953061e994c09c93113c724928aad3f0f24926569da7c650ac8ee902f27663c82894c7c722515a6e46f844f10a246c2b4ccf3923a3474479e51378f8e44dab4bc4511dd95a5646e80932d270de489d569185ba3b62b47c8e1014e499aa18c3d3286153eea7d8c10a07740ecb4788e91ab623046ae503ba0762382b47cd5b07aa35728fdd3e3165e47ea87fcb5921fd5a3639087271eae11ecb45d6632d095a2646691ff8f8e2242936d26d23fe3b32b43c3b7249649944cf888ead0b130c4af84c69c7718f40b688e09dc33b8471d89950e093e662fe9133097e38cc7cc56838aca030c46f5329885a4ca2b31c6071f32182aa70c09324a9592647186952cad4f8e59194971649513e4708b4b16ae513a72ec07311c959f6b3e88e311d221249c88e5d27c65164a1f56418f565902b32c3d11db14f8eb2a88e910924e4472e85eb2ca24f8ca2c8ea2ac97163c2ca9390acfb5954b3e964b11ca01f403d891d2cca35245fe85eb296a5924a4b88e910aa1a7c22793911da23974473940b0e325384472912f03fe4f1c89c949328ae1c14383917912c2598ab32c44f2cc95a06b2a96670f561dbab3ec8e910aa1a7cb3e567f87ea0fb4449567d91ca0af411994b5123a563c22787192cca1b248c4567ba98a3402b3cc839200559de7b291749e37239c0e28f1aa51b033c9465675a012435ab39c8e7038a0edc8b5567181263e32b37d231246d59b634f8718acd70a2c489828ca96b3a0474794b4acd32d7c0b58b60a9bb05b459a8b61167a5372b33ce831d2252d2b32c8e90f820b4442a869f296a3a3c38a5663812623727c5c09522a959863d99188aca750ac53a942d1e513cc6a158f30a9c32394a708c8d11d221249c88e5d2ae22d2cb298d1d296a3a4463c8e1b1c2e337ca4b8b23201633cc6ae85eb2ca2598443f912929ce4ec42cd858d0e9a1d44573807315f22c3c6278c6328f229845818b171db62cb459791fb1686480c5ab8ef5289e481c5c08f3f28ea483c79e8b7d2cba40bc8f395571f163cc2b30d3e528b2570ab2ecb3f16a6576ab2ace7f1d1652d2b25c8e92c96595442493911cba597444385eb2b8659448cc565396ea594c3299128acbf113c3dd871eacbb381c70586cd1106539ab2ad64b2c925954a5a8e912cad596ea3a8c1cacaf238c3d59656acb3238c8c487ad2caf1204843565591ce0faca4b94d2aca719545ba56518d961b34751564f9d42593602a8282ac971a7c474564991d2238429788492721591e47283e92b1d3cc6a168f30ac8b3aac751564389261e0ab20c42f0e0958fe472891d231152b6474925303be52b2b1ed2531f5958ee36a86d7097d58e62b39150ac6f3fc44c8918cac6b13142619501005619ac89d5569857655a2b19c89d0bbe4d02a42c2a30f3e52127bdc8e71d4a070c7bd5631852e013c8de562f986643046128c272bba301439794c92c5b3cf45b48b7ca10330948408c26ac57377c752526fab864b0c9379312ac530a0c4a28284ac2358444445627a85254129f3cf6527ce0a240278ea4ac4b14bc3f65589a22e5622b11c09322f558868cd8dc722e5587e2e09118ac3b238c2409614ac3702948e54ffda3ee3ff4779931f1e2e478464b4f3da3ee3cf28f1d1f723c5435e8fb90d69e7f47dc79f5205a3ee481277ad1f71de93bde8fb8ef6a45b47dc9165101a3ee4402b0cc8e7076e0b948b5561791d222d4ab8561591c6227482b56138cee2382b08c98711254196832813911c1583e4738ea10126583aa42d4851d49583e473928520ba3e32b06d60d289218dc933560d9d4e512431c9266ac1708d40e79180ac13214476a882eac0f1f1c423882cac0b44bc1b683629baf0a2414387c11f221c726eccdd91bae454ab01c8c711924f42b00cf2326f2337c67355ff890254ea962c077095e4b12879c8e903be43cc6ed91aca3170ed48c555fd91c219dc2978487234957ee7c881db03aa50dc47454e590a253926ddc0a7067d36e66dc8dbb050557e622884491dd957de1468dc1050557d61e483d5112157ce7808ea1248a497aaf8c8e9116a14b49c855ef90760dbc9cf95ed88762372af5c7ab087612fa978c89d0e922232907cc05183e43049048c47241e316c9098c6f2a163214910953325e24baaaf4c5192939579e256865f0cb557967088e0d11be113cac055e3a21e2db2af0c4492b49577e58685d5161d57766128739184d576e5b58b351e714b1633b92c4abb333cc1918cf4abaf19dc2978632abab344c66f9238aba7342468587fd2b5545168ce896122895746a4d917aa30b385c70d9184ab9f11e42f58606ab9b3adc75355cb9bb6458a6eecddd22d557267a68ea2ab8f19ac78f8188ab8b19ac30354c191d2029ca6055c38bd217ac75155c18a5a4542adfc5df27d556f676885290a5a237c4748397235956ee92583b7112156e646f819501ae3de2adbc05705aa0a0aadac509086e12f2ad9c5010a0e402aad8c8e1115618ec8d451f7971619ac5c4521fa43e47dcad78b02a3ef47dc58d55af961a) (ReplayFast.packedGroup 6 0x54c42f596ed04661eacb7456eda45a0d7c1ad96ed0312063c3e3889d2d3e224c1eb888b06b20d74ac28353071a437c46f96dd05a2120403987ab28b25b94b1d96e0add35164a2d563b9d9a4cfc99e56ed8f8e2274b4f8893111617aca98835906be0d6c1ae83532802437c46f94c3090201f4ad38f1f2dda3c0411991791da258ec240889d0ac649bab1dd04d089249bab76cf1f07ae0b441ad835f06ba0d641a990df11be01f4ad390b92dda548c7c891791da258ec99e8ed4ac774134224933d1d4549be3d5945aaddb36e4141815522f1530e3e3889d06b20d7cad388b32636530ca2c95c2a9873abc35394c32a45511e22594471d8d37ee1c488df089e0d641af8dfb239651bc76888e11eee207c40c955a9bf701f403d83592be54a7e3d58ffbaa021314b63c43f22755a7eb4f88e49ccf14b484790991d46419cb73c44b29195a7eb4f88e92dce0eac73356e7848a5b9ab6acf472d155b9eb4f88e90f8e569c25780730f564f5cb7388e1116a5b5429786772722560ab6ad22d16ea01dcaab91f5243e47ecb6695a706b60d7c1ac969f11d22cd45a092031dea12bc03992af2b1a5b2ca168a7514c22b9ca848b3f21fe2e0479f8f2b2dce537c5be8f3d2aaa23848878b491e72402486b8c07183e482486096c9242222d42ef8481113a1eac9eb938f11be2bec1c893531822434c9f190fd0d8a30bc91796cf18b2317463892192daa1d246468c6318d6490ca998ecf2d8e063c0c48f1f020e4af47fd929f2d855b1e646839118220d6c1af922d2da64d4c1c7837f285a33cc5ba835d2d8e23cc5fe82cb23b6462464182b91bf654146268c771e4647dc6808ce9244e4ddcaea90d9201e3efc9a28ff7224a337c88a56d58d8a23a445a85df0902227425787c706b20d74ad393eb2812510c40f91e91d465afc7568f912da95b0eb618ea6adcf569c1ad835f06ba0d64916969f11d21f1c240889d0f5612bc03993d7271e0f34b6e94d3075a0eccb738073095e0d641ae835f06b6569c1c8942729c219aca9186c51d5e4604b708f911cd25a34b6c56e791be5164b7296e71e8e5a2c33581891e3e5bb4ad3969f11d212bc03987ab113a120446f94592dca0d741ac87c72dce58747a3926f0f8e2074404963b0dae1b4c44a8669098a40b483387f12dd149be3499441079a0d7c1ad887511662294456926f0f5656141c690b911e6548c14f8ead29725baca2d526f889e4e9c98796d91f221f749379580addb3c4444a945b103e42549a58ea6add73b148e456e98b7e3af2b73c8791e2250fab72c5e90bd6516ab63d22d06ba0d7c1ad96d32d8d3c464748ead0a563c44a9156c786fe0e3cb6356e391d20d641a9835d06b6569c86f88df28b23a8c756852b2a464bfc8c756e1ab8610bca2c8f9311be19aca2956df8e921a9c99e56d5a302548ab4fd69f292e051409e83ab11c21204b6a569f848a0e2446f945900fa01ec3d5835906be0d6c44e84812d3e57cc756809328de516ca1f940911c15b760c5819103115b6eb68922eaa5b134c83384d52a595b063f987f911e95afe47496bf1d455b5ea4d9152ad5b5ab44744e67890204f44708145292e1eac1ac835306ba0d7cad384af02e601cc03b9523255e460485c8f911cce1b140e796d921665744b6b96c12936182445093a70cf25b6ab60d6d922a644ec928843f1d6613147ab96c125395b6e94e9028adb31c644b2871cadaf22f445593a6adab0e241c380771cce548ab69c18b03260622788d18f1f2246028f4c44b251d50262ee93b8a5db1cbc75351e1984a309c85e92a30c6e22843044ef3a46e47dc78bd00d18994c7e30f8619231d3b2e7df8ff72689399e1ae835923023e4425795a711be19dc22793cd24be23a4abf852f1042206488c87192ae23fc474788691ccd57566798cfd2ba947c68f88ff6a41f024ca915419a832454c07d843d255140ee1d783b311e548b625c95a302ee197c1a988e506be01cca15c481255e5b1489d4db9a30236e475053e3a7c650ac5308a75285a48b2ad6d5ad2076483ab00d03b2c0154269f1942b2a113ff6ad693e328563ff28f1d5ad28564f8c8f151f7ab5a50ac9f191f71d964c7c78b8ef323c23242a03d03b280d4de681d9378a82740eca095389ab5a40ec9c4541fa7c650aca0f52f3a0764bca991d03b26454bae81d92eaa3cb4f8ca1595ad23ee479288ad5ad27c650ac8fb91151de64bb4a04931f1e2e47a478850d1ab5a4f8ca1591f721a148bead6922ea1a74f8ca1591f721a54756a1593e323a94846ad69210a00356b48004ec9a8563b228edd5ad28564f8c8fb91daada350ac9f1922ca3b350ac9f191d8a3a750ac9f191d2a3bf56b49f1942b23ee477a8eed42b23b9475ea1593e323ad51dea1593e328ed3c86a1593e31e413ca6a158f289e4f50ac793502fa7c640ba858d3e3285642c28fed3e323f947e69f191f916622d1a91ad5ad27c650ac8fb92349f7f40ec7df4ff7a0763fdab67d5ad18895b369f18b2ead974f8c59656c9ab5a311ab63c8e52ad223cc1659188ad8b1eac21f84bead871a7c93d89650e315b0626884d50e255afe819852d231d5af67ab932cad771eec2258712ad7342bc34f89650f6e1c6439693029ebb1aa48ca5089a1123d747ca56b79e8e598ab5ac91923115ace7a38f98ad63062cab452e78c6e4b9ab57c09322f1))) (q (ReplayFast.packedGroup 6 0x5bce7a38ea6ac272394b0988dd00e64abab78d5211d45528636294a0addf3e441a68ff0a4ef17bc93b55219d52427a74ec3a322f55b562f88dfb8a5245427eec8dd087620e47ee56a7a2d645a492596a6a99b381ca6651b18c8623d28cec8dd0b66146c8ce4f77a0ce46e26ffc5ed1bfd58ee46e85b7086a41b2b54c6a10ff64642984caf92612237a93fc7c111be3b5422786771fae41fc243906327853a4e71984c2a16b42d44744dff8922566a944c7c105aa4f02984d1dd261156162268ec69b974364a085613ac26239a765d00f224a3b2aa9dd3511d4a3a6663b82a318f14c2681793ff2a1145063de9140a7834f049e254af98ee31e49a894af20a14ee623b93b89e2319ac0c454d791be1704a6b4e859d0a5b6274fc5c10b8e3a9ab71ce1b1c32419c27789652781511e3528ed4a897419ca258443245b25bc277569f96be2da2af9d067098542d645f8f02ac27584c47252d5a5aa10dc85a50439d663a9a741c7ab09023e4c21b8e692d165a3434a96d91d061dba736c7b70e2d41ae83586051cda410ab09c35906ba569c2578073113a1204b09956d0e9e1d34af988e90f8e5a7c40e88c910e221fc916944711d21f1cb715447a88e526c04995230c1246047c88e212db23a7cb76544782e621fc438881f118e232440e88e90f8e1d343a7956d0902227403e84af06b20d4c1ae835f2b4e511ca1f8ead1e22548c46f91811f22073c710918f2db24c2474c8e572a76181c304925d1b6a198c74f8ea51b9623d2916d6132be623a4b4f887f10e2231c464881d0f8e55b4240889d245a01dc257835906ba0d7c1ad95a72b0a4a24a4d80932a46181c30491810cd6198c7c88e2103125b646ff8e991d3e3c7c47a90a31d2649fa944d5852c2657cc474969f10fe21c440f881d0f8e1d343a7956d090201cc257835906a60d741af95a70f5647a4a1f8ead2a4646047c88e212db24c247478f5720ce4a843358ffa9b973acc85155f3ac261d343a7807d00f612bc1ac83892be6237c7568ed5287e418c8f4569fac2655b444e807d00e612bcb4f835906ba569c3e38dcb292e41dc45a88a5115a238499790b923023e4436296ed2db154eea9d909e9b971f1cb09969f06b20d7c6e5958506be0d6491696130f8e1d343a7956d09022274039969f06ba0d6cad391811f224a2483b88b5114a22b436296d92d52237cb0493a10f8246243d9963a9b97548c756809322f250fc6e583590bbe2384935945911bd372e83b8dcb28b2237ab75c6690cc623d2b1dd3a70dd23e4a944d56d06ba0d641af835b2b4e17a4ae1906308964a243e091890f665b82ac2d6132ada0d641a9835d06b6437c85c88df2a463ab4a2c943eac27120444e8077095e5a7c1a9835f2b4e584ca4b817326364d54ac288e9070e0e2446f844f2c76207446396eb0272238433b93cd1eee4a2c8d8861b0c4a1edc862956f1f5244840499152ac775614474889d2d3e584ca4b935502e61204257888b2c76205c0498139288e2384a048eeaadd701f403d83592be5561644e969f2c26525c98d807d00e612bc1ac835d2b4e1f1c82988a5115a222c470881d265e04e4780958523023e44b6c96ed89021eac9eb93a70e425a2ab09c89d00fa01ecb4f83592c262274916807d00e65a7c1ac835d06be0d6cad390532dda5baca4d80932a4637ec40e88c7103e3c048c096d51f225b64240889d10e65aa430388df0cd6198cafd81890f6e562c74e8ff2adab530c98d4dfbad3e22743e3807306be530c445561391d257cc1c488df06b20d7c049946f2c2637eab1dc07d00f60d64af956ebad3e2274039835f2dd65bb4b4f889d20a61204916807d00e612bc1ac835d06be0d6cad3963b103a207c43996a911be113cb6a8f0104663ab48bc95211da2413478f81890cd61eac84d945aadab5bb491695a706b60d7c1ae8359113a1204b4f90532c76207443996a911be113c40f88ad114a1f1c03984af2daa548c75691791da2413478f81890cd61eaca2c944321363a8ab75d4c326355b5646f844f103a12041ac835d06b6569c8c092891f221f04b6c91890f664e9c3929603290d5aa6470807d00e612bca1394e10cd6548c7808e6923023e44b4696d8ac770d7cb4f889d0f8e01cc44594c38f8e12043d594432dc15bb6b4f889d20a62384ac2809306b60d7c916835d06b20d4c86f88df28021f1c240889d00fa01cc257969f2b4e5bb440e881f29860624335963b1e0208cc8bc95211da25aa4240889d10e61eac9eb96d4ad534c6c8c795c31ce61eacb0a563ba45a0d7c1ad94c3031219acb768807118e2074b4f835906ba0d4ca0090df11be0b443e38481113a01ccad390b92312548c3d99179290e3b44b1d84f505a246243d990df11be21cc81696632d521cf434a958f0e0d58ee98d967d231a419c3fe9168a0a7177c45a931aab0b01f41ac9523253f3c0485c54c3adda207c463881d2d3e0d641af835b06ba0d4ca0090df11be530c16887c70902227403e8073095e569c78f8171253e3c041198ead22f25484768815502ae4134221958526364d2c8c795c31f2239cc829529f82e23c7c168940121be01cc25790b9253e548c8bc8ed102aa055c8cf82831f22463c7ed8e9b2059414e829947aab0b120444e88730f56516c7fd84cb23915bb6b4f835906b60d741a990df11be1f1c240889d1116) (q (ReplayFast.packedGroup 6 0x43fc5c08f3f2aaa47ec90192051e56347453a97d71e72402486b8c072182307cb649209242243f4b8a93891daa2bec86957e791ba569c47297e72fd602fc47497e9048a5f8c3d593d709025fc40ca83cd031201ec03e886d0cd65a14473950d0bbe5adabf8c8dd2b4e23945ba97eb017e1204a0488e92fc61eac9eb8b3514c23cc4ac696cb167a318c5a494df16fa3cf447385df116a5fc4ae087ab27ae23a446e80bf0bbe22d4bf888e715ce51e490f96cd166a2d045308f312b1a5b2c59e90ff16ea2e0479f94df16fa3cf4aaa8b492da64d4c887942d23f6480c9028f2b09025fcc44e88e90b3a166cb409582afe72becbd28f392012435c60390c1183e5b2490492112fe55706ae09651105220ec47488b50bbe22745739479243e5b3459a8b4114c23cc4ac696cb167a43fc5ba8b811e7e555446e80bf2da64d4c887942d23f6480c9028f2b09021eac03b97d71e72402486b8c072182307cb64920924225fcc57d96812f255fce47497e9048a01dc03d807d2fe6543c9c757f3a21e2cd453a8a61180e434c47497e9048a32346798d1d2016337c87e8c2f2d9e317463792192486542ca999221298a340468a91ed201e3efc9a28ff7224a47ac6888cfd19ce5414b8b8ef7245e2ff49f18c1105a20e6c1c2821d2ad24622bf8d2a1090e18e4335957b0311570647485db2b8214b428b93912fdf4c8475357ed8cd636d2bf5c8e92afe23a446f84812812510c76a57e9913a414abf3d70f11d15f9687e9732afc70fd41f691272d062274445949729855f8672c8ea2aa5b4f44b4257df890220c4bef952d27a222847a357df89025a1426286630de623d44509056afbb443c5a557c3af86435a85dcd091a16402c1a8834f21755f6e10e971ea55b23a434f8e8523294b1e96395229d0f1a7cb6c8e8d1d0e1dbab1ac8dd06f2024cb4a96350cd64ab2becc66b290d5e4e57d8af92f260404082945f2dae19acb0684f5290d5f5e5308ae711ba29d4a169508afab40b47f987a709895f4e05e9710af6f031406497b729d14d86b0096cf26c25412bdacb4b16d2576cbda94c8afa30d3c8b557cf96be2d84a64816d02d6440aa09d5051e46504c66f8ce6af9b3c8c68057cb81263a82be4d3030f6e42babe3c07711c95f166128733184d5f0ebae9008af83051c0a28ee92a1e5edabdfc66b29c55ef66848d0b0ffa0d4485e50abaa1e42aabddd32521794bb66128c272bba4bb2bdcc6a5286d5ede7a4971eaf6b4d0c817548d888a5232bd9c7f127a15ec63358f92af5f419c7f44e939d2612fab14cf912c515eb63fe94a6af57237c57d935323a55ea624084f70cc65a12bd3d5571e6201b453057a595ce237446f8afb26a65dc2a4cd4992d9d5e8e60c9774af431eac23b90570ede252caa3579fa8ea56b2bcec8df11ca548ca2c86771d5e3e9c9dc8ea32bcb14a4af2579b84663b348de569391ba00a4b4957999f4e4ee476a5797a4be548abcac2331d9a0a32bc9cafb02122be2742ce8f1d095e463e88fa727723baabc7ceeb2f1b3b54893578b863e0c741a39726af1303240628f012efa53a2bc3cb811e7d5e16b0d9522af0701f4780977ea90b0a9ca425027a782419c8135781962e5b2abbfc07b2a465df6a19925eaef70314b0d564f9e02593abbcc1df1e024e64b275777a20a2c3ab26c24d2c995dd661796ceaee722742f5888aaee3479c817576f91ca09149c6d38d11c95db662b8c6aa5ab1eac96a576b8bda4ee2bb4c829130620b2a63cc63217a52bc61992132d92542c62d922118de531abb3d02f167d5d9633584831f255d8e416883b22f55d867c8918eaebf3b3ca829600aebb40bc79c575b84665d667b2907caeaf33f47fb8d1123d64492a39cc25184e51cc3a088f4aeab31dc63c935129095d4e29387fd20315b8e24396e2aea34d14ba7d1eb2e9b44947fb574ba45642049175749842e2ff2ba3d3892e8b301c60c57438f56510482b87a30de64f4426254858f4a521284bc8df1daa425aba0c2332c7d5cfe79c9674ae7b30bcb678c56ae775574a9157399fe62252723c4f31c8e13baa8fd3172a3d5cde5a488e12e46443c8045121a2422c3ab9acb0d161e52447598e9eae67318c5ab95e317023cfca3a8b5316d2482c60e8b7d18663cf4b648c05242230649c45731967e537aa63d4c725d55cbe673972d98d6541a83ec28d0512074483e572b96fa3cf2b94d02f167e2d4ab93c28d2bee5222b92c1d505055c8e5308a75285a4762b90cc6f2432490ca859411aa664884a628d011a2a47b4a08571f83aa4602a15c65f285555de57388dd190255dc9a88e99245e524491591d7a3ae435aa8fd34b2a3d5c761a783511d494b567ab92d4ae3710dc38057199e9e4bf47538f57131a1a548c8571798b231acabb8f171901567eacf8ea308963b1ab89c7c7119a5c4ab8ac7c928855b5e30586090cd65b5ab89c559294158e628b85212c715c460a094e0a107420c84451b78a3646dab87c89d2b7d5c36b688ef7245e444c5fe570b8f8e233445994b0ae1348ac91757078d265292b82c6a52db15c0e3c59440aa7f2274a9f5701a0c65aea71dcb5f1c762d82b09c4af2c255bfe33392cd24eb49d475356fd8d3e1c528fbd1f723be318c8839236adf7229444956f991d222d4b5f56f79d5a427a951cc252546309ab7ac43509ea46e29b8c69b26e1) (ReplayFast.packedGroup 6 0x51ea9f6d1bb051a4fb43e08faaa68b09141e495a703be0e5c16893e105063b149a281df07da09141e495bd25c20514bcb55bd91ce2384240940911be51643d58677113a4934a2090571e8e4cdca2d87a50d263a9cade84432b014d1617d82fd2a4553768178eb729ba5242babd7572689449680791eb1f7e44947978ff71e815cbebf188dd2b4e0c9c1918331065e5cbc47297b700e65c5436287c70f5656dcb4180bf224e5014a3188df2c32220c46488c722d2113cb0e949b0dc23d347ad90990f6e5f7aadbc6c5079204f444e95b729863db40ca84af28be19ac7414f6d848a04f4a61889d09021b1425795231d06460433582b328be0a0c78f8ec5238a3db2bdbc3c9048a0fb444e9515072e0e041c982d127c2237cb2682831d8a09741f6813d09021eaca2c944111ce5b9414f91c52076516cb6e8ead2f6d56de8e588e6af6f4cc4bdb572f91ca2384bf1832f06460c9cad397152e5e0e0c1ca88dd11c209141f697152e5e02fc1e484810f56239c8b583af0766492c1db917f07465b4c47982cb053e0a32b97c8df2afe3b5423c9408a2d745ac47350bd98c652bc85e8c85185e54ccb6794c518ae5cbc9bc57bfa2b25274bdf516ba2d6248c8b356ed88fe1e94a205361a41a40045a48b5711c2443c5b68cdf11ce33cc4748c63167a537c5c18f3f28ea307461996c918b631bc90c950b2e662df46848d0b1e7a1ff41a88c05295e30646428c2f2a664d82a70c0bd29c1491e2469246afc75f8c03988e49cdb229433789631f2a39b47f94f6d91be51647b655a98d2a1c843824e71a4960edcb5b54b1a5ce18543099390afc75f8c47495a7296219642598657096239c2a58c8e90f8e5f8cad394b09ce340cc8934ec1913a58744a5876ea96323a43d591330cbe1eac44e88cd29623b0481688310d8a5da2743c8cd2a7d5f8e25797e2a11342249d3860a9edb237cb8a844f212d5f9e939929d1d4d5f8e47487c7191a2b9ca3c921f23f65b3459a8b4124062984798958d2d962cf487f920516ea2e0479f8f2b09021eac4728cf311d2318c46e95a71a3a4f5cbf197e711c22d2c5a98f6d292e04f409d81391a922274446888b114a22b41eb86c51d0e386cab19095299210bc7388b6904662df479e95552b52304487e96ed183a4834b6c8c331f221f64b6495b71a164844beb8f392012435c6038c1919be4e22743c8c7113a2cd45308f312b1a5b2c59e8b5311ba5f8ca1687ab27ae32345739479243e47ecb668b41240643fc9028b811e7e3cac2408c631a3a402c66f8e87113a2cd4ae0933105a201dc03e95231e020754acd4e87982243f4743920d29922da45be8f3d2aaa307461996c924224e2460c8c0721ae402479c80772fad3db646e88e911ca3db42f585e92ca2530cb8a968323d2570a7b6d7e711c2569c46e88e511d25f8c6468b4b1eda473444e888d114a352446488c715ce51e490f96cd166a2d045308f312b1a5b2c59e90ff16ea2e0479f8b5300ee5f5caed8b7d1e7a555479c87ab27ae47ec90192051e5612046798c631a3a1b14ba38e1b2542558c84a94c90cc610bc80490d7180e430460f96c92412484473892f3114a51cc66f82d100f632346318d1d0466563c5fe90d52712342c3ec933d1d463ab4bf59522a5e7304487e96ed18325b6461787d92d9e342c66f92f2ae8f2cd447297e711c22d2c47495a711ba5f8c6468f6d239a352444e86c515ce51e490f96cd16822984798958d2d962cf487f8b7517023cfc5a980772fae576c5be8f3d2aaa3ce43d593d723f6480c9028f2b090233cc6318d1d2016337cba395a711d223943d593d711ba5f8cbf388e1191a2d2c7b68b351192231c47391cd1a92227444683d70d8a337c805807d00f622945739479243e5b345a08a611e625634b658b3d21fe2dd45c08f3f16a601dcbeb95db16fa3cf4aaa8f3914ea50b48fd9203240a3cac2408cf318c6347416893cf2012435c60390c1183e5b24904921121fa088c10e938921aa2ff41bc97a92b36563c1218f012c2a3d1ca7480930dee5a2cbc997d50cd6434c8909418ae8f304487e8e87183a482ca649746afe70fd41f6889d111556a611982d126624624a9182572b51570683d93ce9ce35854728945b0de639c2bf5d33103aa462412b966aae8f30cc80496c921ae4844ba3559b94c23cc4ac696cb167a2d4cbeb95db16fa3cf479c900921ae301c68e8ae728f2487c8fd96cd1682480c87f920517023cfc7959555183e482486096c92422323463190fd271243545fe889d09021eac46e966b2bee0a0c8c48ec504ae566cb0a94410dea0a8c41494912fd54f3e24087ab16be2d84a6486430d2a3d1c3b7958f0f324f3c47a55a983aa0a328e6c48110ea220c73583cd048a239c44e87ab27ae01ec03e950d2c2a3d1ca2086930d8a3a9cab18e4d1ca2473421786f31d4639c672c88289cd72274847918d1cd639c48494f6d91ba569c47497e3224e5a0c44e8f6d11d2530c1e6824511d2239cad4924f249a0bc4a9155a9913a22543d593d7090258547a3968b0cd2198c362929b2c0e1bccbea4f6da986222abf3d5a711ca5f9c47388e92fd20ea41d188b5113a051409e9497090250243d593d72a463abc7b695a911d222d48538ea727025fc64b68ed69edb1eacab19321085e3db2bf5cae728f2487cb668b4114c23cc4ac696cb167a))))) (q (q (q (ReplayFast.packedGroup 6 0x2394b99889d21ba12041e98d4918c62374ad38d1d00ee01f425795232fae3c04a358eaf03b63b140a8814d2cd6546c5a58b5f2f1e3b5479c965d11ce337c464900916fa3f1c9428c8d21ae3cf43629337180e55547e58c112182307c60c88312e8643f4b64920904ba48448b595d927113816bf1978b11ca5ccc3d5848107a6227446e95a71c0a5a0c06280c91e0251b43e082d10d8a4c3c7e593a10dc23e44b0e876f11ce252c143805529d20accaa6546d91ba5f8cbc597331c0a239406280c91e025a0ca2c889d21ba1eac24083d32b4e01cc03d84af02f6548ca3592b71d5e076c76295c32cd6546cbc788e711924a14362946d1f9620c4ba1825d129645ac8bd876f0642526c34a960d21253816472807b00fa38144a382b32aae3a84b0d88e69c0b5b740398e052c36239a702c4af00fa01eca2c889d21ba12041e995a72a4651ac7808eaf03b63b14ae1828d2a365e3c76a88e711924a14362933723023f2c74182b1107620c4ba1866b04ba0a440c48e05269d49d67a396e51cd249d2aabd25f250a239ab99c91d11c95de646f88dd00a2053492891b522b640746d88ea4a66f0f4c0ef82d1266e5de2be1c7ab09022274141828d1d8a252c3b786931d46570ca8d533783f6593abc2c0bf2f095fa646f8afb26a63bdabdbd58f18995e2ebc597b715ce51e490f91fb2d9a2cd45a0920316ea3bd4470910f16922d5c5b68b811e7e3cacb9797e919ea177c44e8d492fc6318c46e8d1d0902239499b8233048e090c62694e911ce337c7e397c3182243f49069001191a5ccc646972f11c2239499b8233189a5f0c6088ae728f2487c8fd96cd166a2d049018b751dea443c5a48b5716da2e0479f8f2b21fa483480097e311ce3f1c66f978b2fd233d46a48c631a3a555c47088e5266e08cc36287ab2c3a1a4cad386f51f96158cbcc555797fa51d460e93891832301479e8b7d29be2cf4b65958d2aae3cc40368a60ae67237c57d8f3326a65b2c59e94df2e662df45fe8f3d06f255548258c1d298e4e2431b8e691832424c3358c0729365a4c86b80772e6d5ba6af296e8af875f8cb97889d11c2239499b823311ce3f1c66f84810f563d1cb0e8c4d2f162b9ca3c921f23f65b3459a8b4124062dd477a910f16922d5c5b68b811e7e3cacbf48cf51a92318c46e8d1d072e237c57c8c8d2f861a4cad386d90dea3f2c2b19798af872ff4a3a97c32aae3cc40368a60af8756348f396cb21fa2cf490594df20022df479e8c052b5a307c74c93892e6a5f0c86a5337af162b9ca3c921f23f65b3459a8b4124062dd477a88e1221e2d245ab8b6d17023cfc795972f2fd233d46a497e318c634744738cdf1f8e4cdc5fe947526fe5f8c47097b72f1622742ef88e50f561204b19839705a24f8446f821d2fb64624257952328b2095c9e98df8a6ff304487e8c1d241630ccb649211191a4e2460c8c051e7a2df4a6f8b3d2d965634798937f14c137e6756945aa1bb231c41a866921b94cdebf1972f11c25edcbc588e71f8e337c44e88e50f5612045739479243e47ecb668b351682480c5ba8ef5221e2d245ab8b6d17023cfc79597e919ea58cc6a48c631a3a4cdc46e88e72a96177c0ef82d103da57dc6fc958f23123d1c03d9783095e085ca749634a66f304487e920d191a5f1caab958d2d962cf4a6f8b7d1e7a555460e8c332d9248449c48c19180e435c8048f3926fe5f5abc5c91d11c937e64738379058a00a40f6904b1e860862abbc2a328815e768339099098949fe246927eaf6f5f8c47288e705ce0ba4a915789aaae3cc40368a60a68b01ec03e928511cd5cbebf188dd2b4e5cbc67a88e5268a5e2417d82fd2a455e26bc481df2f6d5e2636283ed027a0f2444e824511ba12043d5978900e602fc0ca8189095e19ac74184bf0bd617a4473842f249a516abc4cc1118c62be446e83ed027a01dc1228c8d285a1eac2408ae728f2487c8fd96cd166a2d049018b751dea555cac696cb167a43fc5c08f3f1e5643f49068a751a3a01cc2578a612f120f2412283ed11be516444e83ad090250243d5979d1d5a516c1db88e6af135f5c95b8b4b2cba2df479e9555183a30ccb6492112f122ff46028c19185e5b3c62e8c6f2432490ca998ecf11ce1eac24083c9113a3f1c9269221189a3d1c62b8cdf299231aca6295771a023b06a828d151fef339c8f68cfd201e3444ba8cfbf2ea15e2603d97832f12586c47357979d8a3f5a9a2d7e311ca23749a297971fee3b0418f83a322d53b0646e95a72fc60f24472824511c24d14b9797971fee3b04362904711ba02fc0a287ab0902238412283c900e612bc0bc81732efe548c95b918105660a0cafb828d1d8a37e447392512f16456c21f8db12ac6407433b844f266e3d7a760c48128121eac46f95e5089e516475186931d823e4499e4ec18cee120476093ec9fef1204470940907da09141e495a7075a22747fb8383072a0fb41e4824511c21204a0483ad113a3fdc05f80730bbe1b14257807700f601f4741866b28be3c7ca3d8f9103b65b64a9190b32b6e58f2a3dc3ed017e5b4c1e48245113a0eb4a3d82cb2076239aa3dc8e10bbe1204141828d1d8a0974a3d9123204d56dea4d90929fef1eac46f8677089e5164af28ea328b64cf412e8f9127d9579646f86772bc95e5e17d82fd2a4556f633b8fd6a8f7408c3cf96d91cfe) (q (ReplayFast.packedGroup 6 0x4786b8b91e1245d4c4e1978faf065a4c4a8ddc23304ba0a348dd9797050d5fde02991bcafeb1eacb0e4f2f9e5e3d02a0ccf93086e5b0a890c45121e93a7647380931d3a5ababeac63d2dad5e4e31b85db0a2e1822b0ac1412c355746240865f2ba15e7e8e88bfd2f3d5ea6753959b1c6a40aa9e7c4af0cd65a1273dc7bb1cf551ce35487bb286d5f768e897dd23a94bce7ab96c2ae8f3e443ba828cae0711fcb8151cd80ee2392a25ce152895566e7ab927b088a3d6aae0cc811e253db6b8b8f12adcf5b9c75154c38fb64462befd5551839518e6418f12a247120432f8e68a0773d5c97e8447265956de111966aab0f238480495871f2243e4762828aa8f73cd4bc553ed8a5e4e427aec8e911663d7279bcf371e493d7ea4e8606ac6b548c472564d879a5932b4fc47720ad5ed6bda969eaf07537cb954df98b7a16fc47a54b38f5610bca5953d39e4e479ab19cc1d26ff30ccb6656b5857a5ad2b9bc24f2a455a4e6748cfd1a2e47b48078f372d263c92a12c0bf284948ae2ec95e6abbb5dd4b6795dd24565324b3a555f889e19dcaaf573f966a443cb9f5693ae9a47ac6888d131f8e337491c54c797fa5372bccd33718dd4d3e3cf9734ae434cdcb90560d8d464cf2a36cc7119095d0e84986390c6e5c62aedcb0d026a2c3aa6ed0d521fa5dd2892cd1122495ed65a588e12f6a5374aed4dff896237fabbbd77716193a7e5868e9f161d3cae1279398a95b366c6cb94acab23367c6cd9590ac7b05146cd963ca4ef198493b5493a9262392b1cc7cb0bc658e28f4c6c7095647a2902d2051e553bd677a8f2aa40f481490352119dea481a797cfbf1e5d3cde7df8f36ad935b249085337ad923172b66d6c918b53b6e76d96cca43f487cb664f3f97063cfab65cb192d9540261ea88e911820f5c4704e6d8cfa39b2b7fcf472dfd545e8b59516adcb261cb7256d7a18a5b5a9cdd5c327355bb6b7688e2aa3701bc4725713908e5c4aa66ce0929995306a6088e8a30b38748c255e18abe5782af7c36d2bdd471e70391c6ae670a5c1e9823305a201440ef828eab170654ac554d19c1e5342a3fce0f1c2251faa29d49728a5435e17180c106de4ef2770c6c904115f4e17997d2a81311d4a0456b5ad6a2392b1bd63711d138ce7198ee0ac1706dcb0553a385ce4e8a7c2cf8511d14a1e3639286a87b50f446f533d8e9a4cf2aa6c2352a993c2e2288f0aae2f5c5ca145763aec6435ab97d43317f95e168199784ad030d3c928570b9c0a23a4b859680ad835b0468554b791c2124ca5b56e194ea50b491a51fb839a4602b88c8e90a5a42d2a3bd47721ad55de3f98d0aa823542c64294109ea709447a94dbfa19636fc8a54f539ea6543cbe956df96d24742bc5d78b2cb93cf671b91b8a897385ca2551d5a3aa3cf2b40d68100e62392b40c8dd2d0202fc4748e052dbe12bc70296812aee569c09e81950f56237405f88e911ca517c335807b00fa12049eb968511ce543cb88952323f61f1c757848111ca04f43d580bf11d222ccb708e6aa3f712043d58f4f20ce1a5444e876eadbf22cc3e396df11ca1eac9788481292e5b82abbce0511c2549c47487c711ca2374b4080bf1c0a569c03b84af11c21204a04849311d222fc3d593d72aee3c7ca5895572f0a3aa421797011f2619ac473945f25c25f02abbc7ab27ae23842409409092623a445f91a52aee14b429387bd0f6a5944bc29707085e3e4c9d4979d0cd247eaaabc8e10a5a176c8d451fb8d4240d48ca557791c2124c45f91a509d6149c8338f4f0d421e0ab80c6a92e015ede63897b718ad5de67138ea2a3631bec36e8fcaa0d312248c3522da0ce48b4834507b96be2d8483d91b0af0b5944b838ea2a68b19f48a04e83a05e3cd2bb1cb3528ed5a0670288e500ee569cb4088de9baf570c9785681a8b223a4b6f87c711662274ae184811fa65a04751939b0a56419c8c7877f0f0212bc7f4575faa665d7abd0cd151f333444765d1ed23d63b2abe1d0632f855acea628ce71a0233f468a8d1128e347b4892557191d222fc35387c92ae1491e2478fe8af871aa4b524e8791c222fc24986770a5e4692702d6a11c094d7e9af8f12afc719ac8ad4f339e665b2a9a6c2d126995636ac696caad9f30c4b67538d843a4e32702c8e51c0a5f8cad384810cbe1eac7438e050bce239412297e31c0a239cbe187ab0cbe120492384ad256e5a141f68e712a29491ebf18e0511ce5f0cad3924711c13a1e743889d0bce4d04a3886070c1612fcb598f99085e08cc34a8eeb0ede4b44bd0894b1d1a3b143628dd6a48f1eac32f8481095a3e4c95b92472d0a10bc73888cd2b4655e4bc886cb2ec55f0e3ea82e51d0d5d5e8078cf51f7e5d5abc5d7dd16d13816bf18e0511be0e5cbc595a72f8623944a388dd072e569c03e84af05663a0c997934524bd3a0e3d580bf00e612043628195113a517c3358e832dc23abcbc288e6af87239403988df032a237405f848107a6227403d807d095e5f0c09c8173265e3c04a3581db2cd6239cbbc82932aed5f0e36287ab09022274a2f866b1f263a0c21785e92dc25b9499e82331f225f0a702d7e32f1623947028139027647ec4a3807d2a460accaab51fb91ca01cca2c8ae728f2487c8fd96cd166a2d049018b751dea2984798958d2d962cf487f8b811e7e3cacbc58e05027204eca4b97e32e5e) (ReplayFast.packedGroup 6 0x29d4beb942d2e7e604cb8b98072a0a2bec6738ef31a0648ecbd0523580e62392b67c8e504a6603c74ece9d11c943de472807711c2603cc108e2b072e43dc2408a61071238148838cdf16ea23749a98ae72f4e3cecbc08b4928f2487c5a18b572bc65e1c59a8b3d29be5cacaaa91f9240648146088c1d2412443c47283ed191a29d4beb955f0f765024a16973f15f6301c9f190c118325b3c91796c9266e316490a8c712a163214a9994c5246a0914bbf523591ce3f1c911980f071238148838cdf11c2443c59a8d1d072e304446e935316922b9c5fe86c521fa48d4640950519ce340c68a85df23da5c54bab577f91ca603c74ec8dd11ce0de41728929017e3a74bbf50f780e62392715c8e711ba603cc1088e52e16094c1f680bf1c56089410e963f21ee01f403d87ad2a1e1204bed97c12a463ab4b57810328be19ac7c98e23287d38ae362970b11d2238471587470e9622fc35496bf1c4e1eec3894e2bb01e6084b858e2b21fa2dd446e935315ce5e9c79d9781166a2cf4a6f972b17fa30146088c192eea318c4708b4928f2487c5a18b572bc65e1caaa90c1266e31bc92191f92406481460f92092d92486464695331d9e23941f6874f0e9a3b5457d97a52e7e604cb8b95052c263474a7a8c8d21fa2dd4a6f972b180a304460c97752e7e604cb8b95051e4633cc680922711c2443c59a88e911ca23749a98b4915ce33f49bb91ed201e3cdcba691eb1a2257546848d0b06a21ff43fd94af246e476c03988e4a3b7298486191db00ee29d2715c8dd30422394b858253301e02fcb0983ed1c560e141cd822503da58fc03e807b1da538ae4708e2b19be2dd446e935315ce5e9c79d978111c22d24a3c921f16862d5caf19787166a2cf4a6f972b2aaa47e490192051822307490488e5017e605cbe397d72e7e301c86096c91832318c68e910f19e623a41f68c8d110e22d49b78afb27c648bcb678c592e2e4cdc63895052432490c673950b2a6633f4a628d01244e4ddc8f6900f1e6e5d348f58d11095e5f82769ced32a1e5b4c9c795689c5723a43a3874b117e1aa4b5f8e2b2d755f863d597e0a71b5c8c86d51d7895e5b8a86dd10f2ce93bce8ed8ef2b043603cc10874d0e9e3b543a48c631332239486d891d2da1436e47085df1a9223a445a87c720ee2324463881f1036201468e88e10bbe23a445a88e521b61f1c6798cdf11ce2dd446e935315ce51e43a6874f1daa2bec58197811692487c5a18b572bc65e1c59a8b3d29be5cacaaa910f23f2480c902874918c655b44cc8c8d017e43f490591d717fa30148608c1f2d924e3453084810f563cc473597a52ff25cfc709911b0c72435433586092712526c72c8d091a1642eca1f87f91b6a388c84493aaada32dd446e980f26a62b9ca3c8afb16065e044708b49243e2d0c5ab95e32f0e2cd459e94df2e5655548fc9203240a0e5c6088c1d24120e2468e88e71f8e337c2ef910f1a92323447297892f4a5cfc60390c118325b24b6897c72e42231c4648b7511ba603c9a98ae728f22c0cbc088e11692487c5a18b572bc65e1c59a8b3d29be5cacaaa91f9240648141cb8c11183a48241c48d1d11ce3f1c66f85df221e323447283792f8e01ccbeb93e32e7e120460390c118325b24b67933718de4864921950b2a665314a039379064e0c8c673904b22d25a9ca82949b0cc64782b90c07327c65b3cb908cf5116a47fab68cbfd29ba604c99b971718de541490c924319ce542ca9994c526f14e365ba88dd26a62b9ca3c8afb16065e044708b49243e2d0c5ab95e32f0e2cd459e94df2e5655545fe8c05218232349c6806d2ebe29d4b9f8f272f49475e6798cdf11ce2cd46318c8d11ca2dd446e935315ce5f1c0398a7514c21204a1691d71cd6301c8608c1f21a65b24b00977527125b4499b8d091a163044bdb83512b1e4864c0c5821b0422382b85d6132e156086a9385df113a4d5470251d9a3b26082bf0d3d72fc160868879674afc35f8446e57998df620b2bf0d0bb2016047401397e324f9580666f88e719e623a4b67933718de48649219600ae2b239ca9382e506461aa4977971522d61c4c859924b1c4e5f84304522fa1fa48babafcc6317fa5d7ca6e9799242d5d7e5fe94dd30264cdcb8b8c6f24865d7ac0fcf3b2f0157168ad949d2b895f966088b4911c22ff4bf2581d87e22392c0dc8e90f8e6042c0cd50b189a42f2769c145028e3df4be0531791be2384474852f262e3ede87c8fb723554cce0fd971ea5d71204b62580fb01e4bac999874f2b4e3b4a9b7c8e10cee23a42978e7d26dd605e03988e4a6df4dbc87c5815a64a4d0c9795813982243f4b84581191c223a445a88df0a5e3ebca1793171f6f392c95d4ed391c223a445a88df0a5e19dc76993172b0611247db580fa5d61d343a78ed511bd6036ad1913ab017384c82858098f5610bc7e158078e9e1d3444288812f1960163cf9648b0072cf4a6f58018d3e1fb2bffc8b521b54cce975874d0e9e4ccc47088df2ffb5164bfdd5e51d454c4e99988e1262655f4a1757f98d8a4b52975c8df25d62394ba1d2c511c158662ef88e72c320edc1a4917b29365d0abcbcf4f0b8a439abdec7850902439c98186630c153cae0fd8f2aa57746349c892bb1d4d4baeb098e04ac03542ca9994c52c023404a8292272e2e4bac91797bd1a295cfe5a4973f11c1))) (q (ReplayFast.packedGroup 6 0x315c4738c6b1902504a6e3cdc71b7a0a22b8cd1f511be2bec58197189da72cf4a278b592bc5476e768852f219553d624087ab0edd5f0641d883922a5567e831959eafb70b44babc1df2bed411eb939046a6273cc48fa8b032f022cfc858978aa98323a40ed82f72981551e472954705a208cc12b9188aa7b1c9ca9e57dda3a65f72a3bcb4b28ed5b06b608d08a6d71eec2448782b0272ff4c095491961a2c3ca4888dd2262237c9b59312ae2b1b144239806aeff0a243e08712af43047401b90369f1723747b292571f15601e35487bb0e255a5e46f87bb032a5a5c389536586ee4d9291ac6c510760dbcb0356cf916a121c31957a78e4a210c38c4ebfa1d63afaa01c373280555ae1b79402abd34c0c39e8ef0ac831eac21d84bcaebf0b4401b80391e025c9a871c8e1014e438a94bc673252d5e1621d906c9e973d2cbc24ddd9bba45ea896c2d7078e44b2999c24326655ea602a8dfeac3340049095141908a22ec8a05743813a3a92bded35b2bbe3a9ab17c1a12c5d4b8e0c992e29d3b4c0c8d55005913a40128ddc3d12d2142f635294d0abb30f4c0ef8dba9f871eac21d8fc2a97b23a405394bca713035c1f88362a627049c7525411980a430460f96cd241231bcb64921928215f9604880992b215b4686c95d529bf3f1c68855499d4a3d0c01b8226a6db23a467a8fc726d93afe75f88f49f8b3f14aa4531d81b64c72b8cd3672d4f4eccbc050f391d20f248794e2d878a23ca9fec8e907924ff2b17c3c52d2137fe47083cb014e432aa8dc37321bd4d9e79d978126ce5b2ab59cf59294952b647483c929593c4e63197172486541478996b2aaef55dc684531d81a63a8287bc43b1072594437f53158e4e4c52a3dcb35167a51eaa21c7cd2885603e447899f11155da65b48f3eaefb5df4750570b8d8a5c2cad3961310764d84bb4980f21ee0e5c3e388e8a1ef43dc3a4931cac6751d4b19531dab4e4d8487b88e1263a546ca598dff2c5d4c76b8595a726c2584c41d90f7263a5da287bc6c52b4e4d8487b96131c5a3812b85c6c521ee569c9b096131c5a5c2aae8c43709ea1302a59c4b32965607e798981ea4e349c44704e2d8e9e1d347739600aab3124c8d3531d91c222dc36285d90ce2124c3dd931d2ab24b3c71692fcae17584cc07970b072e1b1447090f72b4e4d842ec88e705ca3814ae88dff0cbe120431b863921665a9c99683492e321104b17c8cd2a31406e80d943ead1318e492896d6a1ef569c9b088e121ee238444e95a726c217bcc07838911d222d4b4450f7aa4e38143a7874d1dce238446685ef0ce2579a9b0d361123a23929b0d80f26c20e2487b962f2d7e603c9b083970712537c362962f191a239459a88dd26a62b9cbc48f3b2f022cf4470910f169251e490f8b4116ae2db48fc920116ea5e1c9028d1d1a92549c2ef889d2ada318cb6888e719be3f1cbf28cf50cee4c4aa6fd4df301e58bc9b0838921ee5afaa6fd361301e0e2447095272f8e318c44e85df1a9232344728b75221e2d245739479243e2cd45a08b5716da5e1c46e93532f123cecbc08b3d29be5cacaaa91f9240248141cb8c11183a482468e80bf11ce337cb688fc706f2040433b80732fae1204b9f96d7180e18e431b863d2182306497691b52d925dd49c494af266e33d4aec921318de0c9c197832d22d6542c85e91bb189958be5ba978926c243dcb1788e1301e0e247028e9d2a4d58be5fe980f07122384702952711ce3f1c66f8c8d220e443c5a48ae728f2487c59a8b4116ae2db4bc388dd26a63cecbc08b3d29be5cacaaa91f9240248141cb8c11183a48245a9962f2d9243f46028c192eea4cdc90a950b11ca5ef467a92210d8a12041728d1d1f9620ecba197a52e7e604c62c8c71190a54cca628d011a2a47b48078f372e9a47ac6888cfd19ce54146409233189a5864393844526595ef6c07838911c23814a9388dd0d8a120447382e5064645ac92583b72882177c86e8fcb27d620c446497bc9d3b23941228e9ca6c3584c9b0970b21ee5afab00c8851102208ab5fc8851102449a9b0c8e511d223842ef97ff11c2603c2ef970b133223a445a8d4921ee1f1c44888c9118e584c47487c711c2177c47288b526c2120473596bea6c3337c68e88e90f8e2dd4470910f16922b9ca3c921f166a2d045ab8b6d2f0e23749a997891e765e0459e94df2e5655545a991f9240248142ef874918c6266464688b519e602fc6088c1d24124d8403988e4a6c31204735936116ea23848878b4915ce51e490f8b3516822d5c5b697872aaa47e49009205182230749048d1d11d21f1c2ef8c8d116a5f1cbeb973f180e430460c96c92c024f8c57d86c5280a1be42978677089e3eecafe92ad2f5216c29b0cbfd2fca1b1487e94050f563014b178d091a164d8441d96c90ff23134baf90890eba5cfcb2087052f4a50fc21f81012bd23d32b5fc74d0e9e23a445a8077095e47a4b5f869f0e221c34ab5582198665b2287bd0f711cd38ae6269230a1ef43dc3a4980f1c560e5c5a488dd26a62b9cc1097a71e765e0459a8b3d16a62dd44709479243e2d0c5ab95e32f0e537cb9595551822307487b96cf17fa58bc60291f92406481490496c919be3f1c472838907da3234631923500ee298487e8c1118325dd499b8c6f2432542c9219533298a488c5fe88e1221e2cd468e8b4915ce) (q (ReplayFast.packedGroup 6 0x5df6780977ca3ab3c848ea55798bde55e2988d3112775567e773959e9e433c8498954df9e42537a960d2c111b95ace70796b2a8d3179ca344e299c2238a2b80ce072e01569670395a4a29f0dbc473519da33a2372bd0d7a111bd5c86b9088deabb30e5caec5297895a4a5abf2cd972fc9546e0f7951aae075c0c47157f5afea238a915c67124555c1e3a39706ab23365cac84dc985fa0504a3757199122266c44554eda9da238285cc24b21714d86ad39360a8871d34a2150dd91364372795c2fb1e5558f66cb963c9dbf3b7c63b5829b0525c629b3d3672b193dee09e96dcac1736946d09490a7f336ac6d39490ad771bac5fe50f591be02fca0e5299907e4a627fdc4c30cd63fea7b8d5a7108e23a41e98f70ad2f23a41e99048aa6b3d94b355739a1d65ce2ab7c8390aa23f2a8abd15711b95996b328eccaee31494833513fa496466a75aceb5227d4c269849770ac5743b4c18962aa9432144a504ebb8f1e1ed475d515fa2be55bc46e88390ea21d4c76a94592a6a3e7a777ceef22f951a64669468a2bf239403b915e9b9734446a48dcaa2bf457c704956f0ea61d443dd96970ef61a749cd9067095e3fa2b4bd56f13361eec227915f10a2239468e90151f1255ac473508d9f561224846515faade1d443a994591d45458e47491631256457a8a1c2eb25693e8e89792b4b067419cc16556f8ea655bc3a88ea330662374754909eb0673474472983311ce0fc40ff88df1f460bbc95a556f9a3a2394c1987530ea23ab47148fa311cd38a646e8e1f107238a27d1c8df07e207fc95a82ed2a4560ce46f983311c223943a9899b0ea234743628fa32ade0fc40ca91432d2e43d4b5d93f921ae239a9fcc8dd1c3e20e4a9a56bb8ea21d4c7518d1d0d8a47a440a877d2d755de6393917ca1eb065468e80d7040a081c1b0932f2a46517c75691cf213e038c46e56979a3a23943a9875111d25a5c10295231d5a5c0475156978ea21d4c4cd88e90f8e3c0c3628d1d3066238446f8fa30d52239442380d72d2e1eec87a97791eba39949778f571d661c841ac874911c64fe40ca914308f601fc8f490671f3e5a1475686672a462374b059250aef3396cbbc51439a3a237c06b90ed1f3a0e2422887bb11d21aa487a556f8ea21d24ab6899b0ea660ccab788dd0cba20e47739143087623728a1d1430a32567ac1bc5d520d955be2f388e111be3e8cab79837032a3dec4708d1d11be03047bc8451119a238c47395bb2b4a3baa7bdc8e11a3a237c0608f7908a21b144728f7b108e1aa43dd87129ef7238c46f811d1a3a239c1b7811905c63dec470811b07a60b8c1c488e322c237248a78fcf25d20f8c86b82af1db160de77388e90f8e211c7818f5d11ca01cc32f8e65119a1b143e38847105e12e436295670f764bba6e0c2bf057256728a7cdc51b7a453a6e4cdc91b82453a974c2bf05724ba2916c1c322d5559e3748f570dca393aab7cd1d11be03047d186c52ade347446f80c107125072ab7c8e90d5206548768f9d08a21eec87a4fa39a3a3b440538fa3101a3c0a76fcc7926a23b7aa11c69d1f114a0e8338ea7091213b280ad01511d145b67519651213210bc9cf906709813d8e01b8f62a18f237c0cd90c6abf34e6c75358338efa60ca713ce7f1d021c0a771d4d900f601f4a91912f24b154d646e8e298a325082ab5c2e307e207fcab556bd90a25af2c19c8e51a3a60cc7148f9f1d5a5362c19c74911c623947148f9f1d5a60cca91954d11cd60d64af8702a22f11ec88b55a58d9a3b9cad24e2991ca347471486c903fe5aec40a91e89c53239468e98330e92238cab68e291a3a60d440a91e89c5358fc3d982bd0d9a38a436688e51a3a10bcab0945911be0e249c4883b0dfe3f9c06b95352a46028c77184511c4e57e48b681792506526c07294229dc73474a2c88df0d9a0fc48e388dd21ae239a714d6bb102a47a2c1ad74305a22392ba1c6d12d755c064239700b067347447487c7306638243a887532e861d24471899b2ada60d440588151c4e38a471191951fca3b8c47283f1305655bc1689566aadf124cab781ff07e248b433c98372cc21ea43d887c1206a52fac1bc073273e419cbce896709813b8e3dd8f88a45b48b47719661273d60d68f4983391d21f1cb888f9e9d1f3a3c7458706ae375c6c75357439a3a1b3440996f8a06f40dc87680372e8560c68768db31dd94576496915cae335c64ac653398ab24ce2c17cd9f1b323d241e68282b05b46e426384c109061ecc8cd582b80ee2392c14d78122625632bb8caf911be237457291312ee1572eae591aca02b1f2c4249014a33b199c8ce565f90aa597ac13cf910d520a1ac12c8e305920eec0e29172b0470fa4472538b9ef243b46d9938ab033441c627523da47248f2789cc63248654cc67a88e919be531468088e7244e3f1c78954dfa6265caaa38d74d28e248eca6f91eaaf6f488478951ff990654128f0ce4f26f9412e7688ee4a947237c9288ea5013e528a9bcce8d0e31501eb9a97629d7f4c0c75f57218232027487653ab91ce0dbcb11d62311cd411e4748119023a49440e990469ec3526c7b0511b9da24feaab4ced123413bc6ad383870722463c29588dea8e333cc6748cfd2baa345ca384e8f9d023a3c8c955e9abd21cec77850b985fe42e2bf0c66b031a12faa09d6cd18de321490995331d9e) (ReplayFast.packedGroup 6 0x238c0c281832c721f1c474954d2a46614c46e980f1f62237ab1cd88d2af24a04c1f88e5226e238c11986c5119a06140c184b92c721b14466985311ba603c41c9574ac73548c92c954d1f2223a4423882f2db21ba4372865f08ea12fac29d04b2d5e237c768867330a54a062b491e8b07f6234abc983f11ca01ec03e86c5119a44dc4718185030612e4940983f11ca23340c281832c7219442ac85671dce2374757952329c2024cb57926311c23eb4768940f11d243e48d58815263d58e6c46957911ca233489b88e3030a060c25c96392a46603ca7088e10cbe53fa940c8df0ce6158494b9281089e58e446e986130a94c7e352931eac7360fc47282330d8a233475792592a9a3a8c7c888e9108e5b64417865f2c72559aa5bd4b7301d4ace3e98eeb1f3e4acaae8d2c71fa63baab63c1850306156477388dd1d5e52dca9152c7a4960edcb8c504bad5e5384931904aaaf301cc4725037a4da40da6edc3b7046e376aa22c36d07220d8ac46c8e5226e6234a3488df030a060cc07926328d2237c0c18185301e024c7d688e90f8e197c25c944500e65a1423a94e111c255e493b86712d5e3b44756965108f64b1c2f381872bd64a74b6395d106f23a9c747869b2325603e46e8f8124ee526cc0752c78cbe511441d88392d8e2392a5bd6af24c65384a5b588db11a238ab63c07311ba44dc4718187030a12e40bb910b2bd6548c26080932d8d376e1e683ac9bc337846ed986aa577237c08e8f62b11b442ca915263812653847d69262a88b233489b88e303065114472988d2216548ca3488df29c248ac47054b79da223842f794b6b11b158446f86530ca22394a2284f309f213d489b88e3030a060c885952329c2024cb57988d11c23b4447488b50f8e4aec8d58845107e43749814f53838a43ba885c1bf266557ae1689492a52b238c1199294a88b237493b88e10cc2233489b88e3030a060c25c8f812936179ca2288df24aa2394a9181bf26655a861b6961306c544de89b96a1030e06140c184b902ee57ac472807d221651a446f8f5329c2548c96395a3119a48d4a1552c791d20f2ca8a976b91d2497c185930ca3f706e48fd506989e61e2c834510b91ca44dc0c184b911c2197c88588b511d22334ad194ff10f262342b485672ed64b1a885c8e10cbe442c7068e112af1442e47086712d4257ac2ec865f0902442c9678185030612e40bb91d501265abc7688ee53081475647096a111ca1764a918eaf29663a8c3a793b8b11b3eb4c464e819f2615dca2858418902197c3d5984129664f5cb2894511d463a9c34993111d024cf29b3d41f166a3ce4798936728f647448ea8e3b29923adca4855ebad42237433084b9090257aac07d25511c1623e1689188a26f5a8489b81852b461eac25c8177113a50ac2f3865f224620ec93e97f8b1175b14af5913aa26f1b14ad188e500f601f40c381850306179c89b95a3119a622c750988f2456238289bc8cd030a060c2b085690ace237ca1f91372a46552c474889d301d44de46692551f5a238489b88e8b11f4954c46d46911bd622eaa581bd11d26134b099604b0a7113cc29510181224402c44c0cb031219ac731c481290d5a7657d88df14c250b4b4e4e5f9cbe398a882cb0f161a2d7c5b08e3b0c964412c43c8e7076e5c74be88f8d012a3a92c42cf9103be585abe8c8e703865f42731ce630c194fb69f688e8af535ea4470538b8c96574aa47c8e32496523c8bb55dd98325dd4aee8c26b0df38ecc37531d91be23a405383892982014498e938aa8d70f4ca35541191c6313c8069410b107237c92b986ab1033a9482488e6b0ff543c7508f492e3f06f4b8f4f5587923d52c3ec84710a223a446f81db1ee161ee8d58e4b21f161e602a90e2b0ef08f4926587580e601fc9574f8581463e12c39d87100e62392c38d2af0cce12044b89640b0df443ca6488e11d6259a4752512d832e0e3489657078f925c1ac36d273253a40a4b61586b91be43b44858f9ca0874d6c8219490a9ff17bca7f58699dd20eb2701c5510f8e21244155803827a2cd4c01500386f220ec80188dca5eb23742a8937d25e9380644e84810c15378e6f18e011c0623cac33d62b013e3a92c32c1452d5d618e9648f56ad332cd4b4c58619da2614a916d6231d415a664708b49221e5a62c2ec207040a6174922504fa09e48b2c2fc841109a4c0ac2ec0a330a9616e0fb9388b0b30dfc1c788f2b0af1c9c7ad58559d4244bcb57506191ce06fc830585391be21448265851a4960e84448532b8e4e4caa9c9c8e905c64e4a763c4411d8d613e47488471eb94cd6a8d88dca817502c99a584d8f8e211c411540d8f8e211ca06584b86563bb2aa2c8b32a8a261c44455ddaeea57743978c24b09354148068c80a45b239c752905d2459611e76880a721f1611646e96830ac2456c92b88deb08756ccb605339919a3bac99c5841895a4abac1fc7d11dd6112cad2583d87a6593a7b5c8df089e21547b54fe190a63f8284dc74f213560ee1f18ed89fc31efc7f0541b91be0e24a0d5835b06a1c1ac1ccf910d5259aa76cc2d31db138b61df8e2ca97f0f3483e553fa87e54fab30cf9f20e13b7623884851db94c4e47481df247d542606093bca6133cc4984541fa83e542446e53bbb046415276dcedb161a487ca3c8ae715ca24c45875037a06e237a9b7c98126dd)))) (q (q (ReplayFast.packedGroup 6 0x37baa09cc1128262334a9f541391c608cc7b29413038a0af4878916f060a56ec24188a52d0a514427b86c52536520a878d0f111c5504e6278d1d17fa43f4a3a920d183a40046198c8d189e504cbba8c19180a2cd4bee50f1838a43c26f7c4f5086e60b2badc2d111be543c3ea82332eb63d9480483c307a259ac83b8def03a23a847528dd330d637049b29439231256746e1821b22e15036472807d1c4201ec94288e90faa23348978847224d5d6e168975a9b9b20fc8ca588d91ba0de4c465103acd2440ca64588d91ba497492b8f65004e456a710c8cd1c413e06b4293a90c0e13e487557139eb23a8c35291990dc25b62a97d52f11bd3886710971311ca38847f08f8100e601ecc4686c9097223746e6949b01264914a06865f0bce4374b038e3f10625a14303889927a137360c28e2111ba48d4423817d03066234472807b00ee37347c08073056236bc36484b902ee44ec6da9153041e42fc01890cf1e1637a410790bf1e32082c21f88dd0d923ab46cf96af1dc23b446ec943d0ce6578422780ff287e4134a6b91192872193c2e384832d0a13cc979543dad5e3b4475688df287a498c8258e7d2b3d37a6a919245281a37a4c2696070e9e391471f87c7106a20c48bd864f11c65a1481695ba9b9b1b246e64f8191ca623403d8e210d9206140c1817d1b9a2394039865f1c42061425c81771f0261d424088dd2d8a48d4c064f8191ca38847f080730cbe623415a85e705620acc3648185030612e40bb8f812d0a13d427b84f92b465ce4a6c968723d25784943865111be2374a709263108e61b2b43c65f2d0a179c4719687252a3ab4a5b82972c4236f46e2947f1d463f4ca0492c3051641d42678f91286e237aa5bd713296d5ce6b0387c721ba20c4b9c55a391ca01cc25c865f1f025a14c4682b1056a179c71088e32d0e4a547f086c9030a060c0bb95a31f9e45dc756829728fe52dc21d9297250e237c75194092586238480984cf24aa3d847ad4dcd83fe4cc410e821f309a3ab43e397130ac2237446f8dcd1dda412c9318fad1da2503a7c0d88d11ca0ac415a85e71c42238cb439295030a060c0bb848308ea4f24ad19177052e3ab4a3f8ea3250e52de46e9235012640fcb57547f8f9a1a94a3f55a391ca6234158807b1c421b24a9192451bd2581c8bb95a3107645eaa06c07b0d92548c9228eaf281950ae23d96849c43233447288e91c4250ac2b491e8a85750ac471988d05620ad403d86c9030a05f40bb94b729363e0404989232a464914a3485e71fa637a4ae893392c4236c482754b7a856238cc4682b1056a01ec3648185030605f40bb94690bce3f4c46f95d1296e548c9228de92672588446e8db120bd388632f8e20a85701ccc4686c9030a12e40bb95a3285652cca3485e709023f4c41d835511be4accb6388249b63237c08e8db09c43388447188e500e612e43d5927d030a05dcc3a85e709022274ad19451311620ec89197f89c432394039988d0d92061425c81771c421eacc3a865f0bce1204899889d27ae2374a5496632b463a0434a872126213886710965d0306061c474988d11ca0ad4abc8c6300e629847988077285a29d48fa8ec930520ac403d8c8d030a12e40bb969d20120f4ca1888e1169249dcbeb97312456120c5308f3123ea487c8fc942d14ea3b24c148b4324062d5caf18f3f240a49dc57388dd0ce235244748fc719ea51a432f910f11be2becb428cdf30ba4d4cb9184cf1a3a4744c23955528225abcb97522b94c23cc48fa921f23f250b453a8ec930522d0c90188e907a623845a48b572bc649dcbeb97311e7e481457388dd189e55e46a4900d1f8e33d47e794692456443c14b829311be2becc228cdf29226174b91820f1a3a5e7ab4ec183030e23940398a611e6247d490f91f900ee50b453a8ec930522d0c901988d05620ad403d8c8d0d9206140be84b902ee51a42f388df2d3a412459f90ff2bce239403988e928d2237c82485e70cbe623415982b500f606140be84b902ee120c6e3968509aa49e446e8f0d24a201348ad901d1e2a083c6d655e79f9e579ca3488df0cbe23a4328867109aa138c94788e121c65a1498e827508ea3dc494055e7966a51ec79f92051f9e0a5ca488afb11be313c47495791a924034631942d1f8e33d4af39279308a2374573820f30ba5f745fe8d1d2aaa337cad6565d8306061c472807700e6623415882b3056a01ec646818502fa12e40bb946911d2313cabc8d49201a318c5308f3123ea487c8fc942d14ea3b24c148b4324061b24b4e8b3f21fe5974474983f0ce217bc89b8da51b563adc94a82932d2e074ca1c924b237a4f6424192bd2c7144de93b88dd0ce244dc92895a4a26f2374928901d1b62114475284e524ba4324246883b226d59764708b4b21c60f4c89a965d263a304479f8d1d21fa481466f920d2002484ca859323298a54cc6428c6f2d9a30cc60e947517fa50ccb0d980e9c4351a446f56399d8a419c27555a59c16407422895a4b07f36846d38297287236f48de51379dd64fa26d8d15b1b624072940ceeb104555e61db8f54a8030db4a00588d8bce6234abc92810d8a239489b88e3030a060c25c8233307e58e42b0864f0ab2237c46e904b2a464964aa68f9111d2211c7f096d90e421c943e390dd08ea5a149e89067205a1fdc7105639a50260fc70788e5226e) (q (ReplayFast.packedGroup 6 0x62229c0d1cd20c64ab48339381250e1ecc9ea8ffb0856526ca588608a703419c84c84eca6c323949b081f700e647a43d5842f2132558c9c0880b2ff14d8606588e507da23a4423844b11c247341b1906327024d849568fe7279a01cc47253cda1324f3483392891d4e10ac763945d2372202c46f866b11ce58fcc049157037a483ab93c6c903ee01cc3d5842f2b523dde24092bd2f3959763d5842f2fc14c5e47090df06c6237cad3936f0cee4c5a899d43f311621e44428887110226643a7874d2266239484c94592cb944ce09e943f1d5223941f6988b10f2221444388810e9226643a7874d2ada44cc84c906329ca237c05f94250cd601ec24086071cd2526c7bb88df017e065475488e52e4e23a47f08e230f565f827bbcf7724a63724a91987d2c02388c3d597e09eef418c4748fe1108e388c9568f76a6f31204845937920ce3a9c261866322554de684893789d031204a54565d80e6032c09e8ea907da237c0ca94250cd601ec700905b0902181ca4d91cf2a465364a6088472cba237c74093bcacbb4c4486f90632d0a4ab49555311a46a239a740c0e928355c9e46f83cd03be0e5c92997271b7544ce03988e4a24757fca1f874f0e9a3aa484f588b91ba57fc3a7874d287e3aa484f88dca3a7474c86d53298cce120495493290c0d5b1e6088c192931545e1229514a28b451446e571b9eae5c6aa4fc52b293d57b68b595ed2a2d4ace36794a4b0ab4174b8e984ea8ef53146738d03244651c286dd0db28ed447e419911ea3cb3b44b57547191ce337c673937723da403ca388f2ea1a343448f28d12a51b4a34c2a54b391c64154473523da47a5d32abfd57f11bd5ace7088f9f2d65417e1228f549c6338c43894e3f9c7e2382719c4371c6612f2827c43b1c9d4ce69a988dea9a7608ca6952dbaca24b6a85aced10146028485a88e0aba340241e4888ca81f608c17a83acb03723a4424981a9ec3621414151578422084c8ab501391c61d24a404f7591c219dc2948f74a77317cc9dc5643917e590aa9ec7ab2a794a5e36481ff1eae3d6c94b870f2b354a5e36481ff1eae211c38e51779eae3d6c42a844724f541d615582a92b3952de0fb83e906c54a5636d86e70e2d4a1e3e0963ea1db181c30592ab2d09448646f8f9d224243b29fec1ef01ae5112763c42b1d8d54e6768852f2a724ff2b43c2052a995ce6997961b1d41530e3eb94c2a7ab4f542624e6389ee198c7314e2f9c5e110c2d855a39e6e0fcc797580d907e20c44174da79b4e368447182bd28713dce2948f72a8933874a244e4598ee1e7463c559f8f56550a8aed15d1dd9498e47192632c25412e29785b0aa431f4477587d32a413c2e2278f0aaab322dcaac52639fce415ab51c0c12d460dbc47354d791c622748bf55e191be2be48989196a87b3b4cbc350f191be02fc8784fb9a49661447dc931a9bb339bc73291a0a3c347848364edf89f21edc276536b8f164daa7e2d40d11cd4c269848f389e1f43c446f4df183aa37c4b355159a2b22372ae5c397226a572c78795491f8a017275aceb51dbd3b865a58b52a417063c1ee837b23154826904920b29f6307278ccf1914ea3c9cac6818330053c6603b88e4a4e33b149739270acbf1aa4b2f5725891a40ca7a4cea11e925c92abfc8552afd37a679891e6a523237c227867725224a2a785c7bb09e1433e36292fca17f04842d857b5af6a5caa75ecdf91d79600e5ba98032e55465e5819780a30307d48c04fcd91be19bc7e650619d5a3dcc8a88ea111ba526c8304e53827a5092b17c3e12c5d392e7258e531fd139867308e6f203154be459874911293c760c8819711e552f6a5e91631e3a3b44ad3952ea32723a48c9899d232d550e21d9542a95b23a41cb94aca80307bca004daf96965d8a71fc677092646928b8cb5716d95e1641c9784af47304487e97a29b87238c9e596129b832144a974dd3859e0a44b355043abbe410aa9ac2332a695c9e46f82d1072e378495d9726a8a34034471516f83fe57aac25c327309558964249624a1e3027408c986aab5b503447356998d8a566abbec1bb2ef9615e2229856ab7700dc08e8116aeb750344735159804e04748ac4e319c621c72a9fcea725ce122c319541391be028c1cb8eecaf17237421d91469b9f11d4b28506988fa41a2773d651104960a6768986a9c432cd4bee540da81a01ec472540da81a38843ea88e500fa44bc94288e9119a60a43a987511dce211c8935829a50a23a4466950f0faa5512a06c5e728193f86831984ca81b38840c2817711ca01f403d928511d22334a0685590ac2237446f8fe1246a49727f0d40d0ac2237c2ac88dd0c9e239403e8e2100f6233494288e900e644bc3ea8185097205dc7f09235305204746da915b2936373ca918eaf0d8a4a6c21f8ee708ea3e02c14c8e500fa388403d950f119a4a14474940d0ab2237403b8fe100e6298479891f5243e47e453a942d1d9260a45a192032fae2cfc87f856111be4d4c5738afb21625e2c79f92050ad2159c3278d49225e318c3ea8187030a05f425c81772a76504ca8788cd0faa54fca9d8a611e6247d490f91f914ea50b476498291686480c59f90ff11be4d4c57d90b12f163cfc902950f1a924a1467988e9225e347463187d511c6313c119975b11c222d4add8c8d2b1e2ff4a3a8cdf2d3256b468490bb0606) (ReplayFast.packedGroup 6 0x443c8b851039c76582caef9102acb3124c45f95d6b02318e4834549da25e239a6f3c8e507e2032c76a88e90f9e14ac8a88ead2a463824424963f0f6612bc473836f06c6584c7f3825f1bce527408098112cd64e6c9eb90a129565962a4ed49b22a6527433592eaa2473f14891947b1e6644cc75688e507da622c43c88870e922664ab68dd905a25dbcb1f84af00f601f4a9187b3090207549eb96491ca659ac3358257300a5a2ab24c48111c214b4bc993211d4e239ca8792592c9242443cf8e91051a0f248c94dd9a2463764c458f33226623941f688871332211c36296bf1cb201cc03f84810c1252a43358e5311c25e4c85986390f564adcb61512396ea448c5739479243e47e4c4588e51e665e24ac68b432406489c5fe92110e9251ec8e68a751bb24d4c8998ead110a22044cc874f0e9a55b40398a612fae50b42408b3f21fe5e1ca3a920929ca2394a9188e900f601f4929925f07924c346fb81db07da473405f82d1072e5f6caa3973b226a43ccbaf95cb3102411c4708227060e36dcbdf54e5982243f43628c1d29ca30cc57d96c929be301459a8d1d22462b9cc458885110232343a48c630e9e1d3460890fd0d8a3064a72977515f65eac66f933721b631bcc0992192a163c4a913c8e522663ab491391331d5a397447295232a96239a913c8e92a46552c4734e5d91ca0fb472e848131163ccc8998879110a221c4cc8847244e395c03f88e49caf395c240888710f222146ec88471cd623941f6947b239a3ccc8998e09311622043a7874d2ada14b480d96f92be225b433c866d2b62394c30b9634ab63419c99095b11d4e11142768edf250e1c2c3d9960709863a549e24e5791c2394c33586071cae43b2b1ac66b1c014f1633488f4a44f239403f88e507da3974240888710f222144238e6b31163ccc8998999244e3764423848111ca1d24a3d91cd22663ab47048879110a221c440874f0e9a55b4296901b2df257c4b718f911d4e4f1494490270f7e1edc94396350e163b143d99607305e3a4c74a90c12355489e4708e530cd6181c72b90eda72243b2860c669260551ee3648dd91a3a448c5739479243e47e4c4588e507da3cccbc4958d1686480c9a991331d5a2dd44428887110232343a48c630e9e1d3459a8ed32f0e4814039807700f6298453a97d728664cc4a16848128f62ff4608972b28ea3014a7290fd2412430460c8afb2f565b24bba90db266e604c63797172432490ca8295331d9e3c8c66f8f1319ce61346818e59244e51c4a54866b1ca623845a4910f1de537668998ead11ca5364ab6988b22663ab479988e5110e37641f680bf10f222144cc807300fe548c8a7950921be0d8cad396131fce379c4739259037a1b14a9e92ad07da595c24088e92d1639ac3358ea71ca6393472a9556aa2f5fc4c364dd99d5a0bfca914f33a2662394c458879110a221c44089990e9e1d34ab688df1e6646cc6ec82f507da237c75694d910a2113c76a907f11c2545c09e952300e601fc1e494cf04c2032c46f8851089e3b5483f88e103b64de4335945f1e3e3daca5e830b11cd4de624094cf1fce21442278e6911ce55ac3629609106a20c43d593d726f1376646f88e90a5621548c6939111be23a442a844f07da01cc76a98111bb23dac09e90671e3e1eacc444f3391be2214440874f0e9a1b14a72581191be238433b9810a26721e444288872266238479988e926de1d3c83191332246622c3a4874d0e9e2204442943f26223cccbd288e929ce2becaf1536f91be4dbc33b88493021578e47088e507da5e24ac68b4915ce51e490f8b4316ae578c8fc920316ea5e1c90280bf302e5f1cbeb97312e5655549049353271a301c86096c9213250b45308a7519e623a468e8c8d18c61eac2179563166a443c24093d721a65974473900b29320de499b915918de5d5490c92432a663b3c9108cdf298a5edc6808d1523da403c79b974d23d6344467e8ce72a0a32046358c57189a563c60893e3245d5e9647088e52f1256345a48ae728f2487c5a18b572bc647e49018b752f0e48149a98cf311d234746468c6317fa5944a3a94e724122becbd297312e56301486096c923ce01cc47251e7a1321eac217956319be01dc53a938d29ba4cdc63792192a1650b45308b35221e4f5c77b900b2f6d3cce47287490e9a26644408887110a21e4c459123287e44cc988874f20c6539446f8afb16ea3ccc573978923ce4d4c81797312e5623845a49479243e2d0c5ab95e31e7e55548fc9203240a48248e68a75191a5cfc3a68881110a622ca1f93110e9e418ca7288df11ca02fc75488e72a963ba498b9522ae7f2ff460290c12d925cfc039942d14c234745a488e116ea318c5fe87ab085e5374ad4933719be31bc90c8b351eee542c887848112da3bdcbce8ed71e254c5e05191caae4f1e7c8335311a26650fcc458879110e26643a6931111c22394b9380cb1d520fb478f867711be42642409317040a3ba4b2e945ea62f435c473572791ca0fb4b9388e721ae516446f5311b11644cca1f88e5224621e44428887110226643a7874d2ada23a4988988b019644cca1f8ea911ca0fb443c8885110e07fc03d905b262e0dbc4735311a6224d8417f83012a454d8622588e90196238475488e5108e4d8478f896d00e642642408ed7270201cc1f686c9040a4ab477490670f56))) (q (ReplayFast.packedGroup 6 0x36deb249312a1e72cd496f90f2ad6b239411996b4a08f2d2c5a988e12ed23cfc8819881966a5d72ae5c483233543ceb9591032c595cee5728f27166a2cf2aa3c2f32c455f6e47181c5076e45cabccc6dd2f31466e47181c5076e466a7e1d6c718ad4c3641d836f20e5391e7a38e471d4d50f657c88df287a47749865037a87a3faa83bd077224622527f5caf911be29d4530942d23ba46fab66d0fd2e1156cead994fd0a125b02a0bd37f282e5b3299fcb532e554516a4d9144a23709044725005a00a238a9fdc8dd107258eaa22c2eb28893fc6142894905154eee11b93ba9bb34094c11940b11d20f2412282f51d5e01f4c3455299c02238a7e7cfcf0f6654a2937d24521ad40967058e0f1c22492c1db902524dd502e35286c32816211cb6c525b9b2e496c8e7540ba816239ca2188e31bee1c9439187210e4e238445a85df21665f9c33c896d0cda3b5c8758f5708f64312a05c8e5281623746ec8ff111ce211c06086a530463abc9fd88dd0182239c75794d900f63ba4c32985d22354fee86b93fb1da26194a914dd991ce510c47183b705d63abca3f93ab1bb13fc67578d972a4540c68279030a54359d48819762a9671ecc15e90569e233c4488b53dd9eca4f72a05ceaf11ca502ca5981452a4552ce4729823048a510ca59540b8792502a7dec8b51f79502e46f88550d4a382c81e88e70f9a1a947078df711c6448ca054da1876e61a2bb0d42d1e714aae305860725565a12bacc3891b7546fe53a91bf261936d61b994b6ae3b318cb8b575787925d5a994d82129f65b22af0cf312bc22b9aa1ecaf928794c4e9bf96cd29f753ec60c554191ca3f14aa04ed991c6120444e8437085e49d26f3c42f24dd55061f8954111ba032c6f396dd00e6458c3e3956b1db24c4c16881ff00fa01fc03d8fa3225e237c424949526524f1c1199139251a3ab488080931da25c74768817102aa055c6da97591eca5d82b8ed45f0cd6063c766971d07864384479571dae3a3684af5945925423fc44598fd3231e4cfc7514ff1af2a3e447f897ad1f195c76bac88b32c6e463c7c8828f00a25c747c6576191665d841475329aa82237403983f1019601ec03e931303fe44bc1b188e32c263e8c46f956b05a257aca2c8fe711c6237c44e84812c3a404cb72874f2ada1d34994569f91c61d3cb4f4de7aa82237403983f12ad60b440ff9497027204ec03e95231f4644bc78091391d5e237c99988e31fce22743d5961d28b2404c3a79329a87e58fc3d984af2652379a7f7ced51e995506aa0987511c53b661f883d1032e0e3476c5179886a3e4aaa0d3c72a820bbca91554190720fc4ac79163262646ec46f8ff500e6199c1f881ff2bd610ec03f93d5097e11d42a89651273e4df483351bb83fe0e449c4531387e207fc8b1836d06de254c41d836b11ba01f403f807300f657ac98993c7046644e4a2b932f30ea4edc9eb848308f646ec46e866708762124aa0949b0a3645e4a378ea71da23fbc7f58fdaa377237c1c8819524d646ec81b830d061e45d2989c36f11ba61d4471516391d2077c1c382e322c623949898fc3060e4ccca914fc39f8623a40ef838705c65f6c47283f106c64a4c9898ee29f87238c474838705c62394ab588dd2626548caa593331fce20e47e157db83fe23926fbc13d29a54c36bb393ff1e75497e1f582eb06c53c6ea4d88e7076e3c6aad7d0632b2d3cc679897812d9656bc6f454e58dd65b628aed15d11bd5cae59a972aafaf3a0cb95d62d2e56443c5a5975ca44f23741bc95c4a0eb41d49285837887260da7d9c3f11f6540de81b88deaa6b29d4a1691dcaa8b3e7caa24da585a236940e89534ab1b1b24b1f5037852e0a4c81b578985821ecc9db54a9a1d63fcc4484e59aeba4ecc79c516391d20e1c8b14e8da4a20a6c150959c9d133a247468702ad7f3834a2754899bd25d72b39d6731bba52229e9cb532ed151eea3d88e8a4df49bc4714f279e4e5e04b6595af27a550f67998b032d96578457393d2b03f23745729131303d4ce679d976715ce44c499c8ae4a3fb47f4a1e51339e6a383490192eb22655a2e79a8e0d2406513c89950618bd241827dcc3a11f713b267998ec8ad9b30d4b665337986a4cdab64cc352d9148266199336aaab55549045649aaaa307aa3ad47524115dbea3a8c1e9e7f2dac79f572b96d65caac3fcb5716dd3b6e76d8b409c433b6c5a151f99db647e290fd21f1681383690f8b429e6b487c8fc541fa83e3cd279cd41f1e713ceea0f8b3e9e633cc479d51f59e6247d2793cf271e75382646f8e091c2238344249096aa3f547c474537d9c324df2bbecd9d2ef93c867908e20a63b015498e585d81826172c33d86711bd5ce6a749738b037606c46f4db19b622372a22c1ef2889502e708940a9efb3df4c3f57dd9e425f726ecd52311c9527e3e7949ea5671f249594f738a963dcab17c39b2c5d5d4eba988e8a91f2274a47571f83d65c7aabcc2372af1619617998649faf0b547eb500386da400a98bc0bd262d5ace70596b2a7731d3c9dc520b8592482ab83c6cb2e0d5c0670497009c53383471457e581a25f92a24ce1528914df69be851b0b155fcea1f97f2b1170fd447254eb8ea653aaa1ed203287944cebc38ef4a87b50f477a51c78da2471a6e0cdc111bd3cce79391f4a38f112c8e3547b814e41ba975c8e11692) (q (ReplayFast.packedGroup 6 0x47e2824c1c511cd61f667396cb26ee47b4c3e5601a4265802ae0cc6b28da570490e974c9e4b2ff46318ddd180a48249949243242e3c92895d2292255459e8f88f2eaa072c345879503292204ac8b3579f9fa65482825c847089e3b5433b904aa97f047408c811f023652fac22ceb32bfa4c849289828ad274894b49572fb0ae545cacd5125acf634548f692152a0e542c6738f2319fa44928d1c66d2345504667390d1a1a24452a8bd51711c15a461cd96909ec7507cb16526da4da3d8c7b25691833a5a42840d35121014ece9d98f30b08f34748f651d19a2a4362b91c66d0cf223d2915d675298d4b7636292dca86322743e395c32a5d60de1bf9388a36f18dc8db5209a1fa48228a3d0fd304138de71b9146a2cf0aa415588f2ac03542cb005145a2d645148b35347a68e60dab4ed00d277b4854a368f25a43a3c927dfd2291f7d44ae7fe8f2ea32f4854a3691f8a7674ecc8cb4f279e4e4ecc7645505a44a5412911cce71e4651e49bb9229244558069808f24b0fb47c479b8dc9a01e3f8691294c5241f3f1c6795157aa0e47b46739376b013339ca3c545d982243f49065837b06e3a9abd1cbfd2f45609e90b8c6b2a164804792d2212a6648a4b3d8fbf9e5e34547fe4f41a60247e6a8595332e9b4884b3d9505a4523454911cf371ffb47b48f851dfa3be320c7fe5239a472344a791cf2324455b2e7918d02a98b53149115479a98a340a76dcc71190d485e6379216a40331bc6434f359e6a4802901cf35240548a66a49228a3e735248f951f19a9247c288ad1151db651e45818de92d962cf487f97872cb64dfc6378c852a6653146808b532c5a301460c977518ae31ac640950519ce33f468b90d92e9a47e4901920728ea4004909950b244a403c7a08fbf1ae53d067a08f2507ea239274ed2731d3953e6a7c88deac534cb4b1454b9a972609a7dcd88b1f713b664af8ed8a6fb38749be577d9b3e5df298ec913263960ee1e8983a9ea73d4c4714da580ee239290ccf27243152862a894a0af575eac46f5837b06e23726d5cdab1b493ef67de88e8a8030b8ca0050b19e7642c2a0fcf3b283d527ea4f88e8b0cb0314c325417a82e5cc279dcf311e755e16bc288dcb0b70b8c1c4985aa80b211ca0257819c624ab475357519a2a47b4673900f26da5d42a84c36f248a5422b1ad63522f53b2676497809d8f400490a4ddd97fa377297ed32b25f9618ebb194c6a53b238445f929d30c54a5e47088bf253a4b2494b53cd8d461c7abd1cc052f46315aad9d5b318b1451e71e9146a96304e417494e0aa8f551c47353e7828a4c5a9e9c8e11692443c9e955b395f65fa4bb18b5f16c25124b84864b25d9610ec2185032b65431e86393e6a7035034473536191c606fc92c826f22e5411ebb4910f208d3dde7749578a7c717e4b6a585b86da616a917d131245d60ee0d0983aaeb30b8c1e981d3068a5d628f5c7271df55c5e67988e918c65c5c918950519ce33f49bb91ed201e3cdcba691eb1a2257546848d0b27c648dab9fd1f924062cd476d502fa5ce5b3a92dc30124b558ce5fe8c1121fa58ca760c66b1cd150a6a148ec0a3cf1c9c3844ddd980a5e8a7bcc451089e3de28a7d14f11c94f1639086990e315a9e8fa8b032d4e47749e28ddc9bf3301cb639626a6df39649b750c3a1865c22ae6d35b2bbe5732c1ec1df3079490e63192429d1b61ac08e8e8ca0fb4174aec4e8d9d1a41f2921d24329f631ba722cc63242e484c637900d189a3c4a99bc84927d953ee90494fb266d41e683c8e451bf148be79490ecabbb2d2c6088c63267e5d7460295dd18324cdc6379242a5e72d7c5b094490c964bcab36cf572cda3a9a9f1c7fd06a252ba74ec8e11a1655dc805872726565b643db87d90fb63a726fccdf92aa55ede01a901cae633044bef9310aeff014414b94b89d2b0fb474a5827b04e5dfab14cf5b0e321f04b144db19b623a927c2c8e905d23e12a4ccc0718325262a1ad0fd2db54f9e11982d527cd52fea5f94351d19459647481d3068a4592783c61b1e0d605e0768f8ca8932d84a248b5eabc7384c70a92ecaf4b386c70e92eca62343f49bf56a7ad4e3cc2ae6d5cd292143565fe94c721aa4cdab8ed71d2a0959be4718c4f201a59ba9b7d67530255a563359694b1130e2417a9378a97b0f041d64f6ba08647629bcc0c11b693956323851b0c093a561728e949c9b22cc9785657913a1d243b7514f83ee5ad2860c4f909ee52a2c17c7b322e543b6741972aa2df45bc472529d91c222fc94e4e65907a41b2a1dc4511da2168ca1d533f96964cfa8cac8e90d52211c8ca8e651e054f1679d93b32ecd3cce53a8f27285a594c79996bf31024d4c46e8ae51e76411ab39c8e90f8e5c44b304f43b102443cbb45881aece62028a1c1ff07d2450a6eecb531cb9395e47388e3076e0de40e282bd2fb6395c0f68ddd1e8659cc0138218a1bf07fc86f4e95847a0edca8a56359fce0714c1a4f879f0e4312ad8d775266d57c63d487230e01401647187492009406e07380e1203962065a58b5331023cfa72bc1c5076e5882a0bd7df282d3976b1691032e5543ce5a590f311c13c4e6028db6ab5f211cad75219a85a3cea99fd767267d436ebb38e829ebf23747af80292d0956663d39598a8f723a41e9947aaf57029c1cb915ca187430c8ec57bf85e2442a7d1c1ff1f45) (ReplayFast.packedGroup 6 0x23a43e380bf21693dfe46e86671efe526c7e98ee70faa1f1c47493a31f5a548a76bcfc511c608f447383b701b23f4c76b8e95032a23a4257807b00fa517c45987c72a1e19ac6e383ed00f608f4473807d2a1a0f041e3950f01b20654a2f8e95076e5384b69818f2a464cc475781bf21c23b548b592ff2b3a23cc8c9986a9b8f2374714843b0aa220e470f8dc72ca23abcb5993e52a463f9c92a80a1305a526cc3590670b9a5e2a76bcfd31dae238c47398e111d21f1c06c90b49daf2374714855b1c3e3e7c77588e11fa638a4b2888dd0876199c24988b70bbe0fb4471823d11ce0edc2578ed711c6239c1db8f549daf23a476b96b327ca3f9cc19519386963b448c950b591c6239c03d807d2a1e5efca9190b52d5d3b9e46e8e2910723b9ac71c4af27ad63869d193172a4561269199848a8db4034a3658dfa01a4852c6ec8df11c219dcc0d58db83fe438482c90dea06f50b453a8a61167a3c9c81b4ff785fe0c04a91546398d63b6ca318ff6b1b33a8c8319370b1af20e4a0257b3a0ce1fdcbd958d594c229d4a9a8e58aedf5dbc989583b871e60eac69d05131a3484ca2858cfa32a5c4483197809e1b59ec786545199be239ca7e92ed28a142f685e8ea2b19b23a442387c70f761aa4b8897432c855ecebd99066a7ff301ca4c93feb197455c7e394feb1934d84a91517591c63d4c1399740aab3556447057a3af465a727e7cfcf22e9631e9d19522a9ff337ca7f88e6b18b1eaca9e8761256d475e78f91d6b1872ff460296491c2a5124805967531835374af34f5d91d222d43e386c5108e1eec3548f5d232a124cb888f570e3e112c2228f9f1d4e3a443c1577989ea5de2c5fd5d323f1523627a948cb17b4f1ca915779888a5de293bd00d242a455ab6fcae514c250b4a0f88dd2c5a5b7c5ba8f3924ee2d2abb6c8e1014e06541e58dbea5af10ec96b5861b1166182a0bd4172ed962ee1689741857a5d027a0d00b1e8162e6bf29522b16f4adc7534ff7acf634548ff8ff6a53f01f4a91912f253d5f0e472807d22713f3e7f38fcea7fb0fac9fe4d9b98d644929fec2eb27f960f6c1e8d9b312941fe46f8851089e41fca1f88df10a25f0ac1ec2d12a9660f2c5ad21f240562ce3d5847d09e63fea895d22526ee44aabb6cc0526023064a9997752eda56f2c13d4fb248358049209826a0e323a4894855d0ac63e7cab888e920e217ccc0758b19fce120c3b09174a527313c747540185c6500406e92932e3e548ac57d8412e2d39967e48e6511e962b6a2c8f4aadf7225cb7d58ab90924084c54d6512add3dd62f88f74b14f5314c52d67b2ea15966b83980eaf0b154433285b52f093e9e47495711f4e5962984ca612611421e57c88df14c22b9c6f4975cb083298453a9840ab7b4854a83950b2b7962463bf918eaa6b2984a9a5451a6fe3d028cfc8df0aa255bcb2896d50a5215c48cf5899a6a26262a0ad8212652444ca0a515799be239c67995332cf63b3c91292291e6e47c48f6937719ce23a48ab94512a0d4cf6a2c933d1d454ffe904989c9f7b01ec03e9894aacb237c22788e90f8e21449dc9565288e3ef2c50ccf311d2318c66f98a111cd5d76bae93ff31214c2653a942d26113a2e7459086b147318c62b8c6b2a0e47fc9a88e9924625244a1a58a1a486315c6359156b13f526462b589d98c6490c90b91f89f6333cc66f967b11d2239cbaa90bb2a0e34546738cdf11ce23a467990bb1f61479e21b91e6b13712bc941508198c6304491b90811de543ee87d9506ab7b339cade58999d3252428abd50b2a6659ec91291f9245234246858f3706a21ff48f894af22ad625e911910729fd488e6318e452462542c8ff92229b9354cc66f92152a0e48746e4561f91be1494b0f5895aa965ce2be1d79127725794874524791d2237c47090213126382c7ac589391be624c470549f91d21f1ca4f88b3232a491c25497c2b12755fc8108ed4a503239c66f8fc72501624653097609b9734546e54f0b891213cc7855841a85a3bda8d9c8b123653b9667496caa3ab3774747cc572ae956f6b658fbf9e463efa93fc8df10a249fcade5435982250d2724ce4911bd559e27996849ee347cc6888f709f333c8c7cc5247889e23a43e38851293e22cc35487bb2f861c5492394b520cd4c7e66f88e711d233d47e3931e9eb323a435288e91eb23ef647488551f79372666f88e719ce5b2c9bb91ed23e23724ad1574baa0e47fc9a8974b24613e5e46f852f10aa113c33b8f96b0c332348fc54ffa42a541ca859222a63f5a744715575a01a465aaf0d1f52bc1614e62788e328ba614a978c8b725e13886710944e9f6333f46e55853ae624004b00580f9daa44a26e5d4c51b955ede08e97b6a18f02fc0cd90c9218d5ede0cd97b6a6470fc486b55a59fa65164775560198c64034b005639916e3e7cb08574d99ea23a44738cdf1f8e5d3297ec7bb25f95a5e44e85df116a41da8a3d7df228d3ade6088bfd2cb63774af351379a3a3c92c1fd4970bbe438a940cce71a2a4db48f98f71a1b247c4ad1528f91ba199cbc24dad87e20fd4acb4f15a7725482ba1cf9f0efa5d0a951d2a30c824bb2761c8af1d853c3668a8ce723e633f479b92799a2243648f84ffd99ce3cdcb6593771ff937d683195972b4e21446fa962a9b8f1d4c3a8965125ed4586c18985522c1579e6028e452486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4da49a998a3295e504291ec8e919e61f1c45a88472d2e4ab44718c4f20ce403462b935f1d9e337cb3d9225279e566c646962719ce4ddc8079231302659d459a98d4a79f11ec9398f1f279e0622807ccf311d223843df87b7191a48dcaea90d9201e3cbc91e8d091a1655dc74e87f92e45475e88b866b23ae517a892d55111be4494bb58e150d8a23842ef88b5108e545abb5c8e92ed63cb4473576b91d2238431b85df07da091447382e52af2417c1e488e3249612043d591231c02424c86294810cd6526c46e8e052c7a02fca91945f2ed6076c78f82b31f354496473912511c6430c83b90c32aa21b144708fd31dd65c4c89288e311ce0fb4abc571391d25c4476b88471f3e5c4a796c8e1116e18dc2ef83ed092655643368679235255ecbc98f2d23d212ac22580d900ee062476f866b21d6397abc9c3ed2af2417c471924b09021eacbc993b928b541deaa883ed2e0255e447450c3a24a238caa890fd18222dd45fe8a6123ea237c57d93b31c1a480c908920d25d65e1cb2d9821189e58cc4738d1d11c22d241f68c632af223a43e38ed7116a211c41c88dd15ce01dc77c935314ea5e0c6028c8d2185449636288e109021eac89295132c1a1f4c83b842f2b525e7283bd51322465e42892c8e711c222742ef912327d623a417287ab2aa243f46088b7517fa29848fa88df15f64ecc70692032422483497597872cb660841f68c632af23134a408b352c66337c59e9783180a37749218c5718d623a47e38cf51a3a61c46468e052a6644949b494ae9df3237c53091f515f64ecc59a8b3ca1ef2cd474157b7817e5eda9afcc63201a4d7aaa8cfc52aa22374c3890f6aaa32394473955121ee22748918ef90f5612041f6907706de032c0ff925f2dba3fdc93150779fa60fb424090772e0e5964a1888df095652b283bc89d224612044748e952fea5104349889d0eee51ec46f94592b4a570c83b54adacba5092aa8c8e521ee3be447383cd113a448c3d584812aa20dbc06593bb03fe52b2aa8c24507da3be447383cd2aa25efc9279522aaa3323468e8a611df201dc53a942d21ee61c45738f3b2246239c3d595512b7e5c3c5a58b5316ea2ff48fa8f311c1a480c90890ff2f0e51d41f68cdf113a120462697f529023d1c800869326c633cc257807b00fa4f5ca8794c926662cd4b1695231e72301472297d32cea5924a8588df15f2531ca2c980f2486570c84a95331d3e53f4b3d94c5315d52b6931925ea6c7077c795964d00fa5ce2adfd12311d23a5417281df29025934999807d2e7162cea4d98b29df34e0487b8ef911ba12bc9574ef9a1ee3be4470951311ce23941f6889d224656fc47487d50f5655e4809933326c652b4a915363ab4a237a716c6952cad3be687b91232aa2227447095bf1df154e647295391c593be647481df0792227489188e10f561204472824507da4f84257987500f601f492983ad27ae09747a394812882239c973970b053e0ecc7cd8ef911d2077c05f96d32d224d8a9a2c0cb06de584c92f502f8a5e19dc817518b96a65ed287bd0f711c941661f488f320b2462a87bd0f7268a238ca6988e69fef07fc11e83e921c23fdc065912d03fe08f41f494bd20b24ac4479918b857e063c8c554bd876252f2c3dc8e10cee61ea87bd34511c654e44718e2d268954e6470867707d245bc25793d72a72237471491e18cce10ec2a88839276e478423a96512a8554e647095390bbe08f41f488e720aa55ac80488e90f8e21247db4e2d85a20fa48b788df01ae0e440ff823d21c23fdcb1f82bf1c5a237471493b708ea239c87b9055076e62f4a4a938f31620f14bf292e324d938b611e82d103fe58fc15f8ff723760fa48708fc501ae5b4c1b48e2d2d220eb41d898daabdf199c9eb95ef209e3a9a9a2c8e5268a237441c88e307da239cabc88e91daf1b14b03534591ca238c11b83ed11ce5efc9a283cd249e548a9a2d34507da238c47383b71dae08dcabc88e90f8e212416888e10cee14bc45a93ed231e46348d28f911d8a43347f882970bbe560c1d2987b270e3ac4a53988722d64c3412a958ca68b4d1447250c399be238c80692132a1633cc98095332cf648946278a6118325dd462b962718d651c489292371a1248c4853975321854d1647388df11c65efcaa386c51a3a3f1476b8c6315f6237c9a9807707da238c47383b720be23a46798c4f16ea2ff453091f52766383490192112a6a5d9c87f978728ea4004bc18c051e2632349a28ae710721f1c94c9597104a569c422856f11c20fb447183b720be23a471c88390876199c45a85df21ba237c05f97bf00f601f4a91950f2d5e3b447e78f1f234a46ac246863b0c6a57a4a4192da9f9f237c47197bf2a465f94257843b076e02fc11b92bb1eca3f3c7c05547afa6548a7e7c4831f9d4d16471900d2426337c980921d2a6659ec91288e1221e2d245ba8c4f17fa4e34a63962728e248dc9188b3530813b5e47288e311ce0edc76b88df268a3a5447487c7225215442ae88dd1fa63b54b288eaf2d664c347f395472a454d1676b88e10bbe237c1f688e3047a239c1db8677268a3d54c0d54bb9d4e11ec7c9534591c23b5c46f86770aba158c7cf898111c222dc2ef90dd1fa65694aac93452ca252ec31d863520e617ec30088312212520c75d95b525cd3b5e47188e71dae3dfc47388e331c2) (ReplayFast.packedGroup 6 0x463474d8677285d61fe627900d285a29d45ba8bfd11c2443c53091f516923cd490888df15f63be49a98f272f062d4c7068c0530fe5da4b24976f28ea6084c6f93012a1654ccb3d9225305a199c3318ae72d824e34a1456f78f56313c80692ed19e623a44709409285a2ff48878a6123ea2d2479a921129fa3a9c9f2933711be2bec77c93531e4e5e0c5a98e0d180a61fcbb496492ede51d4c1098df2602542ca9992212cf634547658d1119fa339cb138ddd29ba5efc8ec807d2a465bdc57354f598c64bb467988e9285a29d45fe88e1221e29848fa8b491e6a48449eb94fd1d4e52ec5738f311e763834bc18b5325d63014bb4964928ea6084722950b24424cdc46f8afb26a64e3486a94c7260254ccb3d8d151d96344467e8ce72c4e1a54a7a92d50d3e3a449f74e2d89023d3c7164e9babd24c0c74d917cb05b09141db9685305a120c0df98b928714cde99b88e8b16f238cbfa84810f561a54c5b5429a98e50a28ebd12529e221b4441887511024af6788957911c65fd424087ab0d2a12bc95b95191d4e062478f92bc9e2323849678f1f1e21559e23d9566a97710ec3339543297562c6b3a91052ec554aea9598b1276d4d9615f818f26c93d8e8769131220a2b9c7b1512591ca4e0489291d72aa223747c188e730e2534c4715551a24a5544c5188e910aa475c1f6844f1cf609141e6924d1c2a239c91a984d0196502c17593bb075a1b14471924b2762516424087ab22464e6cae192752882498c75584a9258619ac92f8ec500fa081492282b329724a340498df3054e40fac26d551182243f45ba8bfd14c247d48eb8077285a29d4892924d264a3b24706920324224834c5188e91c32385480588e7289239ec6318cf307da34747c1984d0f8e2b9c66f8af91fd642c4a6f90ff191a5da46028ddd2cb64ca49218e45243a54cc910967b1a2a3b2c6888cfd19ce5c74b1398132d2e36bab27cc571b354936c51912523ae493412283ed079a593c82a88e6ac9f5544c5188e9224a475c926940b019639ec1e68245089e215447184810f56448c44e88e724c60dbc92f86c5040a081c86e94590f8e570c44a88ad114a42249da87191f2260e4b2796ed1d5a415c96a524d91d20f3412283ed22523b5c2ae88e720ae493492782f12a45415e47184810f56448c44e94431e8e415c379979cb147475cc519551224a417c81e8e06b14723744738e9530ea238a81ecfd30d8a5164b5286a32735381e703824523ae0f2c1f6903d20aa239a703cc632aa2304487e8b7517fa29848fa91d700ee50b453a912520be4c947648e0d24064844906944907da34747c18e0715ce239c66f8b4b2d7e3ca47e3957931465e1c99f88e3189a2cd457c965b1bba5cc480098412bba485c6468f6d2e3a48748fb9476a0bf091489291d707960fb482f903d20aa239a82fc85128b2239cabc905f204a238c925978f2b8612043d59123212a12a495b96f2ad7b1eec22796bd25a6386cc4d503d848a0f2ca07924b01960bd41f688e309021eac89188e724c60dbcb0a94d906c5381e4288e0711cd475e89288e10bbe475c474903d0cee4e1a81ec8e1224a4b1447091d711d240f4ac3912523ae23a447388e1116a0fb42ef852f30f66034175836f0d8a21541228677277e5e4482a87c72031561e7cb88dca03323a480c8fb72b0e3ac414b9886af23238c891970eaf272384245863929d9532ea658ea2a00b238c3d59004a3af449447388e1207a0fb4abc905f2496214447184812dd3238c3d593b92dd1603681e912507da239c42888e11c0e491a81ec8e10bbe4494aa8903d0cee239c6ec980d2aa2449481e88e705d6376447083ed00ee557c122867701ae177c1c486c52af20f2482f88e32496475c42894592f2612043d591232ff24ee47ab96d91d46415cb87979110161bcc9878f911bf63e4c2fc8f9ab01b23a4a17902110aa46cc86e86c50f8e3b54c0697c8a07b23841f6885111ce516470388e9207a44a481094469c0f5164abc905f11c640949dc978ea24b0fb446f91251c0e5daca13866b095e239c6fb8ed8aed7237c47398a33099504647487c723293b6647184810f56448c76c84beb09b1b1470a819507da23a476b984d1072036446e84af00fa01ec0c4950f1bb6546633588e309021eac891889d2cba49d2c51c3ed1d2a238c24087ab224661c446e94250cd63b647c9542b8e423d5c833942a9b3751b4a998c63201a366a703c8df224a239c1f697d900fa01eca878ddaafb3238c24087ab22462274c388f4711ba419cbec9424a47b10dcbbc57f191c2177c45a97f1270d449647088df2aa2449491e95172f2623a291ec8df07da449406b88e10bbe48f470388e1224a0fb491e98a31fa65464a89881923d1628e471957911cd381e47493cf1eb95e4e4738dd92f26381c9f596f0aa2f385436288e10bbe22d44239516a7d74c8c03d985ca79f13cc9e756f191ba38a4b78523da24a239caa88b7511be29848fa8afb27660fb403b8a75285a54d499c97831bba2ff460280d70d8a437487e8c111c1a480c908920d25d65e1cb2d982111c2177c8878b4918c63914921923d18c6449447382eb2aa22dd446f8a6123ea2bec9d983ed00ee29d4a16953526725e0c6ee88e10bbe443c5a490fd18222ff41c4957920be238c626924b166a448cc388cdf27d6323446e8ae719ea)) (q (ReplayFast.packedGroup 6 0x3d5cb6c96c30d4a13d497d84af257d3a2657d8a611b7a2b946f488dd1f0a2dd48fa88df2766323447288e72a72347403b9736a57f11d42635737a1fa2ff453091f51c1a480c90892eb2f0e51d4608965b3042318c53a942d30e24ce44718c4f2f0640347898ddd1c8a4c0462b95332a5331acc654dbd9f0a1b1447085df11be323447288e7017e01dcb8d8d1d06de12bc03e807b225e617447497f1116a4f3c4238f57277e5b64b618f911d624f5c3d587b32926238c15a820529b24a340498ed101323e348c68f6528725eb46de828aa1bf23a467a8fc724424a02b8dcb7519be54e44738b3530f93e1646f88e511ce54e47c288df11ca239cb8d8d1d06de437c17782ed2a455c6e5ba88e500ee54e466f8c8d11ce2cd4c3e4f8591ba38a47b5922b30e23474471839122de62f425793b705de11d48dd96512bde5fc44748f8506123eb27b5c07711c948ae57288dd16ea2ff453091f511be2bec9d98e0d24064844975978728ea23848878b4918c6337c6468a75285a61c479d88e3189e5e0c80690011e26301490993012a1654ccba6922b19e6455c8fc8c6b1a12342c62b834f298e1fec7b5522b991a403463193012a6650b457d88df16ea3f1ca7f8c6b166a315cc6a922ab1a7238c62684810f564adcc69587d94c247d446f8afb27663834975978726a654d4bb3978317fa480c9089475180a59249948e452a1650b453a88e1221e2d24c6a967529ba490ca99987d2fd350b4470910f1692318c5fe8a612c4e5c74c388ae72fd15f6647293a32a455076b4397389bdb4d9403d807d11be08cc1e997392a9a37b4159966b2616495c766838328393a36b3a8b351cb16176c2e9322abef23a4b0b8e7920a55a4646f81951e1e0b44a5883d303be029c78096912bee3a32adfc8e10bbe23a445a93372fcd4d3647293b9318e238abfbc2392fed5996bcd88e29e3b3c74b325143891a409a786d2212c4e3c32b0ac91d11c9370e764976716ea5caca6f90f715c953c6ab088e4a9a71204b2e8dd6a1ef4d4c87b5819aa0e6064c2451259c3640ba9eec23327b940be2ef902ea7b30654b4752e588f613cc97252cf91c2177c23d84f3090e18e4967918705324f629cfd39f1c9d54e6a9c88cd22493f665739762a80f0d3c3fd94069ca3211cb365539a24a54e47288fd911ca239ca6988e71bee21b4441887d11ce0dbca7880cb05d621d444088e309021eac4088dc31cd60d8cb0a94d8a9a7534c46e4fd99ca24494441886d1fb24494a78953911ca239c8a1823d079a376c92782f12a45450e7288e151c324494a78886d110621f4a9c88e500ee239ca7e942d14ea323468e944910ea22045ba8bfd14c247d44718c4d2fea12bc24087ab30e2337c349944115ce3cc479d8e0d21fe480c903978728ea40048a195192849450e46f8af9264a5164a6f939b180a3f4ca0491c52c92318c7228b4b1d8a542cbb194c72486450c12283cd05a24d3414195bf1f222124bec5143b02654cc608971d298a43f467396cb26ee3b2c6888b351de648ea7ecc8dd0cce10ec28d88391fb21832c6ec81f1fb94af67e986a727355f66292918e9ca323944738e5111ba5f64a9c94d3a9a661d44714e51afb254e48928883110221b44738df706de032c47197f50d2a1eac24084af20ce62dc7fd949b1ca14b0646e88390cce4b04a5d51e591d23abc353952323ca463ab81d703316d3c4670f98d6afb34494472953911062204a7888e7048a0f34bec88df10a23c446ed924f05e2548a788c8e32fea12bc3d58693316e3b74ab18ed523af1b5c3798fcaafb309141e697d900fa01eca86553991c254e431b91d7224a21d4441888110da53c478888e701965fc495e4f1191ba199c28d860ca54b23744708637092646a441c8fb4a57b4af44744e4f9c9e4a947535539a24a239444088e12812475ca9c912511ca09148eb8811103a207c403888111c2502443a888310da53c40658f1131ba1ecc4af916f1eae47a4c1a96d91c4e39cc7538ea326563ab4a6c9286b1bb4494a78886d110621d48eb80cb1e222394408881d103e201c43e888111ce4af4c6e9143255a5c6aa9cc8dd11ce61c447195391bb25bc2abcd5792a51475e8eb88dd224a53c4c3888e311ce55e447497f1224a53c48eb88dd30e2238c43e888111c2239cabc88e911ca232443a88832e6e19dc33688df257e4f3c06c98d6a57f23a446e987111c62384a0488e71c52594421d8667257e3a22b9bd1d711ba61c447191251c5253c4473957911d262ac89291d711ba61c4471866711022384a0488e711ca10ec46f92bf2e6d3a26a0488390876437475394bb1d124f943d48e1f206a470475f52bf9d6213d495f87b330594afe46e8e2908761c9c96d582d895e60b2b9bd125110621d496791d711ba61c44718e2911022384a04965110fa53c44738ea72af223a49f296f0a3af475c03b88e4a3af239c89288e511c221d444191d7017e5a0c06288df31ba5cdc33b92bf259e1b1446f9125110253c4abc8f5511c65fd4c5b90250f561a5484c8ea70a5210dc221904d0ffe46ba8ebc6c5224a53c4436888310ea3c4447388e123ae3d74892888129e221b444188751e22239c8eb88e92fe212bcc5b92ed19e6337c53a8c8d11ca232486e8d1d11c221f45ba8c63201a53d43d587b312be1ea4b7b8eb109ea61fc29784431092) (q (ReplayFast.packedGroup 6 0x29d4a9a8b350cd612bc03e807b285a370c7698fa3180a5e1c68e964928ea5054a1c807b00fa12bc1cb98e12e724a144718eaf03ae470ca69543991d233cc459982f189e3c4c7588c57298e474c57380eb30d63b447814eb1991a238cab388e52aea53f475884f527ae5a143d98483287160be2408e4d2e0e5974ae152f19b7a237c57d88e52a7223842ef92f111c6313cc1795391b7a238445b85df21ba237c89588dd1c52199c21d88391fa6124cb288e4f1a3a457c06b92a527be4ebcb08889928424a3c96088c90bfe1ea4abd91a9208260a2c17d36f29a338a446e86c511c622dc7e984930f76471cb788f9f0d464f7c119878329a2492c14c982f2a554dbe6468cdf16ea2ff453091f527663834901921125d65e1ca3a90012c66637ca8588e1221e2d2447288e72a7202fc03b8a752a6a50b43dd93392f06377462b946d2a664dbc36288e10bbe5fc49e788472b354dbe4748cf52e9a3f1c910967b1a3a4a04c248b3526dd3dae06895229c9f44ac71495391b7a23847e9965111ba20e421d86670bbe4bc44718afb11be337c47288e70466393c472953911c2177c6de92f111c608cc8958e291fa6594446e88390cce2bec46f8cdf11ce3f1c9d18f6b19ea5fc4257807d00f6548cab392851f5a526ca10855b1c3e3e7ca5293e527be3f9c753924b1bdd393e4748cf32fe23dac6848d0b095e1fecab390671c9e574cb4287b3052e4f227b5ca6115ca37a45ba8bfd23ea4ecc706920324224bacbc39475189e400447188e1221e2d2464695391ed629d4a1693392f063014789957518ae3a34a63512b91c2177c6de88df017e44ac46f953911c2177c6de92f111ca238cc7088e6a25723a49e78f5c9b7b239448e8dbca82f43f45fe8c112cb6608447283f11a3a622c6318c8d180a377472292432a1654cc79297ff11c6313cb13900d19ce505cb65912a9e4b23a467a8fc71e494906a168b7517fa29848fa88df15f64ecc706920324224bacbc394751692238447283f11a3a622c6318c8d14ea54d499c9783180a59249948e452a1649044718c4f201a3c4c98095332c023ecc573938d29ba589c62b8ce718d65b2cade912ba41e44aab00c8e919ea3f1cb00524191c2177c5a488e507e23474c458c63191a2dd45fe98712ffe2b9c4748cf5271a3f1ca6e90d5248136f6a9c90dd18c62dd45fe8a6123ea237c57d93b31c1a480c9088cdf191a23944738dbd264e237457286670876378403b9427095e01f403d987514ea559c89788e3189e50b490c900d21fe5e1ca3a90012426542c89c96330d8a4c04a99983b108e4d6ca6f8ddd2c4e339cb65937723d608cc46f807d00f644bc06b81952b720f4cbac941b1ef25a1c6d9952322023a928f5ccf319fa48948f98f3723e243646888d091a1655dca7e87f923d6615a6f0cde11b7a4c9c46e8ae5191a23944738b752a5201dc53a552999be61c4471900d18c62ff453091f511be2bec9d98e0d2406484487e8c11241a313c80092132a1650b43628d1d1bd254e499c90ff2f0e58cc98095332e9a211c257935b29be377462b95289d4b3a947b28051297160ee47188df3076035c0ca88e9263a56e41c480a707a6506c6d993692726536c0b38de525d23714a1c513991c608cc89788df01ae06541c8916f227246ec9db80a1239e44042419831061a0c3cb3b535b8cce559c9ad95df28565b0a6f0cd1d1b7a4c9c46e883911be239ca3d8f6b14ea378406c98d69bc3239c46e987111c65ccc6798c4f16ea2ff453091f511be2bec9d98e0d24064844a168ae51bd24ce487f978728ea40040ca9539095e378472e8b35283d378646e987111c640346319213189e10ec3338cdf191a2ff46028f132c924c048fc8d091a1637847e88e88ae67237c0ca88e5014e0e5cbec973305d20344c18907ca64f237c6318b7517fa29848fa8afb27663834901921119be323447288e72a7202fc9a98077284a5b4c53a9535166a19ac0c784af00fa01eca16933921ee370c76995671e863014a3a964926523914a8593271a3a0dbc8978fa330ba53846ee88e919e65364a918f010d8a490c42383632a6659ec912968d11c6589c7718ce71f224ddc67e96d923e61c9c79b900b24f14c9e6468cdf17fa2dd453091f511be2bec9d98e0d24064844a3a8c052c924ca4722950b095e559c472807d166a4d4c631932717fa2dd453091f511be2bec9d98e0d24064844a3a8c052c924ca4722956711ca2cd49a980bf032a318c66f8c8d21e251ecb488cf33182313c7898e8911c638548068f40a64f377492195332e9a4c9c6468bfd180a59246ee92432a6648245ba8a6123ea237c57d93b31c1a480c9089475265250b44728b3526a602fc6318fc71bda238c626987118ae2b9c63591d33026625a993ccf322ae6304993568d908e1b14335956709021eac44e96132cba06fcb728e692d1a5062744d56718c6323447298d3201a08cca288eb1086e13d49eb8f65098e1ecc9e458c197fa3014b24942d14c212043d59871256e2b9c80591d3318136f66318b7517fa29848fa88df15f64ecc70692032422337c64688e511ce54e447092eb0bbe5e1ca3a8f85182243f4362965b304236f446e8ae50cce10ec41c8de91d12035c03b8a75285a471cc38933911c6313cbc1900d1e26377472293012c4e542ca998ce72d96437cbf88847279e) (ReplayFast.packedGroup 6 0x12bc03e807b225e0d8cb098fe72902422cb4f956d0e9a50fc9cd8ed51d5a14ac8a89523293607547fd97272cd5585e5fe8c052c923914471987115ce313467988e9285a337c5309617314234246859407298d57de44e88e90cee14bc45a93b9266e2124afb95811daa110ca8fd02f2a3d52ae47282d103be5164bbd97d911c612043d5889d2dca12bc03e807b2a464f5c780928528d63abc999966b1d8a3f9c8e4908b27ee4e6ca55561797fa391460296492bce47e4a63942d18c62ff453088e3189a61c47898ae726024086c4c9762aeef4f3c904953911c219dcbbb88e92042238445a852f0bbe585cc0d88492b7e157476a918d086e110cb288e7d1ce6530cb088e3d100a1c0abbbd53911ce482447288e12ad634740ef86770bbe4f3c168942d28b25ddc67a90211f762124bf88ec5233e2b9c03b8b3516ea2ff453091f52bc23834901921125d65e1ca3a8feb2f063014b24932914ea3f1c470910f16922be46318cdf191a47b498495db2cea3bdca6e90d518b2490c635953324463c5ca7f51ed991a337c5ba8a6123ea578470692eb2f0e2cf4bc18bfd24064844a3a8c052c924ca4722950b1f8e23848878b4915f229d4984967529ba490c8f6953327f2531477b92292e3a3ff2bbbc8e7241254e44708677279e4e3647288e12ad6516468e8fc716ea2ff453091f52bc23834901921125d65e1ca3a85df15f2318c66f8c8d095e01dc7f5938d2f06582c9fc9343264a3014a9d96492652484c42896e32bca5ddcc699451052e08cc62793e1113a50fc9a053cfa41223944738b752a7202fc03b8a75279e0654a12947b095e01f403d866b10923e8c68e976105a20e5c98b80a728d64a14add907caec35d8457386c52add5d866798bfd14c247d4a168f271c1a480c9088b351da65e1ca3a8b3d2ace51eca2c8c6319be32344728f291ec63014b2493291c8a51e4a6392ab16965d84c61967531a659a471d8dab1d124944c378c4f0902227436294432ff25b14ae1883b2b3e57129e7cb7517fa29848fa88e5017e01dca168a751e4e3834901921111ce0b44904953911c22d24975910f0bbe19dcc42978728ea4f3c47088e52412239cab5941519ea4d345738f7331554d3647388e12412239433b95390bbe505467a942f0c7a46d405f80772fe23eec762956b1a3a4c5c9a68b7517fa29848fa942d14ea3c9c706920324224bacbc39475310a443c5a494592da60b4466f8c8d1e523cecbc18c052c924ca4722950b23da531cb3a8b352eb94f3e47495bf1f7614bc9e78e1708863b14ab98ae71e523cecbc18c052c924ca4ae98a7516ea531cb3a8b352eb9574eae98d1d22de12bc9eb52ab99e6559c42488e505a2318c6468bfd0bbe621429788b527224aac4718c4f201a08cc789966b26020a5cc5f52ab89022274955547997fa3914602964919e6318c66f92432bce455ca7e8c6b086e13d462b91b9189d41f6028907caba73914602964919e623a46318cdf191a239492195e722ae574c6358c57189a08cc14b828aa3db14bc7e385df18c6337c64688e5248653eca9994c524523cdc8f891ed1a2a51e46739627113a52bc82994ff2ada1d34a1f8c6b237a0a0c76a915118ae0ca419283cf293631347c6936506ea3b32a0ac8e724122394ab594151ffe2b9aa0ac8e7241254e447288e12ad6347403b8fc716ea2ff453091f5285a29d47938e0d24064844975978728ea443c5a48cdf191a3ca479d9783180a592499495e7298e59d459a975ca71b34745fe8a6123ea3834901921125d65e1ca3a8b4911c254d4bb39783180a592499495e7298e4e347ff8ae6a413482448e88e4a63f33d466f931f220e4ef2904cafb14c248245728de911ba20e43338e2916ea2ff48fa88df276638349019211282a43f4608920d0d8a4bc40ca8dbd19be323447295391fa61eec8e398712de23e7c4718c4f29a21a8c8cc90011c421a3cbc3963331be542ca0d88df14c247d457d93b316ea43caa0dcddd18ae51b4a998fb511d25d3468e80d7283612bc7bc95671f1220549a34fb59c5223748e38f9f1fa65bc435186c523321eec41c843b0cce22cc423985725de1b7ca5d8fb51fa21fb2904cb7517fa29848fa88df15f64ecc70692032422505487e8c11241a4bc46de8cdf191a2394473953926a601dca128a752a6a2cd433584af00fa01eca168dc31da6559c6028ddd2f0e592499492092b661eec46f80bf032a22ccb8a8847305e1144b4c88e32822029c942901d1dda038c07483231f1956ce474919730ba34728cbc8e919ea3f1c949d293285a237c9a98bfd14c2441ca939871232e2d2c57395b2a5274a4c4715415a5e22394473941511ba61c4a1c8d1d00fa01ec89c54399b7a4bc4a0a94392e6623743338e2911be23947e99651274a499c06c8f6b258207ecaf55267a82a4bc446f84af11ca01dc53a81951b7a50e4b998cdf11ce2dd446e8ae50cce559c67988b31eba499c7688f02a4cf29848fa88df15f64ecc7068de9243243fcbc38bfd30e2313ca168b4b2d4e3c4c6029203242251d480086672a7261ac9338ddf166a3ac472c8c572542531a9d2c8dd107210ec7da93a51fa2382c808573391ba239cc38973311c550e697888e728f6237aa0ac8df25e206546de8b7517fa29848fa8afb27663834901921119be23944739539017e4d4c03b942521e2)))) (q (q (ReplayFast.packedGroup 6 0x4256473823307a65dec22794590d8a510cae184af2a466314aa681db05660a0c728966b1d8a13ccab39095222217e476a95c89c13510cae186c51c12425ca1f90991dba6314b36530ba6ca0f4cbbd80bf2da601f403d9523250a55340ed82b326165e541c183411b7545465ba8a611c224824a9c8fff15ce50b447288dd22ee01dc53a965311ce3f1c227945910a21b1466f8c8d11c612043d5889d2dca45f467a9151284a3b0493e515194c247d47ff8ae71e623834a168f3b21fe5e1c626963311c6227424090fd18222ff49019211241a596cc1088dd1a3a318c4288cdf15f25ba45a58b532f6a30146ee924318ae54cc635922329fe40868109812a4fb1eaca12866b095e49f49eb966ca2fb43f46088b7517fa47d47ff8ae71e6238349019211241a3cec87f97872cb6608446e8d1d191a3adc59a8f62a2ef239c7e38e1121fa30445ba8bfd14c247d490495391ffe2b9c7988e0d240648449068d1d19be323447092eb0cee5e1cb2d98211f5e33d475b9783166a2cf27d7c8e10bbe113c42886c521ba545c7d7942f24e645dcb3690b30f7e133c21b917d0b8a5f22708ce1111ba199c8a892091c5215449c195e91fa659448b792c0abd338449048fff11b938468a888e51fa6482447394591c2257a4ab588e9116607fc065884906de01f403d912f06c647947518ed51d5a14ac8308ef12a463d1449e92feabd354e4904915111ca01dc70894591fa650b453a8b7517fa29848fa95e911d222cc42492bd31522b9c79896531e763834b5690ff130e17a42ef95c32cfa5e1cb2898ad16965acc3539067189e2d4c8c797b5180a3c4ca2585a10b4612bc95c544b95f212bc6278bfd14c247d47e988e931522b9c7988e0d24064844a168a751e7643fcbc394752002212468e944b0b2e20a48eb86ef27a95ab690491511fa657a447498a915ce5ab2c54c84931514af647488491166149495e918ead5b4544af488e92a7239346278b7514c247d4472920900ee5ab4798968b17fa5afcbc394752002594c5a5942d14ea3cec5a997b51e26301442488b319e6347470890dd19be3234b2f9539241245444728f7500ee3844af488e91c9a313c5ba8a6123ea5ab4798968b17fa5afcbc394752002594c5a5942d14ea3cec5a997b51e26301442488b31a3a437464688e7284a2cd433584af2eba559cb3385a10cfa58dc9c8918f2f661e043bf8fe8acbf2be4257944b0cde19f4b2f8963161e4d0c992964b0b1e6244c4d565faec6531c62b95752d821b14391965ea897313c67988e919be3234a259655285a29d45fe8a6129ba5d8c99286c51e1652d2b2acc572aea3c2c80554b59eae597ab33c8e9116633cc86e8cdf17fa512ca7e957518ae5374b3a8b5f16c253243219667296a595475d86a123224cec81a56ad91d22124459945921ba3f4c33b84932d5a55c499b90711f4e14bc95e8ed52a7e2324b1b9067086e110c71787b51d3557a6473920922a23dd4708977b2fb162a67fa98a89c2351647e988e309021eac44e874928b638449cd84af2e0555667e38e8e9eeb238490491510cee54e486e88e10bbe3f4ca2c8f752ab259447519639119257a4428844f0f764f328a8d20911ce4544bbb88dd2a824f3e42886c52add5dde90491512eee239411988dd11c23dcc33382d10aa24e0c9e781ff22de46246e79788a79f3ffc46e4dcf9b9e4b02bbbd15111ba61c4471515191ca454411988e726ca4824bbb94ab11d20b4442493cf1a3a07fc065836f317a4f1c87096dd00fa01ec04982ef251a0d8c7c694951da20e3476688f32dde59aa9e7cb7517fa29848fa93cf2bc23834901921111ca5ddc03b8feb21fe5e1ca3a8af92a6a4824b938b4b16a65ed46029649265245446d58233201a54e447394ab14ea0b44bbf81ff01960dbcc5e9189095e0bbc7448363189e097cb09577fa41254e4473977729562dd45fe8a6123ea4f3caf08e0d2406484447280771fd643fcbc3947515f254d4b938b4b16a65ed46029649265245446d58233201a4d946798a7505a2337c257807b1d12313cbbf96dd018a5faca74577fb0e2239403d9459285a2984bbf8dd30bd217ac7c8933caeff239403d84af28b22ff460296491b5608cca168c8d16ea29843d5889d30e24f5c5738dd31f220754a918ead287e4cf44469095201253f4bbf95e72922618a744cc6324262ff4602964919e623a4a168cdf191a2984789930123f2455c6848d0b18d60d443fe87fb18ae3a24b9a94c70cce3f626e9cae717fa3014b2488e51b5608cc1688c8d16ea59ac6e98297052a095c12d949123125d8c99894dd1d5a579ca1f90a51c0a3c72b93c8e522a208cc47392092eee52ac47493cf05a219dc29788b5310a2124b35918d052e5c9c257807d00f64c64b4181892bee19ac68e956706de62f489797ad2ce157de47282d12eee454411992092a72239ca5588e9310a5c9c2578c63201a2dd45fe8a6123ea4f3caf08e0d2406484403b8feb21fe5e1ca3a95f7189e4004909942d15f254d453a8cdf031219ac59a8f6325554c664748849116a4cdc29793192a3d5c9e0ac815b05054546a9c88e724125ddca5588e916ea2ff453091f5279e578470692032422239403b8feb21fe5e1ca3a8af92a6a29d41688c8d11c6313424087ab113a4004afb8b4b16a65ed4b0b8d1d03fe032c1b794592dca) (q (ReplayFast.packedGroup 6 0x483464688e725d65e1cb2d98211fba2dd453091f511be2bec9d98e0d25d65e1ca9c88e10bbe337c5fe9203242244d460890fd241a239cb8d9417289a5e0ab8dd1510f8e23a447388df262e1f5464688e500ee5c6c68e950910323aac8f48eea9fbb2374b788667087620e4c3884752ace5a144718c4f09ea58ccb008d1d103220347ee8ea72856389e71396d8a26b239448e915111ce237c47287d3226a3f4c77587d121321f1c47494212e665094c708f84a84354e447388df11ca454489a8fd30fa21f1c47487d511c2549c47193a32842237ca9c88e711ca44d4470952722a21f1c47498e111c5508646e88391c3e5084a4d8fad2a453e16471965d8902597289ac8df22a223943e387d5226a24747c2515191ca24748a8518b969629847988a752ca63cec8c556cf889e1b1494d885121ba177c45a86770a5e46cc44897c921822264b6795d7091a603cbdc86a5278a1edc9f896d92c4a3a9ca5493a71cde468a7d7c8e10cee3ebaaa2cf3b16a544a6894855d0ac655127b7d4591fa612043d5889d0e925c64b088f6f2b864cf434987732cad45468a88e110d8a48244728077207a5af2947c6c51fa65a9435196f0a2a348248a888dd0aa24a3c2dc90dd0876384436288392be25284464907b21fa30445ba8bfd14c247d4c0f8e0d2406484490686672706554c9fd8ae522ee318c4288cdf191a239ca16844f30e2313c6d2900114ea484c79d950b21fe5e1cb1993012a6643acb3684af2acd43ae66f8c8d2a7233d4b3d90df2c4e377459a96deaf0b2374a5088c908761b1441c95f12f0a154494785b921d6437447085df1f524c0c44694ed1c82238446e866727062144362844f2de219dc8148e790e3145468bb8c632412384442886c52a72437487e8c1119be323447288e716ea2ff453091f5285a113c8a8807714ea481c472915122ee239c1b780cb24123844b0d93eb29b25a1ca9154d9889e516406586c511c612043d5889d28865b94257807d29b2548c95b8f01299e3f9ca40969f287e4e6c76a8f4d316639429f5ce1114c2239c472917722a24facaf080771fd62be4a9a80cb2c3629d49048c8d2a725ed4b439522a40f23a4679920711d2113c1b788510d8a4374257942700fa01ec335912f2ace5384a6c95231e024e24b4688e31dc63e44afd93f12db25e9c3db966d0a4a3f7c33784f70b7a3ae2903caf92bc23faca9a8e0d21fe480c9039787241a596cc10934f201a484ca858e1b089e516406588510d8a54e486e889d2886570c25798c50a4a4e6c3a79355263642148d085bf1cd9631636298c51ca23824ae395669c37313c70d9633087644c47cb855110725284980933f26f657c446495331bba5b047864e1b989e4034472807714ea318c42886c519be32345ba8bfd15ce386c6028ddd248654ccb3d92252c4e339c9bb8cfd23e63cdc8f890d91a2248e46848d0b246e0d3c74292312e6a604c59a91d2a69f2ff4608965b15f250b44738c6310a21b1487e8b752a7229844718c4d2dd212043d598712c662d2c25792b715ce386c90b92f3180a3774a85924318ae54cc635967b269e5c748109506a69f4894673937719fa47cc79b91f121b234446848d0b21760d443fe960b295e4d3a96ac6c52d2e201c96a534f966a4342bdaccf521fa30445fe8a6123ea5784706920321fe481c9068b752f0e596cc108af9285a318c66f88e3189a5ba4c38963316962b9c90b8b532a165ed46028ddd2486315ca998c6b2cf6437cb8e9507302631dc63c8e99269e5d8a8a8d17718c6384487e8c112412337c64688e716ea54e45fe8a6123ea23845a49151221e19dc79a9211241a45f4af08e0d25d65e1cb2d98212dd24034909950b2ba201dc47255d19fd65744bc18ae7180a3774c3892432c4e54cc67396cb21bd574666f90fd18222dd45fe8b4914c247d4470910f1e6a484490695e11c1a4bacbc3965b3042318cb74900d2426542c42895e515f223a41718cf50bbe5164a168a751fd65e0c6028ddd248654ccb3d90df2c4e5c7444e93b9287e604c99e8ea326aa57448ec8f910d323704b059735291636a482e56e990a2238c240889d2dd145f647388e911ca01ecc2e51779c2243f46088b7517fa29848fa92092a723ffc5738f311c1a480c908920d11ba347463188510d8a337c64688e511ce50b48bb88e919e6454403b8a752ca63cec87f97872cb660848be8daf191a239c5ba953926a6509487b866b095e5caca3c4daf95f2386c6028ddd1d6e490ca7d8d091a1649dc1a78e8518d65cd462b8c59189e604cab28daea2fb384487e8c1116ea2ff453091f5241254e47ff8ae71e6238349019211241a50b447288dd22ee23a48a8807714ea3cec87f97872cb66084b298cf3089e347442886c519be323447388e3090222748be8d091a161ff493e8af92dd2386c5a59616a8f3559c6ee9478a2a3238433b8faea2ef4824a2c942d1c2243f46088b7517fa29848fa95391ffe2b9c7988e0d2406484490688dd1a3a318c64688e511ce3f1c8bb807714ea3cec87f97872cb660848a8900d205e33d49858af91c3630146ee924329f654cca7f8c6b18ae3164627981328864254992939b2ec64ee45a5502f9c22298490495391ffe2b9ca1688e500ee29d4b2988e71f8e337c8be4e1b95ce3cec46e88510d8a537c9a19105302a58b470d902f1dc1) (ReplayFast.packedGroup 6 0x5440a99883051d3ac65a58fbf2cea531c62b95751d6253f433384f32fc562f6c5e807711c962f646f80bf11ce238c47298bd308a38fc67993a31fba57ac0bc9523043e504a71fd8bd308a1ea44af87b31c7e239c6468cdf189e2dd45fe8a6123ea237c57d93b31c1a480c90892eb2f0e51d480088e3285a54d453a93392f063c4cc6f950b180a2394470910f169202fc7e290dd1a3a3f7411995eb166a07ec25781792a463efc6e896753106531c9e48c57275251b4aba95331a12342cba687f90fe65b04b9188c9228162f65ba88df14c247d457d93b31c1a4bacbc38bfd189e50b4a9a8a7526725e0c7898c0511ce32344709203242251d4800910f1692337c7e28d1d11c6385470c97f129fa33d4aba8c5729ba59d459a8fbeb08b238c8068e3f11ce323466f8c4f16ea2ff453091f511be2bec9d98e0d24064844975978728ea4004a16953514ea4ce4bc18f1331be542c7e28d1d180a23848878b49166a3efcb3a94c718ae51b4a99974d1fa6239445b9353017e3f74a4b84af02f24f5cc22957529fe33cc91998c730823ab45739651297561166848d0b308a53f271fc8e500ee2dd466f88e71f8a347459a8c8d30f961161a79844ab7f4e8c9ce57c391be2d7cbe7814b023a61aa8b6c8390cce10ec7c9847522d93f167e28fdd028a051c47197c311cd43e6470867721f256fa7e2cfc511c94a96631900d26013f167e288e711c63f749528e3f027262f271fc1ff00ee3f74a4b88e11d0e22dc249867711d238fca76956b0c7618d446e843b0cce20e47c78fed0bfa4e549db97890f821ef43da87b12c7e399488d93aea54b238c4738fdd254a04e4c5e52a5895e0fc40ff88df1f8a238445b8fd31fba525c95288e707e207fc4718fdd256a3754c5e52a591ba38a421d86671072594495295eb273d3f1616888e311ce07fc7ee83f1317a524c2578ead027223847e2867727ae4784ab588e90f8e56fa8f0d1e111b93f166468cdf11c640346318c4f1f8a2dd45fe8a6123ea3f7447383f1317a2cd4c5a921102722384887921f169245c4bc394752002484ca8581ff05a2524c257807727ae37547568a7511be3efc8dd92b52cea2374b6f8667209e4edc6028f1329fa11d4a6393012ca2589ca9995ef19ce3c8cbf896cb250223a27b0c15302a23d829cec935273a4cba9c1ca6114ea50b479c4fbf95f6237ca1698d49e430f4c0a88282a9134d4ca44566f98c659ba7eed3811fb9570690995c0b02b3accc0a5367a6ce4d0c7905505aa663b3cbe6950531163efaac6ca612b19610ec2193d5086e5f8e9ea843f29fa42ec23d811d2fc6130a716ce2d1d4d472e53096532e6d45463d58e2c9fbb3f748a887d30fa2472c9c191511fba56948d3538391ba199c9c1883908761b1442890992ace50ac71392f4a34f239c8d391510f8e23a4bbd86c50fa21f4c7ee88e52a722b9c333843b0aa220e47ff937d213261c4a9090312856238c75587b3276a08cc922963eaa73239403b91cb21fa30445ba8bfd14c247d47988e0d2406484490688e7234e54e48a887c711d25dec7ee8cf519be268464688e514ea594c8df945921fe3bacbc38eab2cb63c947e38c8d11ca2dd49a990f730ba5cac89b4f259e4a3474bda96872a453c9687e8c1117fa29848fa8f311c1a480c908920d2ca646fc87f97872cb66084a168f252c024ee48c551a7a3963f748a891b391c2177c362885113424374a2c91b30cee3bac87c9409091a148c43b91a720525b64a7987b7260620c4c1a8e7f25ce10dc2e29778ab1b50b47b151cba2a23f74ad291510f8e3f7447391cb22c656343e394ab11d156367ff88dca39745447ee91cb11ba199c21d855110725634836560191c6313c9bf9600ab1b238447282d128b219dcc3890f91dd6238c2c9847504665e24ac6963f03fe55ba87cc8e10bbe51647759409091a21dc87c51cb91ca45443e388e911ce23842ef8fdd28b219dc7758eab2772502424688e310ee43e49d18ed129d2472ca914fdda2a23f749b7979f11b94dbe46f936f032a3f74473953922a21f1c4748fc716ea2ff453091f515f64ecc7069203242244d460890fd241a323447280bf26a6517c59a8ed3167a5e1cb2d982117fa3044b2d87d10fa61f1c4d08b7514c23f4c84c979f1dd62b9c8f48de9103243b468e8c051bba53ec98f8c572cba313a9b7cb7514c247d446f8afb276638349759787226a54e47ee88e12a4e313cb198bfd2406484460890fd241a400447188e722a21f1c4748fc719ea337c4d08c8d11ca5e7ca688ae726a64dbc6f483f12ece3474bc197a29fbb4544a9c8cdf226a1f1c4d08b7517fa29848fa88df15f64ecc70692032422304487e920d0faa323447288e7285a3f74c1d953922a21f1c47488df1fba029c47387d507a64b2c0ca8cdf13422dd45fe8a6123ea2bec9d98e0d2406484489a8c1121fa483464688e5264e02fc9a983f107be0f9ca2f8b351a3a062c7698b3d2f0e596c79290ed1bd254d457382d500ae61c4b32583b91ba2b94c3888e3189e4004c1d83f11a3a5804b199787166a3b4ac1dcb7517fa29848fa88df15f64ecc70692032422304487e920d189e400447195391b4a29d479d90ff2f0e58ccb008d1d3076509a7eed53922a21f4c3e8909919be44d436287c713422dd45fe8a6123ea237c57d93b31c1a480c9088c1121fa))) (q (ReplayFast.packedGroup 6 0xb4444e87ab00ee01f4a91966b07a60b44998889d0f5612bc03e952328d63c049428eaf27323b149f08fe7213a4fdcc0295f8acd74e0c8c58f011d5e07546028e452cd65924c0294c92cea531cc508d1d253e3f9cb4f90a12bf1401625793d69fc706047ee4e8791ca0b4409d8139266208ccb1f82572cd60754a915337a66e585424087ab095e4ada99bc8e11fba4cdcb0a95271d0e375424986771fc64012743cfdd2c2a3754470933711ce549c0a288e51d0e631c47453379fba4cdc0a281471baa2384ab588e90a5e585424087ab292e212447292e1048a0b44257807d28b219dca9181d5256e239c87c8fb711c240244348f49051a60149384fb79f6e5c948d250f9846e051c774950f03aa496299bd615113a3f74a4b88e12ad623a445a87c7111a1d343a78dd51daa4cdcb0a889d1fba525c470956b11d222d43e3888d1baa1d743a7874d1daa2384474852f09021eac7ee949728b219dc87c943f285e4f8c719533791c223a445a852f10924634b4b88c9266e437444e84810f563f74a4b94590cee43e4bd9945b285e10dc9f184bcaad72394ab58fdd0792077cb0a87ab113a448c1d482d1048a4b840a28deb279601f46dc556b91ca0b44b0a889d03be23846ea88e72ad64e34829874d0e9e3b54ab688e1116a1f1c42484810f563f74a4b94591f7619dca1f8ec5285e5b5414191bd0bf20ca41928f93086e475cbf3879f2116097412d95ecb04f318cc13538d99ea3f74a4b961511c2239cab58dd528b24ee4775938d2c2a23849dc8dd528b23bac67a8fdd292e239cab5889d017e579c0ba988b2fe657d42ae96d520de526c07f97c12151579e66f88e72ad601dc5ba8bfd169229848fa88e1221e3cd4908961530e22b9c7988e0d25d65e1ca3a8dd5191a34744738fc714ea46fcb299783180a592499495e729ba59d459a975ca71b4e34c4597f30aba41fa9c6cdd511c219dc9c688e69bab58547ee949711be375409e889d23761d2498d9009116623a49ce8397014e075c8d682e711cd46ee7ee81811fba58548dd8dd521e223a4aae8b4b11be04f44728c8d19e6318c5ba8bfd14c247d457d93b31c1a480c9088b351da65e1ca3a8b3d1a3a4d4cc158a752a6a50b4c3890ed15ce3014bb196492652531c86a8e452486337cc509157313a31346358d091a1636acc208c58aabb04e4472815102a65574a9150f1926a43c409c88df273a5eac1e981df11ca5d7caec82e711cd37564728dd511ce3bdcbdf8fdd2c2a375477b81450f560eacaa790131e56548abdfc8e92fe23f74b0a9123113a051425795232f7e5c0a77bcc8d1fba37549708b7511be29848fa8afb27663834975978730062ff4602964924064844a3a9329166a05140a3893711ce23848878b492376347405f93532c2a39141688245239a29d47df817930ea05cc03e9523285a59d4573950f2f7e3bdca6391fb189a5c7492195331d9e5c5c46f83972eae43246d8571799e65f349128cdf2e2d3756472961511c2239ca9388df26a6375466f80772481375603b8cdf191a46ecb0a88e12a4e239c5ba8d1d166a61f28ddc8df1fba239c1b788e5237637541769522a2531f1c8945615ac2a4f4ac20c7fb30de6102b4ec8e919ea3f1cb4e53d3a7a6060c7ee554f91ce239497081452a9e548a9e9cfdd27a623940a288e32a465efc4734deb87520e9c11b814511ca4b8416895232c7e37ac99953d3a7a601dc47253d39fba4f4c09c8f1324ee56947e99459257a3f749e9813911ce5f6447152bd91d24af445988e91092239425795231d5e3a8c295901527221dfc3c097ae9e2749dc78988e5189e2dd45fe8a6123ea3f749e98b35316a484490f903721fe5e1ca3a900111c64034a168a75027604e493b88e71f8a34746d5933104660b44af593a311d233cc3e38f6116963234257817f02e6548c8858df1279e2b9c8ad918b24ae2be4744515ba7ae2d2c66f8bfd14c247d4c5a9211243e40dc87f978728ea4004631942d15ce456c8c59383087e30149ea964909e6630cc684f1391ba4f3e7e293cea74704e49d19522a7a7239403b93d324ee557c47053d391ca01dc9e951bf94c23cc4b2991bea7a7323493b88e10cee50b453a82d111c608cc8068c6316ea2ff45a48a6123ea443c79a921111ce3f1468e8c4f1fba525c7ff8ae71e62594c79d8e0d25d65e0c9e98c051e2651d495290012a66484c767974d0f8e3eecbf89273310a3b1414582972b5653fc6358c5729ba59d459a975ca4ef239493b8fdd245604ec09c98bd11ba199c47388e32b7e4cc447488b31fa64e94af58e292ca2237441c866708763f74a4b93b722da4b6a93bc8e5189e2dd45fe8a6123ea237c57d93b31c1a480c9088fdd24562cd4769978728ea400409d8139317a239c7e28d1d11c656fc99895eb00ee318c5308ae51bd223747148bfd14ea50b49db941f08f611d472e9651180a3c4caa192a52f7a474ca638c5718d6323493b522bb17a48ac47094d111c945b6a5d916d1c6e39d4301931aa45723947e288e7317a01dc68e922ab17b3f74c5e81390276239499895eb16ea29848fa88df15f64ecc7068fdd317a2cd4769978717fa313c7e288e511c604e403b9535285a4d4c53a8dc31e26301447395bf19e623a46469203242251d480080bf126a3c3c66f8d1d04660b44257952327ae0754be18eb1029e) (q (ReplayFast.packedGroup 6 0x59ecc09984921bd494609c813b248a24d43dd8c4f11c62dd4a4b86c5191a239c66f836f24a2239c36292451fa61eeca4b814f116e557c24988df24de5a8c4748f5d1e065c44b8a86a9108e5c049778eb325ca1e5431196612e861144a1d96f92676207c9ef915d023a0484a3f93a724960d64c2a9144a4a32d2c5a98f7911d233cca4f97150f8e22cc354884730ae4bcc46f8451232a613c78197812c5a3b44a1d8eb31bba457408e925118ae0d6485d97d12aea492c8af931a9ef31b1486e80cb0f764c8c7bc88df10a251f438b903d1d8640ec390908320ce11ec244918709ce19bc7e0586da0524cdc36288e1116e1eec7ee949730da3f74a4b933711c2337c47388e3201a313c5ba8a6123ea29d4a16955f11be3c9c70692eb2f0e58cc57d953526725e0c6ee8c5728da43f46088bfd1692443c79a9211241a4004c6f8c8d2a663b3ca6886c50f764c8c59a98d52cea604c91998491b92339c8af96cb27be437c44c9715252e545ca1592eeb0db23a4a0898cd1eba5c54423985730da4bbc3ca942b89ba19e49d3942ab19754ccc6588e6a05301dc471900d18c6313c99b90fd18222dd45fe8a6123ea40a45738f311c1a480c908920d2002484ca168a752ca64ce487f97872c664c0466f921d11ce5b4446e8b352b1a377462b935f191a589c67396cb26ee3f848f98f3723e2611c99b8b752052237462790fd18222ff453091f515ce3cc4706920324224834800942d14ea594c99c90ff2f0e58ccb6895c11fba2cd4ac68ddd18c63234b1388e3201a4c0462b935f19be339cb6588e726ee484c90e8fe123e63cdc8f890d902761b14428844f21be4df447388e319fa33cc03e941ca6fb3c8c6848d0b1f8e0d3c3fd87fd2baa61bcb3798132cea4e0c5a5815102a64df47ab9628ab83238c8068c6324264c0466f921d11ce313c5ba97831f5e37744748cf518ae3f1c9af95c12cf6347486f8c8d2c4d4df633b84af2dc55b46471900d18c64cdc6278b7514c247d48148ae71e623834a168a752ca64ce487f97872c664c0487e8c1117fa480c908920d2002484c46e88df15f64d4ca6f8ddd18ae4d7c7678c8d2c4e4774c09966f19d25b2c4738cdf26ee48ec7f091f31e6e5b448f851dd91ba237c9a98afb285a29d45738b7514c22cd48e9502980ee3f74814813b027247747ff92450cce10ec41c85510d8a4df4a5d9493276a12bca1554bb8d8a20e421d87010e4e52ea8eeccdf11ce238c8068c63266e313c5ba8a6123ea3f748148b35243e29d4a1688df1e4e3b4cbc39633260243f46088bfd316a4844906900124262bec8ee937515ca507c72e8ddd18ae4d7c7678c6b027604e4333843b10723234b138ce72d965ef490c87b311ce08cc99b924521be4a1c3e38847095e548c77195672d0e3e447fc9698af7b337c67396cb11ce4ddc99b86c51072238c8068c632602313c87e8c1116ea2ff453091f5316a4844906900124263b3ca168a7508764edcaa1870108f65ef439391d329fa604ca7f966f1a3a48ec791537591c640346319337189e2dd453091f51fba40a459a921f14ea50b446f8f271da65e1cb19930121fa30445fe98b524224834800921315f6477459e935321da377462b935f1d9e31ac09d81390cce1b144739375191a589c90c8cdf19ce5b2c4739377248a49bc86f949319e64c542578cfd2ace402c7915375a66e40a453a8a61285a2bec8ee8fdd166a237c7938b3d16ea4d4c8768ddd19be239c362883911c640346318c4f23ea487c76997872c664c0487e8c1117fa62d4908920d2002484c62b935f1d9e31ac09d813908764edc380847b0e4e53f4646962729fe339c68e96cb26e9486668e98caa6eb4ddc93793751e4540a68149219266e46ccbc252199b4a40a45728a6115f6238c8068c63266e313c5ba91f51e62383497597872c664c0487e8c1117fa2d24470910f1e6a48449069001242629d4a169219191a5e0ca998ddd1d9e589c4738cdf2396339c68e96cb26ee437c3e388b5108e2cd47df9675302659bc91d8f231a12342c7e3834f214e33cc82190d0ae6f4cdc21d88390d8a1c04393951729753b2624392e4a0533694471900d18c6313c99b90fd18222dd45fe8b4914c247d4470910f1e6a48449069001242640a46468cdf2a16239c7ff913114ea50b47d78ec919ea383497597872c664c04a99967b21be589c6ee9783166a2cf2814cb7511be2bec8148d1d11ce323403b933714c247d49d995352e6d40a603b88e3201a318c99b8c4f16ea29848fa88df15f64ecc70692eb2f0e58cc9808c8d2a6643f46088bfd169223848878f352422483480092131d9e239c21d86c5107257c486e93531fba525ca9a97672f063774b138b351f7e59d4c09966f19d25b2c9bb8cdf21be48eca8b88b5108e3c8c6848d0b2aee1fe4b91986d20523bec9954f239e463dc299bd3372c2a237425792aea66f4cdc0c18fdca66f3f7499b813d200a585444e94970e924c6c45388af21ba375424087ab28b23f4c8c28fdd266e585409e90050e92239c44e9497263622cc47488e50272631a8c2d1852fea45fc349939b1e9e419c21b8443097a198cbcb8eeea00b58543d590051fba58546ea9337292e04f409d813911ca239c7438c4d16ea2ff453091f5166a62d4908921f30e22b9c7988ed32f0e51d48008fe328b250b4aae8b4b191a) (ReplayFast.packedGroup 6 0x38349019211241a34749758faf2f0e23a467a965b3042239c66f8fc71d6e5e0c59a8b3caacb4a3ca2c9337089e3f74ab28139292e40a4472813b248a032c42886c5113a12043d584af2a464f5c757951711ce0dbc17683632c263f9c0df969f28b64e6c76a8f4d316659b2a8bcbfd266e30445ba8a6123ea545caf08e0d1fba559459a8ed32f0e596ca16928f15f240a4c388ae71bd22cf4472807714ea3d8c6028ddd248643f49019211241a60847228c8d2a663b3c09c95231d5e01f478088e919ea076c99e927f1e414cf65a590873162604cb8e97cd244a4a02ab2d5171fba525c814928f11c2214436288e5113a5594b74844f28b2579433b93b9046650fc751933d26364d5434986991f224134842953d1d4e18947eb92ceaa2f40a4472928f2a2e3f7409c813b248a032c44e84810f56525cc3894592982510c79a866b00fa548c473836f225e4e24b0981011fce06fc8a997f52d3e526c7f7943e9e6b4cdc22788510d8a3f74a4b8e691f2610dcb3684f3290d530609c94c12a45545e99b8fdd292e40a4472889d16ea43f46088bfd14c247d44708b492a2e443c79a86c509023f74a4b86672b3e4b74ac44f359e6a23a467a8c8d15ce48444738cdf1e6248347e38e0d25d62cd4bc38b3d2cb65e0cc108c051bba3914921950b2a664884b3d92812e3a604cb3a807727054a3e814889d09021eac7ee928f11ba10ec333964111ba525c362883925ba3e1a947c8df26a640a49478749266e30445ba8bfd14c247d457d93b3113a12047ee94972a4e239486e931b11c2388459a88af114e22cc09c813b2f0e2cf484488e92cb64b5c4738cdf15ce49bc7e38de91a3a43b46028ddd29f601dc99b90fd18222ff453091f511be2bec9d98e0d2406484490695271c425e1cb2d98210e923f74a4b889d263622cc67a8a75191a4a4a947d029113a12043d58fdd292e4a3c46e843b0cce4b34862901f1eae4b5e36292d6a51f239403b928f1a3a40a464688df26a64cdc87e8c1116ea2ff453091f515f64ecc70692032422483459a8ed32f0e596cc108b3d18c654d4c3890ed23ba30146ee8e45302643549218c592a6631ac4738cdf3196455c7e3900d189a625a947c8e500ee3f7494781390276525c81488e5248a4a743e38c8d11be4d4c05f933721fa30445ba8bfd14c247d457d93b31c1a480c908920d166a3b4cbc3965b30422cf4631889d090229d4a9a942d30e243b457391dd180a3774722981324865c74a998ecf11ce337c1b790d719ce33ccb65937719fa48948f98f231e6e342468591f1069e1ff43fd90d930de57547798b4b25aa3accb44529d99ea23a446f9353266e43f46088b7517fa29848fa8afb276638349019211241a3f749478b351da65e1cb2d9821167a04ec09c902911ca4a7446f88e924de239a94ecd1d11ce337c7e3987115ce32346f490ed1d6d4a3e814889d11c24a3c94e94430f8e414c3a78f1111ca01dc9478cdf11ce323468e8b75166a61f2788cf1111b94a76814929d11ca01dc46f928f191a4d4c67a88e92052347499b90fd18222dd45fe8a6123ea2bec9d98e0d2406484490692eb2f0e596cc10953530e25d9c8ee9783302630146ee8e4511ce5c749218fc72a094a76c3888dca51f4a3c99b90291fba525ca8bc8e1113a1f1c8299697100e207c47088b52a2e47a4bfc943f0a5a4c82947c8df11d233d499b90fd18222dd45fe8a6123ea2bec9d98e0d2406484490692eb2f0e596cc1088e1221e2d244738cdf1f8e239459a8b3d2f0630146ee8e45248648749108c8d2a6659ec940971d302659d403b8fbea053239403b9028b0db14647cf5029a052313c4718b75266e43f46088a6123ea29d4a16986d1a3a3234947902930da323468e942d189e238c5ba933721fa30445fe8a6123ea239c66f8b35243e62d481b921121fe4834bc390012c664a74a4f8e7b1ffe557c7e38cf515ce462c8ea529da66e313c5ba8a6123ea3f74814986d1a3a4a7459a921f206e43fcbc3963321fa30445fe98b524224834800893519be239c64686c50f7650b453a88e311be2bec9a980bf2a6a370c6ee8c57232e5c543e388b30d52211c228978120524cdcc368fdd16ea347494e8b3519be239c6088c4f21fa2ff453091f5316a48449069001191a29d490f903721fe5e1cb198afb2a6a237ca1693531b8637748cb971508a2238c62b946d2a661b143dd9857017e24d47e380a7309640748ae811d06463ad4a7f92333026477480d9816af0333ccc2791951e065e04aba8ed11d663424b408f9ca51f2374572928f29a25e7c79888df15f623845a5968b1e663ed447396a7241a58cc66f88e919ea37748009558a53b337c64693370d8a43743dd942d14ea313c47190fd18223f74a4b8bfd14c247d44708b49221e22dcaaf84931e6a237c57d92111e4e54d49068e0d25d64ce480097872f0658cc6ee98df18ae542ca3695332e9a211c977972f253a1c94859847b09e6461c33686791f8161b6814986d208e313c99b90fd18222dd45fe8a6123ea3f74c368b35316a48449069001243e40a481b90ff2f0e58cc9285047989e4cdc87e8c1116ea2ff453091f5166a62d4908920d2002238c90f8ae51e623b4c46e942d14ea3cecb29941f208e58ccc6f8e5d1bba315ca368cdf243a239c94794d12f3e2bec5a58c8d1f6a3efca998cf52542))))) (q (q (q (ReplayFast.packedGroup 6 0x43f46088bfd14c25b827aecf5d11c9491617592449ebb40a47ee813d2d0e238496293371fba40a449b8147028a5a1c47393230752491468e8b75027a313c66f8c8d1eae3be4bc18ddd18ae01dcb19d33716ea3f74814813d14c247d459a921f25d65e1c627963311c651b4a9990fd18222ff4c5a9211241a596cc1098df2a161b14b4388e1221e2d2449b8fbf0f763d74b3a92ef1f8e604c67a922130926292922cf570d8a0dbc065924506c61eecad392ef20763f02991cfdd205204f4b43932311c218e48344fc191be49bc474532391ce4c8c99b8fdd205204f4b4388e1091618e4a4b88b7259246a486e848b0d8a1eec7e992e50cda19e43ca8fc11f2a20c4420932d0e3a3f2c72d95a0a6473f7481488e32d0e1b14065836f05d604f4470848b0c723acc0a28147126e525c45b88e525925e4c8d492451e3e237c76887bb26465a8c474984f0d52621c08e9120ae0b12bca46548991be2beca4457fb8f425c8ab43cfdd205204f44709337292e5a1c43688812ff65c148e68f66ae0b23743339117108e1b1447097f128123d5cb8296f09ecf3d9c6468d1d2ff640a4631933721fa30445ba8bfd14c247d47ee8b35316a4844906813d243e4bacbc3965b304223848878b49126e29d481b942d1f5e5e0c46f8afb1f7e30146ee8e4526a659d492197e9302654cc76798dd30e2239c66f8ae719ce3bccb65937724763f847cc8ecb1f8e5752c6ecfdd20523d9c6468d1d126e59bc67496cb11ce4ddcc6e8cdf247563767cc8fc719be57547f08eca9ecf5a1cbfd8f671fba525c814886d027a238446e8667222e21f40a2814731ba4b5447292452e6d3d9e81493372ff6502cb438fdd110221f443a83a9074604f447094970d8a201c40f97f1281247a47518f670a5a526c99088e725aa3d5c1b7963511c55fee814968710da3f74631933721fa30445ba8bfd14c247d459a98b52422483409e921f25d65e1cb2d982111c224dca4b88e919ea5fec46e8ae50cce3cc488b9803180a377472292432c4e3f74814813d2ff6525cb43886d11c22374333911711d205140a388dd0cce201cc6e88e52ff2491447188e72a9a548ab13cd1d10723234a998ecf11ce337c7e3967b24423454765936d19ce589c8db97f8aff73694bfd8c8d1a3a33d44749029266e43f46088b7517fa29848fa8fdd166a62d4908920d027a487c97597872cb66084470910f169224dc81b969330e25e0c5738c051bba39149c192432cea54ccc098ecf2e3a5f349129750ad27238c99b8b751fba40a409e8a6123ea2cd490f92eb2f0e313cb1992a518c643f46088bfd316a4844906965b3042403490995331d9e3474470910f169224dc81b97831bba589cbe696932cde604cb3a8fbf27063ffc573575191ce337c7e39750aff723a4814968711023f7409e88e1028a051c99b8811103e2394922940923d2239c6ec93232ff55a1e7ee9029027a23845ba93372d0e44543e396971dae20e478c8ddd18c6238c5fe8c1114c247d459a921f25d65e1cb2d8c052486313c62b935f19be347487e98b524224834c108e45243a239446e8ae7201a31ac03b8fdd205204f447087c72d2e313c66f88e7221e2d2459a8b75266e43f46088bfd14c229d4a168faf11be2bec9a991df23c6339cb658fe128e14456b438fdd205204f447091150f8e5a5a88acfdd20524454b438145028e239492297379fba40a409e88e511ba0ea41d583a3028a24dcb9b88e70f666324a495115991a318c99b8fdd205204f45ba8b35028e05148e690372f063774b1396872fe250b44718a6123ea487c9759787189e58cc95290fd18222ff4c5a9211241a596cc10900d242654cc767893711ca211c53a940b11c2443c5a4949721ba1b147d7989315f63efc9a99675302648c4b378ce92d96239c937937719e657549128cdf222a403c573959b0cce38e484c9566ad0f23a4b4397fd11ce3f1c66f8c8d11ca12043d58d1d19ea01dc631933721fa30445ba8bfd14c247d47ee9029166a62d4908920d027a487c97597872cb66084470910f169224dc81b93b72f062b9c6028ddd1c8a4e0ca7d950b2cea4884c098c591b3638aca3157fdad0e347467a88e920523f74631933721fa30445ba8bfd14c247d459a98b52422483409e921f25d65e1cb2d982111c2443c5a4893711c6313c806963324264a9464695331d9e5ff468e8fff1e32239c66f8ddd1f8e593abfec8df15f64eccc018ddd2c4e5f34b49966f302659d47df807711c95a1e4748fdd205204f44708145028e24dc99b88e52d0e61c447393b911ba376493788df10a25ff2b43c8e31fba40a40a288e511d2239cb439522a0533f740c093371fba525c8148481113a4a3cab2874921ba1b14428931b115e229c844844f26595596814889d09021eac7ee94970d8a559446e86672c82550c96e9662aacb4cdc87e8c1116ea2ff453091f5251e55947ff8ae71e6238349019211241a3f7475b8b351da65e1cb2d9821167a04e48148c8d285a347442886c511ca318c3d584af00ee548c9eb8a752ca63abc7b18c051bba391492194fb2a66455c97988e719be632ca2c844f0d8a19dc9dc96e327363942c65cb4b1e72632a8abcc8d2a663b3c68e974cb19759d4c098c5918d6632c8ab900d1f8e31349114eb7a66e323487e8c1116ea2ff453091f5251e55947ff8ae71e62) (q (ReplayFast.packedGroup 6 0x3234ac7985b166a347459e8ed323fa5e1c8da945d2002484c8fc93012e625e0c98588dd15ca48baab0c8e511c20654474838924c207dcab090652e8209e491f528991ca40a4ba0807f251143de9a98b7521ed3e0e99798789deb3bd468e8a6123ea50b453a8f271c1a2dd4471968720523e0c46e8ae726a63ca48df8b351d0643fc8fe8f4311ca3f7464697d69f073bd47c196869deb2394474902930b6239ac29d20530a55a1e9c09686a4c34984a9151479822451ab43d7c711be23a481488e72d0e622c472985b1a3a32347e38cdf16ea29848fa8afb276638349018cf514ea54d4a16933921fe5e1c77a932930e243b2994c8dd15ce47749a98b3522065554603964926525edc46f88e92052239cb43988b11ca616c68e8c8d1f8e337c5ba8afb19ea2984889947b1fba23845a48c4d221e4c4c869977531395ede60893fea207237c57d8dc2a1db237c474902911ce5a1cc4588e530b634746468fc719be2dd453091f515f64ecc7068c6319ea238c627900d2b1e2cd46d28b3d1da647f453a95352f0e46d4a2e9001242647e495297312f0643b498588dd22065b7a8dac8e3201a313c4748fc716ea318c67a88e5191a563cc2d954b28ba3474800921323f24a94b9895372f055f5608c97d523695f5e67a88e911ce337c7e39853166a5f5ab43cb7511be29848fa8afb276623a4b438c1121fa5edca4b89870bd217ac2ef968b1c424474906978714ea50b44728de711d2525c46f85df11c2065405383d31b7e4f642f586c5107254849f493f32c5645944734de791ba2b9c9a980bf29be514cbef866b3042379c86388dc9bcf238c3d584811bce3e4abdbd7b711ca33d4b438c1119be23a44738fc711be40a4c2d8d1d303a31345ba8a6123ea2bec9d98e0d240623749a98ae71bd25d9c87f97871dea51748008077304d43de87b972ab04f2dd453091f511be2bec9d98e0d11ba4d4c5738de92ece43fcbc38a7523ba50b4a6f8c8d2fbe301ca4c9826b03b238cc3a88e4ae77238c3d59029042a0834a40956d2c7d5ede47297b72d0e01dc46f88e92052239cc2d8d1d15f629845728de911ba3f1c66f8b7523ea4ecc7068cf514ea50b4c38973b191a43fc59a978723fa507cc298e5d2f055edeb4390fd18222dd453091f511be2bec9d98e0d26a62cd459e8ed323fa5e1c90697b7303a2392bdbcae71bd23a0cb9597df30422394863cb7514c247d446f8afb276638344749029166a3b4cbc3935315ce37a459e8e832e565f7c4738379017e3f1c66f8cf50466616caa58d1d218e01d416a97b72c62583c02997f705266234a51818f03160e541c1979aa18f47746039499191a609ac0ed87111d240a44738379303a1f543e8954b1072199c46f81c50d8a431c9fa856f1c3e11d4303924b2c46548a863c8df11d240a4473985b1a3a2dd453091f515f64ecc7068b351da65e1c8fe8fc719be5a1c67a90c7191a614ac0ec8df11d240a4473985b1a3a20e43338b7514c247d457d93b31c1a2cd4769978723fa3f1c66f96870d8a33d49f488250ade3a048638c8d30a5431e46f8a6123ea2bec9d98b3d26a62dd4bc183d321da431ca9a56db91c22d2488796daad0f5a1c46f88e92052607481481ef31762392c0ec8e330e66074a789334ad0f34744738cdf2d0e239481481ed05a25d02b43c8e3189a2394b43902916ea237c53091f515f64ecc706947b25d65e1c470910f22662d244748fc7222633d49a9942d30e232345738de92ece5e0caaa9001166a5224b3a8c072c92609cbba90d300ee29d2b43d87511b93d764728fdd923a563a814d02903063f72814c6c51fba40a409e88e11eba18dcb439497116e4374af88f5d1fba40a409e97f11fba40a4b43813d11c223949628fdd266e40a4b438f5d24de3474a4b813d11c2239c45b94111f8e337c31b90fd18222dd45fe8a6123ea2cd4c5a9211241a487c97597872cb660848878b49028a24dc77c9783180a3774a7d8c8d3026239436286370cce535428d84750c1a21bc43692f71d5e548ac09cae7291259d4c098c59314e120444e908f092646a2af8c8dd0876199c41c851b0c1a57c480b978b1132172cb9158a799ea238c62798df28da6124a859533314d49be09e88e111ce22dca0888e5028a051c49b926f258a237a7aec8e719be3d7446e8ae51c5220e4bfc8fdd292e40a409e968711c2122c31c88e71eba23743339117116e46a4768979311be4b2478f8eb310724cdc36283a7075221bc43693f31f6a4582bfccf572ff25a1c99b8fdd2052298479898031bba313c62b8c8d027a2384b1988e51bb212bc03e94eb213d58ce68e8fff1b4a58ca8b0c8df11d24fa48b04f5d91ca5a1c7ae93371fba40a499192452ff220ec41a84810f561b1409e88e1292e0e8c1d48749202645eca6b949b0f0a424cc2f92fca48b4cdc8148fdd126e051c0a2968711ce4c8c9228d1d17fa30445ba813d14c247d459a921f25d65e1cb2d8f571eba4b5c78c8ddd180a53ec57386c51c5a4b4c90a87bb25dd48564748fc72d0e441c99b90fd18222dd45fe8a6123ea3f748148b35316a4844906813d243e4bacbc3965b3042485466f8c8d2a1633d491088e1221e2d2449b88df15f652249a9967530263164a3695332cf63454765936d19ce541c03b96e09c5b1eac71656e19fba40a409e88e1221e2d2459a8b75266e) (ReplayFast.packedGroup 6 0x4c147e19687220e238cbc188e911ce4bac9ef90f3032a40a447282bd2a96438c119827f2c7e548c3648ead2d4943ceb438fc3220e5e0c47393df169623a481488e530b634747e38cdf191a298453a942d1e4e47d47068b75166a47f4769978728ba313c80088e31822622c67a8afb2a6a43cc7df97312aea315ca4c92a11f7a2b92982c8df11d25a1c88388e725ca3ab48148f6911c94b967e990632d494f7e81488e32092471c47289a10cce22dc2ef93df249621ac886c49311c6199c3dd902928ca43bc2418299221a4b9498297051d4d4bae474902911ca239cbc181391ed3552ca9153dfa7be3da47cf85190c193da69ef861d1ed23e7abc1d68711c2549c5ba942d14c229d47939687220e2384aaf8afb2a6a4ce4bc1910f16922cd47df9675180e47d470692eb2f0e3044bef9029293253ec901920528ba451c46f8fc319ea23a44718c4f31be315ca3688e719be3f1cc3088e52c77616c68e4efd91c6120477e963b1ea1441e88388dd205223a447388e529963ef44705107b0e240a47ae88e2a8f701ec47254cbad0e549c8148f5d11c53f0e7e188e4ad4b5a9435194ca9f873f0ca3d987111b951ee03b947b1f865a1c3a495311fa61eec831910727421a8c76a91e91d45441e5ba8a6123ea3f0cb439527285a29d4793968b28f65afcbc3945d1fa61d24a988c8d0f7630445a588e911ce3f1c66f8481220e33d481488df15f64d4cc2d9535166a440c68e91472fbe5c643e88eeb2f3e42642258ae723ba301cb6394fb277a3164a1a94490f564adc8a89282ae333f0cb4388df11ce23a4814985b017e1d24a98889d2c225c6445788a728a619ac7e9906309024374b06929b213254b2a3dd68728f65694a3d8fc31ede5a1aa3dcfc32d0e549c47388e128f6237a7e1cfc311c9532e7e994ca9f8701dc7e188e120ca23a481495612d0e5e7ca50556191ba3ef447350659f862384b438fd311c623a481488df032a419446f95612051419683288dd11ce52c4c3c8f831d523bacba0917504fe60fc9634f83aa9623840ca8f82a0cb238447488df014e06541e996871fa6238c814979f11ce552c83292c7292e17a4c1f968f1b7e418c02a959728ce569cc18916530cd419647088df032a238c7a9827304ee4194c3c97409f8729848fa8a75285a3c9c70696872abe2beca9a933921fe480c5ba9787240a237c62788e311d240a44738cdf30b634747ae945d20023f0cb43955f2052238c46f88e90bbe239cc2d88b71fa65e7cb0892c70ea245d436492f69f8723748ee90f7180e5cc462788e3191a3d747e1969cad0f2394b43940d11ba50f47ff555ba38e57fca1f540da05223a4473940d1f7a2382a06c8e7281a01dcaad4ef5a0521bd4bfa555ba87a556c64689a1311629848fa8a75285a3c9c70692032d0e2dd48878ef511d2239c7e38cdf1a3a33d481491f918223dcc57391bf21fe5e1c902945d166a507cb1691472fbe4ffcb3a8f391f7a2d227b9c44f10a24ee433b85df113a15448e38f73287e418c98d8fcb0ae615e478385b0a3f350f4aad8b752d0e23a481488e72a963bd40f682d123f2564c7de988b287a40a4ac78c4d14c247d453a942d1e4e3834b438ae7237e43fcbc39203240a443c59a941f2c5a555480088e903be177c47383791dea22742408fc719be34746318cf516924e0cb3a8c071b6e485cc30930126a23a64b9d96e92e165f54aa4559390a226849dc85df113a12042a88f7320c6564c7e5555b9dea4ee4b43943d2ab65164775555b90a24ee444e955b0e9a5e32954c42d255150ce3a797729f073e0cc4a587991c206549b9987928653c9e79395e0a3f301eca74543d91ca3bd4a1e88e711d240a48fc902911ce23a4930985b2dd25a1a8fccfbd11c150f6c3888dca80707bca01526191d2239c1719029038a3bd447283f103ee498406e96a09deb3bd403b88e49deb3bd4a3496869deb23944718b7514c247d477a95e11c1a29d4a16943d21fe5e1c62791f92d0e2be4a9a91b526865cc495288e9201a318c901920528ba400490988e71f8e337c67a985319ea23a44738fc719be238c8068c63189e29848fa8ef52bc2383453a942d287a43fc9018b752f0e48148fc945d2002484cb438af92a6a46d49a19731254a48749108b4b11c23234a99807b00fa2cd4b3d941d26124a0446e8ae5254237e2c29cd1d30c23234c2951b58bbe443cb43867711c640346318c4f14c247d477a95e11c1a29d4a16943d21fe480c5ba9787240a47e4a2e9001242623a44738fc719be2be4a9a8cf5236a2144af2867711c608cc81482bd089e239c0e282e303ee4a449438fab091a121c831928b27424f0c2a888191cf2237493293ab24c146d668e8c8d236a5f5cc3093012e6258b4985885115f244c42a890b11f965a6c2b98ae4a6174c2c46e57d7a3f223a44738fc719be2dd453091f51dea57847068a75285a50f487f978724062be4a9a968719ea614cbeb913126162372bebd1f914c247d477a95e11c1a29d4a16943d21fe480c5ba9787240a2be4a9a97d6a6172cd47b151f991ca238c7ee9028a6872d2c5a988e1267e58b4b0593432f9d46d647290290d921b3c93f9740a52340a440e881f03ee01fc9439290af774fe4bdd4ef596ea50b453a88e3201a313cb438c6319ea23a48148a6123ea3c9c7068ef53116239c66f8fc711ca))) (q (ReplayFast.packedGroup 6 0x5c3e3e388c9115a224abb6d76d2e1e238c89193032bfa238425797f128124c0c71c88e327b23a9ca6698d8ae1f5c3c89188e2ae1f4c0cbb697f1095e238c3d588e32eda238447393032f8e19dc227970f281214bc2408e4711ca4c0c424848109ea4f6c71a96951daa206c96c4e47913a391aafec8e1116a57f296cc6a525b15c3e981976d11c25c3c4714fe9a426611c7e38cf32291623ec4788e4aedb5db41f688e49c6b13d422193d51c6a16c277fd0b712c63bfaa4fd3030f8e238c472824526062124240902922462274459949f03da0b44b1f87b328823d1c3b887790eea3fa4bb8918eaedb238cc38976cb16f4c0c811869f0e2a62dcb6c588f83da623ac5bc6c9250d5db625788e511ce4c0c3e383cd2eda2124c5b8d9f11c6120427a96949b3f0b4481481ed11ba0de412288e3113a448c24093032c7e01ec03e87b328823df4a8794811e8e367cc328093018a3b448b496fd20ce1ff47ed918d2e8e21ecbf658b791c6448c81498b711c6113c8918481260640a42f591c92fea1eac36c86e30dee40ac7ad58b7b16e13ccbfa87ab2af162de471930328b2510c9cd98b6ad2b0b4481481ed048a2374b1f807b00fa1ecc7848f7d1d2610fc0629694afdb0b4481481ed11ba0de412288e32c7e5bf4a9187b328825adc04997ed29095bf6168902903da0de4122963f2a461ecc0498ffaaaf31bdc9ea576daeda55e4b7e92e5a052238c47293031fea4b940f6889d22463b0c333855109020914168963f0f66510477e8e630f0a1e2497c557991ba5bf647290291f7a239abb6c4af2ed95d6ebad8ea2aedb238c240902922465db446488c711062394be382452dfa199c9ec957903be07b4168964d2c7e01f43d992532a02239c7389514aaf3238c9ec86670aa24c0c122889d22461f1c1e5813d10921204814844f11ce0b94aa595792dfe44f49668f150f4e1eb472592872a461b24052963d28de42b49bd817b11ea19348a556fda05223744728fbd11cd392e9818e4b1d4e408cb7e5081b0de52448405763982240a453097632f765c22bb6d76d2606380c41b87c71092154488f86671fea238cb4b889d22461204ad785eb25a245e444a8ec50f4e1f7c7f98dff1f995db646e88e520523ef4473575ba0c65ee2981c8e526062384bad88e92eda3a54473576d91ca5db498188e11e52458c4734f299e5223748e3976d2eb623a481488e3281e239caa58dd92bfe5912a07d76d2eb64c0c47482f511c20f2c09e8245281e40a40fb982328ae239c7b48311014a5642a2bd6a111cd5916b2294569e532394471975b224623a4bb6902905ea36d4b098fe72fe95db6bb68f291ffe23728bcd1792dfd3ca6474930311c223944738fbd205137fe470813d032a37faa27d1f51e4e3834a278b4b1e525514c4091052ed14f6633396f4aedb23a4bad930311c20f2c81488df014e239447382e527020914aa5813d032a5db41f68e9527b24e14bd4952311c6492ca338ead1f5a4c5ca2f949b11ba19ac74095cf2a42220cad78df49b2f43f4ad8577da1fa5dd2981c8e52eb623a498182fd05f6548a981c8e92eb60f241f69303047a40a4bbe88e71b42365c7b4530391ca5d6c47488e726064f9c46f97c70cee40a40fb982311c6120444e93b922460914a008dd9089e214493f8ed52bca12bcb1f90851d46418c3d98e47085656129f3d02911ce616c4745303a606238c78a88dd27ce5ba278ac8510902177c9dc86670aa23c54aca95ff1d0243a431a863b20c6232446390ad10524f44acc9304a7cf23a481488e72a965d6c9f39522a3df47bcba78f36a1a7403476357ddafba474c60390d29c27384c8924d999b3236748554e0b9c16383c7ac53b3a3ea4eccaf051f39a2e47cac23cd17308d436668b90d8a1ff34548f952139a2a611a90bcce919f948ee673923aac93301cb24574f9a3a5d3a914cd1d245147be68e91eead935b2490b5001a002485ac10d82124253cee79d90feaecf5d9c87f5775aeea316289fc89d227d3c1678288e8ae1b5c34a1a5339a6723d8a7b4cf6911c945d68ba88e4b1b340ccc6c540387d6500ac02d80511c54f669ec88e0ae835d04472577d9b325df29b2c3df26c95dee09c977a9d871ef4761525b9b3e496ac28d88b30a14ce67939338a6072394bad88e920520fb4473954b260601f47bb530391d2239c814954b11c661c4474975b11be23749f39522a8bb4814a2e51fda3fa5172851d0a30e6a4c0ab43c2612c25500e17a9402ab3312043d79598ab1b2cd45308ae71e622cf4ac688dc9b6b032c6da53058aea12f27d0d0631f415d6ebad9304a6af177c31b9356a60b369447488e7260a5a1c88388dd2a4e23844728fbd20515d8e60897632d99441e4728a6123ea29d4a168f271c1a4c145738f3b21fe480c5ba9787240a441ca2e8c4f2002238cb2988dd18223f0cc45968719ea23a464690f72abe462c5a5973111ce337c7e38b352eba508c47488e7260a5a1c87b955f11ba238481494b11ed1508e57c942331623474a4c8e8ea84740a4aaf88e1089e21443dd881f103a07dca799423211a3c7c7bc50f79f8623a4814930511ba323453091f514ea50b47938e0d15ce3cec87f920316ea5e1c902910728ba313c80088e32ca63044c4588df23ba43dca4c973118ae637ca3695331d9e239cb1d974caf0707cca915305b0e2) (q (ReplayFast.packedGroup 6 0x50b4bf896492402444cc47937f095e1ecc473975526025f74a99973d2e5a323446f88dd26a6298457d93b323ea38345738de92ece480c5ba9787240a5ca4b16955523ba5924814911326fe400490d8cdf1fd14806bd8930321b6521c47187c72d2e622cbe3942d2eda477453a88df11ba4d4c5308afb276647d47068ae71bd25d9c9018b752f0e48148878b492e5258b4aaa8c63191a31346089731313e400463592012a663b3ca5988e719be3fa2beecb7514c22bec46f88dd26a62b9c59a97dcaeab40a41bc97551b4652baa59c8dd26a62b9c5ba8a61166a47fabd8c8e52f620fb481490db048a623c3d984af11c61204981889d22465fc4a598f4720ce1bdc78457b198c63134bb688df11ba4d4c5308afb276647d47068ae71bd25d9c9018b752f0e4814a43910f21b62d24b94962d2aaa5cc48008c8d11ca40a4be391dd313e31ac90095331d9e3044a168a7507da02fc471848126065fc4473837919be2cd4a1a91ff246260247f0920f246e52bc82887ab086e5ec492e520fa476611c8f78d11241e48e2af1d303184a309caf197a52f8a4bb439b97e72ff63b2286dd76d11be237405f948711ca238c2409303205206543e390db00fa5574a2f866b031e58bc44e9697116a177c829988b1192231c305956d0c6a18ecc4784af0f663a4c261958911ce13e4b019091206a60f46e650dbaeda237c46e935314c22bec9d991f51c1a2b9c6f4976724062dd4bc39205290e443c59a90db2c5a555498187c718c632344718c4d2e624004b5b976d11be2374a4388e52606211c3e388e309025f1c1f68e530cd612bc44e91232d2e22d42ef88c9118e182c73486350c42185c30e95f3204e1e9c81a9800ad6f2274b4b88b50bbe414cc4596b723ba627c63592012a663b3c4739303108e23943e38c8d11c6120481484af1f7a39ac7029720ac5f0b4446f8195017e09141e6962f00f652fcc35815d01423d22b90ccdf1fd13816471950718f241443aa93d6a90f4c0c47287c7123a521cc3888e2a90f238c3d58b7514c25db457d93b323ea5afcbc388df11ba4d4c5738de9267e239481488e12d6e4774b24942d14ea238ca43889d2d16555459a80bf1696318c6468481189a3814ab688e719be5c8488982d100fa60f49bf84af2002398ca8590dd256e43ec635973d2fba5324be798052b6e5e8287dccf311ba40a4473837919be02fc6319303240243eca99884511923ec4bcc97e122b15c8666f88e7276647d4b4596bf2f0e37a499f95551696318c6089731313e4004635950b240247fcc37d5331fd147fe631950723fe31dc63c8e9924621e7cc374e0596ea2984bb68afb276647d4b5f978711be23749a98ae71bd24cfc472902911c25adc8ee9649285a29d4471889d2d16555459a80bf032a2d2c6318c8d0902313498194811e8e3814b9088e719be388c88992bb00fa60f49bf953b19e64004980950b2a663fa4b3d9507244a31ac914973d1e6e5f748f88b5f16c238ec9c592129c474ecc8fa968b2d7e5e1c6f4933f2aaa2d2c6318c112e62627c8008c6b2a164804a998fe92a0e47fc74c923130df61bcb8656b780ee2392a43c8e30f56238c891976d11be23744708e530cd6238c24084af1d26521c7c988e500fa01ec98188e72fa6227475096b71d5e211cae188831c46389441152a98f664aa270cc145028e3df2c05d80b1c325d2ac4fcc11313d5db647198712ed9426e240930321365d6c26f84d50985426e25485eb21354f6647187af0f5a1e9c981889d1fea471ca1f905311c25c3c2278551109212a42f593d9213a4c6c76e8ec5201222947538fc9204662dc34f958b0e2a090c27085b12a6e476abb6c8e32eda227498187c71092120481488dd2ee614bc82986772d2e4ee445a85df1c261d34ab688e507ea3b54913988f095e1ecc71a88e72c4a560c7538fbd1cd5489e5ba8ae714c247d47988e0d285a4c0c471976d113a1f1cbb9952711ca5a5c1fa902920a655b4be38a751e765e1cb2993b90e9a3b5446388c9191a318c70985df0cee14bc90188dd109212046268c1128ba113cabf904b217e02fc83c961911ce337c1bc92272a165b5cac686370c764a8cb9893012a663fa4a838c6b2e7a4d74ba486c5277e083cb1f5625916a1f1c84896251d223a2abaad7552a7613d404a8ffaa2cf48a49099166aee75dcc98188e311ca41341fa874d0e9e603abb9c8e5209a0fd4471976d26061f1cbb99404b0173134471950730165d2a826c8e30f56413447388e511c22374471976d113a4c0c3e38849090240a4b0e867d119222b4b8788910e9a1d3ca4b85e91daa4e6ca7390991f7a38949a597e128495876471904d2c3a1d343a7945927355876826976d2c3a3874471889d26062124240902921ba516477a94050dee1b8cb7284a927aa4c6c27c97b3114a3af4816574b98225d2a826c4af2099501698187c711c63bd4a218ed52809413647187ab11ba238c826902911ce2394470889d09023ef48d888e30e9e1d349819459301e516c4389091202946c681488e3209a1d3c3a68ed52606212483391b127a9558e981902927ae1b148d895632cd9413647187ab20993fa6c048fe124523cdc7f491f0a09b587481488e3090222747a390670dee4f52af9cf472be543ee90095332cf63f849148f3723e2484cc23957721f6452285fd0bf2099) (ReplayFast.packedGroup 6 0x432ab3cd487201a318caf08b4b11c22dd453091f5205223946468fdd182259e457d93b32e7e5afcbc3945d1f8e36949078a75285a61c4b538c4f2fbe586498892a52a663b3cb9088e51f8e40a4a438fdd0d8a4c0c47087c7108e36b4af098d7241e32345ba8a6123ea59e457d93b32d7e5e1c6088b4b285a369453a96a72fbe61c46279311254a54ccb9f945d201a318cb0c8ecf1bd215b459a923d1f7e4bccb3a989f25315c8657297212a0e31acc4f92a1166a3efab90d3030f8e1b144238dad1bd25c844734de991c2521c03d912911cd3f1e472891d1f8e59e457d973f14c247d49d996bf20522394a438fdd16ea5e1ca2e90fd18c640346088ae71bd2578446e9353267e5f7cc108b350d8a4c0c4238c8d1696369453a91dd285a5d146cb92a52a663b3c47397212a0e31acb9e9775189e50d43d592f3095e4f5a7e3c8e5290e23841f6920f00f644a44735229a45260246798fe11f8e459a94ccc6b2a0e5c844735679a60640a447294871fba211c11988e10f8e5784362967911ba02fc94c83f5224e3b5ca7788e70ac6167c3758719276a1a94c1c97412f1e495c0fc81f3041e3aacbe59154a5335784981902911ca521c7ee884711c21f1c362967911ba02fc11982bd241e12bc2279299290e2384472920f00f644a44735299a1ba4a6446488e720063e0c94a9373041e5e0ca1280930cd60acc92491552ace3e2c09093c9307248f4b4297a7200e59b294cd0dd28b21b14981884720523b5cbcc929929ca1bac37c84750bd653cc26287bf21814a5686e902911ca521c7ee844f0d8a4c0c4238233057a5d0494393b5252a1c8437586ed0e4a20a49ea859b2f6640b48c655e191be57842a893030f8e635a894c13d2a1e376a6ebc07b11c9578625795e0a9cb4c0c42490290d8a5e3c76b86a529c95786472930311be57846eb83ed07ea44a26ebd5e1290e40a4ac78f2eae0f22cc3e397071bad5496a43902911ca51ec1bc81c5260604f411e83b72a4a0e947e994591cae45ec7a5949b0aba17a47a64f2f91be39ec98155e191ca2474af05229af9a48949148f2f23e253dcc2355e195f25cfc53091f52bc25afc5ba978720522394a438fdd28ba4034631980f189e58646468ae711ba237c4708da5285a462cb9892a52a663b3c4739877249e627c63595072e41493ea168a7515ce237457c88df16962984c588b35270561de4728233027a0f34c3b924f05e2548ac07d02911ca521c7ee93030f8e237cc0783ed07ea50cca98874d0d8a539aa98d30311be1f1ca19889d290e5beca98970f20c643a4a73856326e21a948cc875f26061a9444e848111be212422797b91d2e1edcb75909b098641ac833580fa0522394a438fdd2606237c424844f301e51543ad874d1daa4e6aa2ad80f28aa231c46488dd11c2239c3d5902911ca521c7ee88df089e120498187c710921b14ab1902906f223949818eaf26e21a948cc807b1f7a548ca7480931ff6419cbd985251ced558e76a939ba8b24e6cab1580fb01e2274814948711ca08cc7ee88df09024c0c3e385eb0e9e22348e287ab1d8940262e28ea69d8b40a47629009089e4c0c42486c5297258a414c86e30edd603ea4388e50466483c470813d079a51eca8688e6a8ab237c98187c728aa521c4728233241e238409e83cd28f654344735455a86651543a6980ea8ab50cc44e902911ca521c7ee88df089e120446e930310925beca98970f11ce515483190e906f2539c2b18eaf26e21a948cc97b91d2e1d7c3db96eb213612fc2619523087e419c049961f22a9483e03e88e4ae3f0bc4125971ea90f238cc3894869dcb3b947f0920e9c9b4c0c3e38e4d0bd217ac83194972a4e1d2444e88b30d52211c33384812e021eec9b598d91c623a9ca0888e1032a3954b47548791c6521cbb688df11ba601ca93902911ca01f425788e71f064c0c45988e30e922274a089702b00f238ca43976d11be2374c0393030f8e3854a8988c9118e23944718749113a4c0c3e388b32cfe40a403e8481048a623c03d87b32882398c3ba90e7107e3df44734e1591ca521c4718749113a4c0c3e388b32cfe5db446f88dd300e238472984af0cd623944718749113a4c0c3e388b32cfe120488b8e152a313df67be8e19262e4a9cc325807a90e2374c0388e326061f1ca8988c70e92239445f86a9108e40a43dd98110926590c3c287892f8e239c98387bb088a4e5c38a87352e454c1e98397f11f7a3f92ac4ce53095e19aca469588b00f5db446f88dd290e2394782c8e126061aa442388e30f8e22743a488b31e0a39342f485eb20c601ec03e98072db25c049b584452046375c7538eaf11ce5ce4a084f0591c2065481488e72fa6548c470813d048a0f347de8f051b323b4414090caa90f521c86d959520524c0c71c866711c612043e3889d26ae5a5cc45911720a61d34ab6943f21324aa4c47511791ca40a447182452246623c25787b32be55656981948721b638e4471889d2b2a521c98188e30f8e5a5c46388c921b6211c71c91232812471c831951131b21a9488b96d8ab2b414c8e3943ea22f177c9ab889d0cce120488b95952146562286dd487221e318c6468a6123ea5db457d93b31c1a237c4718481189a2dd4981902911ba2b9c9a980bf1bd25d9cbc390db16925ca4b1697b10f8e2274b4b9053311655b4be38a7523ba)))) (q (q (ReplayFast.packedGroup 6 0x521c0fb954728f65d0403e905b2052521c0fb8245057a23749bc807d07d25a8c47383b721ca61a4c64554791c62374a438db501ae40a447281f707d24c0cb5188e705d65a840de96972a8e23827bdc3e9027a3deca5e9058b0d30914a4383e9260640a4b4396132d2e06ec47083cd30d136d681497c711ca521c1f4930311be239c4248db50cce154477f90992c8e238c240889d222d36d6a4388e705d640a41b688e5048a07dc1f488dd019636d4891988f2e3e395ca4a838d00fa548c9a28ee90126084c9c796b12275448ea4388e7205223941f497c7048a448c15e8df724fe2382891c8e72052521c47283e903ee237406582eb11c65a847f391232fe942669819029290e07dc46f884905d60fa42a88eff0cce09147cb844f11c204f41e68df7075a502c7fa88e32496426424096f5224657cc3d69287316e392c833860b237210b4ae1527fa90e4c0cabf882111be40a447281f723124a1cbdc927eb04313d426350fd98c6403487e580b989a602ac47c8e5048a623aa43d381290d439681483790126439287ed0fd3041365e60897451b2d521e4728077290e40a47ae94872052239c0e28fdd2cf25f6ca938c4f0bbe4c0c3e38a6123ea29d4a168f271c1a480c45f88e5057a32345ba8c112e02211caaf88df15f608cca9a8cdf319a0fd41f383df1f7258e4b3991732c4238e4296950311ba2b9c8ee93ad2ece440c1a49787313e2cd48b5945d2e6251b486990fd064e54cc90e922930925b6c83a90f4b19b3f74b3c93032e02521c81488e7038a5f6c2ef9527117e2394b8898cd191a59e47ee97db19be549c6279487201a29848fa8a75285a3c9c70692032abe2beca9a88df26a65d9c5ba978728ba239488197311d8e542c81493032e02239c0e285df117e443cbbd8b3516923efcb3a989f28da54cc7f49849286a443457358cda21a2372b88d3032e021f1ca9390292e2263347cf829920a6492c7a9510d9c723e7c829924b22195f6ea4390291eba521c47388e5241e3f74b3c9029057a08f498186a90f765f6c42388bf0f8e3f4c7bb98cea0671aa44239701117e40ccc6757dba052604476482992fb53f764728077191a521cb3c88e520523f74894919b2606211c36288391f96581c46488e719be61c4627900d18c629848fa8a75285a3c9c70692031e76521cb3c88e520523f74894919b2606211c36288391f961f1c4738cdf1ffe2beca9a8233057a3ecc45a904930e2313c7cb866714c247d453a942d1e4e3834901900d18c632348878b7526a615b42b791032ece48f4bc3945d2e625864952950b2a663fa4a838c6b313e59d4b6f85df2ef64ab4973860d227e183ab6fcb49166a3efa79dcae51e762dd4bc3945d2c32542c7ff8afb0bbe41247d990dd0cce0af48878b352dbe5cc495295331fd2541c635989f23a62c34587960b27f2175c2b593dd2f92183a8cdd02911ca521c7ee9129238e61c43629303108e08cc15e967911ce466c24193b70dce5b64352951128122204acb5129a0522394a438fdd0d8a4c0c423967911ba44a43e385df116a239c0e294df07ea5ffcc288fa52f32449cb6790ef28ca1be4b4188df2eca6232a6fc8e7260659e489488b50bbe1f1c53091f514ea50b47938e0d24062b9c79d902911ca521c7ee8b752f0e517446e86c521fa211c608900d18c6323466f94df2052521c472920f260659e445a90dd0f8e3f74362884728b2113c29786772d9e3ebc4649119095e5dec94a92ad1c164634bc197b31d5a4d6427754df91be2bec8ee935329be5924ba298211b2e542c95295331fd2541c635989f189e22743d590530eb23b247ab87ab09022394814977b1cd64ab4c718ea69eaf5fc47ab98e32d8544a6a43900d18c640a44728fdd21fa29848fa8a75285a3c9c706920315ce3cec5ba978728ba3044b3c910f11ba0fb490788e722522d24aa2962d2fbe60847bb8cf30d8a4c0c4238c8d0f8e43742ef88b51f5e491c57d91dd26a602fcba28d97254a54cc7678b352e1a5df463595072f9a489466f8ee5229259bcc2387ab28865a5c8f788c91a2255dc74e98432f921364aab9098a27f120c89f577baef6552ca914f7787da552c7bb5119a606239445a87c72052211c46f957f089e14bc25786770ac644646eb98951c164fb47309143212d44a647283ed28f644a2b3cc8e500ee59e4b458fd3290e40a47ae93030f8e40a4b8088470d521b14c6b96d90aaa387c3718f9f25655a2ea4390291eba239c5ba8a6123ea29d4a168f272d165afcbc38ae72ca6578446e9353267e555459a950f191a59e45a59487260640a46088e7b2e2a5c0442386a921fa1b14bef8afb23ba1114b838cdf25e65b64ba28c4f286a1bacad890d32e7a48ccc0c8fa52a1651b4c37550fa90e59e447088e72a1e23941f69303290e08f4470813d11ce0edc3e3967911663a5481481c5057a483caf08195017e482c7bd8e532fa619ac257807b1d425e0c6f7950d1b3258fcab383c1078e1f048ca952521c20884a7c5195908e4654867550f91ba199c4728e95076e40a40e282bd047a483c98198712fb6466c24193b70db61bc4373947b095e543c7e996b31bde559c9d28e1f1d4e40e4b5495ecab2f4c0c42387c72b2d438e81488e5057a58fc3339303116623840ca917504fe09cc13e924b2792438ca4b931b30da181a871d0e32a3a) (q (ReplayFast.packedGroup 6 0x23940fb8233057a462447381c500fa01ec89793612b1e56b447080cb2c0a4c0c9b282cb05a61f0486e881d286e3e4492c8ee3265e024cb6e8dfca1bb421c47190292b1e521c8a788e503ee4c0c3e3884704660af48c4844f0f82624c981902921ba1b14a2c930f2f72570c37587252c12222c4488e6d1c853efe46f8afb1f7e4d4c0ca837f2a6a370c82297312cea4a94c4f953318d6486ca8397cd244a485cb37970d15ce199c9e4936501960b4c1198ecd04de5b4c09c8ee2a7933d4c9e483b92d0a6164ace84fb2da6062c8a6949702d243129b0d24b26c248b2843d08700ee2392843d4872052421cc459339316a546c47288e705de0bb4a9158b5a90e421c47280cb311662d4ab488e6b16b29848fa8b35316a487c53a942d1e4e3b4c99c938116ea5e1ca2e8c112052521cc49908711ca07dc64688c9118e201c40f881d2606211c3e393530196622c44e848106e6318c626957f116a177c9dc90532ab61d345739653283e5cacb98900123ba177c423844f0cee384c297904b217e5b5c31b96b920125f228eecafb23ba627c6358edb2a66486c47390d719e639acaf194e111c9578e5a495e32db652cc91897cd244a485c91b8c7920a21d543ab91e6aaff4ce447288e129c2239a99cc8e52606521c8439339103e55fa99cd029290e07dc06590873116239cab4933905a25cecb5082ef05da548a99cd0873116521c06588e72ad22324463881f103a233464688df089e4c0c42a93393126421cc459487019655a440f88df089e4c0c42a95ff2ab642dcaf9533995ce2dd4a168a75166a23845308af92a6a237c99c8b4b261262c4626989f1e4e4b7c8fa921f1da63cfc60897df1b2e318c6358edb2a665d14c5a92052aaa5b247678cdf313260247f087ab2052521c0fb80cb260612bc03e807b20f24f5cb02923125e6584ca1a81c1302a5242af9d1c70cce40a4a4381f7113a120498184af00fa01ecaf9912f27b242f4b505569a052521c0fb947b00fa4d9a83cd029290e07dc46f80cb312601f403d8fbd2c0a33ccb0997cd242e06f491b928d20f255a2843d08700ee2392843d0872606521c81488e503ee0fc4b51969711c2239ca70d48707e2030481481f700fa01ecb02912f2c2606f499794e11d414d9ea43936720514a3603e807b265e4a32843d893210e237c98187c728663fd4333844f10aa227424085512ab63e849bd970f2df615f497c87a71f25421e98187c72d2e421cb24948711ca01f403d912f11cd421e53088df14ea50b45738af916962cd4843946916ea62c4a279460ac9340a47ae88e505a2521c1f880cb03ee0dcc1b1973b2c25513ea4388e507e2032c81481f728f601f44739367838a44bcb50546191ce521c472946126cd626659a9898a6cf323453088df14ea2be4a168b4b26ce3134c4f944f2c92365c6318c6b1db654cc608974523ea2cd490f8f271da662d490295552d923b3ca4388e5312651a41f880cb16ea40a41b9944330165d8c9189351191a298446f88e114ea2be4a168b4b26ce3134c4f944f2c92365c6318c6b1db654cc608974523ea2cd490f8f271da662d490295552d923b3ca4380cb20520dcc6e588e520523ef466e535199e65f349129351242f485c8f98f3723e2436466f92389b97318c53088df14ea2be4a168b4b26ce3134c4f8c6b290e2394c49946907e22dd481481f7191a2cd4981836306463424a21980b2ec660249188dcb24764d4691b8c7718f24d4474c87a50f3e4202a21d48711ca0fc481481f706c6584cc4993030f8e50ccb9d94430d8a4ed4b5d9608b04310d4c10540ba90e4c0ca0595c2b133541cc4c91feb127624c6da88e52052521cb2383e911c6623c3d688e3290e2204a4090b9290e0fa481481f72a46037418096a111cd624ea4388e531260bfc1809522b127624c33388e5048a40a4a439303281636d4440886d1d4636d444197c73126521c47283e9027a376c333948701ae0fa481481f7227a239c93596a1037a548a6edc8e31bb6239a751c8e128123a8c4718f1b057a538cae588e69d4757fc8e38ea2af8f624c47297c72132239ac49cdb531264e04a4388e531120bfc1809522b11321f481488dd11ca521cc4497c710ea4c0c0fb80c1108e207495688c9118e2204a058245306e4de41c79263057a5d04257928705963dec47097f125125024857906712da555cb735263a90e2374472902926f20e3cc1b886d1102220c43a887d2f8e4c0c1b981f70182211cc44824507d2238c2408e6b24c6419c3d99189250e01fc1658e532772399cac4948d2fdd394e46e88e1079a394c0ca813d075a19ac6f1914b01fa3d7ac49cdb5119a36d443688811106521c981940b11ca09141f4881f103a624c1e6813d095e01ec03e905b075a61dca4388e5205223741b980cb11be09141f497c72606215403d807d20b652dc22781f72d0e120493187ad23124a1cc5b930f1c923c7ca2f866b1cd238048338f3d1c9561de471987711cd36d6a4390291b6a43949fe88e6a1cb521c47283e9205207dc872947b00fa416cba082bd2a8e36d4122925b11ce0edc7a9936104e23682872d54730e2238a92dd48711ca4c0ca05925b05fe0c04a91525ba90e23941f493032052035c0fb87c711ce5a840de96970cce471c47095c32a4644f492d5837a052521c0fb8367306d551e8148db511ca) (ReplayFast.packedGroup 5 0xbacc2d96a11fce6044470982111c653844725821895e2374333982123063d3c44e88dd0a36199c84394872d56181440c88032691460e471889d2305604684387bb26066044a049032a8e751cc46f908711c61d2444e930311664c6c7e985e9315951ce46f908728e64b9446e547391be51cc81494872806421c257949ea8e74c0c84388df290e51cc40e88e3210e4c0c459889d0e921f1ca9796112e02502a843d08720523d74a4788dd30e2238a843d08725be57fc6278a6123ea2cd490f948f15ca3cc4769930311ba3e5c9c08b752f0e443ca169029290e239403b8a75283e58b4b9892a518c640348fe9619191a54cc76784af03ee08cc15e9287291a5d0416582d3241e624ca3d86671fea239c57d836d30b644bc679983719be59ec7f0956721fe568c8f891d11a224524a838c6b313e474c5868b0f2c164fe40958f6524d260947ea5567a606559c80552df966a2984a478ae51e622d2c96f88e1210e403460891f5243e3b4c46e989318c6521c81488e5191a56b40fb83f100ee2dd4ba0947b241e29d4b2993832f0e47f472e87c105a60b2c257942d2fbe43f495088e5291e61d446e52a1989e5cc495295331d9e3fd446f8afb2542627c635950711ce44bcc2d983719e65f3490b92252cde5a14241847b28ca369c1dd95cd20895a16c499303095e199cc10968509e6402c87f8f3723e247446888cdf22914116822970c9feb4c0c46e8ff510aa199c2a891c72eb611d421d9685233a13ccb4c55ffa91e2374c49889d0bbe4c0c45a95ff0f8e22348e3943ea10f523c46e987111c5523e814948f210e3d74471548fa91e622c84388e3290e40a48a788e5290e40a44738f8911be616c84388e326ca071479381f704660af4943807f291a0dcc98180cb0f8e211c2ef88b52e8251ec90782d3059644bc9b086c52afa49ec471948720520dcc23d8ec92dae0a64ace83b91ea549ee93d972f1fca3e447714f8991ce3c9c814948711ca07dc84388e304660af4943807f291a4c0c3e38847116a14bc22786771f123e4434f93c12b063b8e8148233290e0dcca3d920f1dc63ef489780932ea63e32a47d8931e4e177c98188b5210e238ca43902911ca07dc11982bd0f8e2244925948f11ce3d4c12c9893260622d4a43902906e61f1c47385df1122238cba0947b241e52749b04f27a90e3c9c1f888e4a42f489490b4f27a10e238c81488e7038a29848fa8b35243e521c8a78a75285a3c9c76988e503ee08cc15e918905960b4c257958f182232345a588e1201a313c1b9989318c6032cad6936500fa01ec7de8b752c0a44bc67991fd2f0e58649b08fbf2052421c471948706e6))) (q (ReplayFast.packedGroup 3 0x483c897556da606421c45987c71e063b44a39902911ca0af4a4381f7038a2234ab6963f251a09ec8c050e391ba40a4a43908711ca07dcc3994730466438ab5ad4732052521c47281f72d693cbe7979086a6cf521c473947320520edcc39908711ca07dc8ba5873a90e61cc1f888e4b0e761cc46e9487019640a4a3988e503ee51ec03e936711cd51cea39807711c951cea3996a1290e549c1c8902903de035c47283f100fa01ecb0288e6aa4f421c47188e52a4e3c1472688dcad4351ccb50948701ae40a41f5944511cd5a8647196a10e92421ab50d303210e1aa44729029290e07dc1f5947301ae238c240884711ce) (q (ReplayFast.packedGroup 2 0x521cb5a83f111c95ad6b5a94731eba40a2b5ad6b5210e4c0caaf88df11ce4d9ca39948720522394c2d9710a60723844739303210e4d9c797970121c6421ca4388e52052239c0fb98731e06492c8ba4f03a90e4d9c473908711ca3cbc981970111661f1c814985b1e063b44a3d95c31d5e4a32a3dd47b2ada) (ReplayFast.packedGroup 0 0x521c03988e4a90f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400a00000200000a000000000000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400a00000200000a000000000000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400a00000200000a000000000000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 157, 159, 181, 205, 207, 218, 228, 235, 243] 0x808100400a00000200000a000000000000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
