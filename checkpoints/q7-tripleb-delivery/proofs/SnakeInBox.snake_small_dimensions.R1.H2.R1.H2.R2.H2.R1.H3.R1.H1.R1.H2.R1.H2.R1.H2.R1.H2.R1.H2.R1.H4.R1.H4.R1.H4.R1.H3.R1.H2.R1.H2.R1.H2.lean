import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de33c5788f)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc4d82302)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb4561234)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b42682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8c5)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d633c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x121812)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb215c2a853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4768b1)) (.fork (leaf 0x13224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdb5af24a)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae34c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8569236)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2022043c871) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16a2744a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x122894)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c631c61883)) (.fork (leaf 0x1c619c32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e638c69873)) (.fork (leaf 0x19623445883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6565234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xce595242)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c32863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdc5b1360)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xca58d240)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd95ab248)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb255d2b8)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744681d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c437831) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5563234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd4da2246)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be36c678cb)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcd593242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3d479873)) (.fork (leaf 0x19224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb035e)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b61742d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16224447889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0xea1b432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b817) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb956b236)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x12622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb155b2b4)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd159b244)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdedb624c)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1151c7)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x7)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11b806)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043f879) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2644a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1a433847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2f45089d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcf597242)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631461883)) (.fork (leaf 0xce19431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10613f) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x11e23445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdcdb2362)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16228448889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x13683c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf616c1d81b)) (.fork (leaf 0x1422744d88d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcb58f240)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10aa13) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x117197) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778d1)) (.fork (leaf 0x18624c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12581a)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10c16f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb355f2bc)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc3583b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe61ac33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc3d802fe)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744888d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62cc51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb4d62234)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be35c678c7)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x121892)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644b889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15224444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdbdb024a)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb8d6a236)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043c861) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb0d5a2b2)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2744a88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd0d9a244)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13623c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12681c)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1c7)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x85)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb6d66234)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c234467851)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3945686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xced96242)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0xe619c32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16224446889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xee19c2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x114197) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x14624c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd9dac248)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x138840))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0xf21d432835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc357f2fc)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a2344580d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x12781e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2d857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb5d64234)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b616c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac678cb)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcdd94242)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644a889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15226444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b124a)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6604c)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2744c895) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x144681286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b724c)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x105159) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1181c7)) (.fork (leaf 0xea1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x87)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb7d68236)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1181f7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728e3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x122814)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b616c2984b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1131a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4768d1)) (.fork (leaf 0x18628c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11a804)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x123816)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1c5)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc4581300)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2222871ca4b10f94386527871ca1bf293c32c50dd949a02ca86dca4d00b143664a08b251289435e508863d0fa543564ac89671289434e52880ad08ae042a868c8eb219f259c49f50cd8f222c043c750cb876e41b2864c7950e1a1dca863d0770c6a238431450c5821e2942861cd4920f6352a7a2ca5102163d1408850c19322264c83750bf835a1dd285eca5706da3d3c1ba50bb94a61dcc57e8770a1730e841fb831d07dd42de5d78bb11ff318fc04c8a58a12f19540588a54a12330cc83c8c34a127314462990a18e36059452a509d98822a9c621509998da31bc84ac18d0e72294a851cc5f21023182859cc1f183a2a7c5f94ff7980e040460450b5a16a30646038c09215242d4856909f18323fdc5e48bd917d642d484f90ab18323fdc60d8bff18022fcc5f38bd721662f1a854cbdd15362f7a7fbcc09180e2efc5478bc0a16b42d47fb909f17b642b45e690a9177a42945d690a3212a426484e90a12126424478e8f1b167942468488b4aa127424c5ac50a1a1422d8a84ed09d16e1426684c8b80a12b42545c850a3a1462e7a7fbd09f215a42ac85290a717de2fc45ee8bdf17b22f245e58bbf17822ee45d38b991fee426c84b8b7916f62dd45b48ff916cd3fde5c48b83170a04147fb50b5a13e42b48558c03180a2fcc8588beb17b22f2c859cbb7175e2a1c5d850b197e62f7454b8bdea15f42bc5b2907516cd42be84b8b689fef1b34528509f979e41fc5e850ada15642a45dd50aba15642b484f909b212e2e2c5c68b8516f22dec5ba8b691fee2d9a856d0a7173542ae8528ba8a15342a485390a3173942a68528baaa14f2e4c83e8b94a14b2e8483b8ba2a147425484f8b8ea12b426484a8b7ea133427484c8b6ea13b428484e8b60a14342848518f1b1e322cea851d091169142868498b56a13f425484d8b7ca12b426484a8b6ca133427484c8b5ea13b427484f8f191e2e2ce284fd091168d42768498b54a137425484b8b6aa12b426484a8b5ca133426484d8f171e2a2cda84dd091168942668498b52a12f42545ad909721323c4c7888b32a13342445a05097a1262d3a84ad095212e3c547898b34a12f42445a1509596a2424e5268b4ca123292459f508f80122bec005508d80122be4005508b80122bdc005508980122bd4005508780122bac005508580122b340055083800a29dc0035081800a29d4003507f800a29cc003507d800a29c4003507b800229bc0015079800229b40015077800229ac0015075800229a40015073949e292c5315071949a2924530506f9496293c52f506d9492293452e506b948a002a834ca410015419e51f800aa0cb28dc0055063946a002a830ca330015417e518800aa0bb2784005505b93be002a82cc9dd0015415e4c2800aa0ab260c00550539302002a828c97f0015413e4be800aa09b225c003504b912a001a824c893000d411e4488006a08b21cc001504390e2000a820c86f000540fe4368002a07b21ac001503b90ce002a81cc865001540de3968006a06b1cac00350338e52001a818c727000d40be3928006a05b1c8c003502b8e06000a814c7010005409e37f8002a04b19bc00350238cda001a810c66b000d407e3348006a03b199c003501b8cca001a80cc663000d405e3308006a02b197c00350138c4e000a808c6250005403e3118002a01b1884003500b8c3e001a804c61d000d401e30d8006a00b186400350038c2e001a800c615000d3ffe30980069ffb17cc0014ffb8be2000a7fcc5ef00053fde2f680029feb001c2f580049fe7001c2f480049fe3001c2f380049fdf001c2f280049fdb001c2f180049fd7001c2f080049fd3000c2ef80009fcf000c2ee80009fcb000c2ed80009fc7000c2ec80009fc3000c2eb80009fbf000c2ea80009fbb00242e9800a9fb700242e8800a9fb300242e7800a9faf00242e6800a9fab17240044fd38b8e00227e8c5a900113f3e2d380089f9b16940044fcb8a8a00227e4c54300113f1e2a080089f8b14fc0044fc388ca00227e0c46300113efe23080089f7b117c0044fbb868200127dcc33f00093ede19e80049f6b0cec0024fb3867200127d8c33700093ebe19a80049f5b0ccc0024fab866200127d4c30900013e9e18380009f4b0c140004fa3860600027d0c30100013e7e17f80009f3b0bf40004f9b85f200227ccc2f700113e5e17a80089f2b0bcc0044f9382f200127c8c17700093e3e0ba80049f1b05cc0024f8b82e200127c4c16f00093e1e0b680049f0b05ac0024f8382d200127c0c16700093dfe09d80009efb04e40004f7b826e00027bcc13500013dde06480049eeb031c0024f73818a00127b8c0c300093dbe06080049edb02fc0024f6b817a00127b4c0bb00093d9e05c80049ecb02dc0024f63810200027b0c07f00013d7e03e80009ebb01ec0004f5b80f200027acc07700013d5e03a80009eab01c40024f5380de00127a8c06d00093d3e03580049e9b01a40024f4b80ce00127a4c06500093d1e03180049e8b01840024f4380be00127a0c02d00013cfe01580009e7b00a40004f3b804e000279cc02500013cde0028023000d3cd60028021000d3cce002801f000d3cc6002801d000d3cbe002801b000d3cb60028019000d3cae000801700053ca6000801500053c9e000801300053c96000801100053c8e000800f00053c86000800d0005) (ReplayFast.packedGroup 6 0x3ada8ccd1991dbe15d476e5199a332296a875ceff211a3c02954cf07211e3c22879d0f117da43cc94c90ad179143c687892a9216e43aa954d299178d4a9e6b4832f1acd4a9604a895314b14a8e12b8a54a54345948378899127d4a7e2349158a53b33cc1408cf4a537296c8c6916513e94a665df909717814a5e60e8c1f0df21bdc8395295811e020a949ca5b13f627f4479918ca52341cc83f9070a51f296c50787b913f54a36193835d06154a2e2fe8774a51341ec1a6830f06154a1e4dc8b2713654a1631b87d2a5073a5426d8e96a503261c4e289b6a4ff19d42fc85f4a4fb239c3198628a4f71c844bd888ca4f30e6c52b502194aa294432386db20421ffa93bc78b205a4034839527594b249d45958902a037294480d90230db549d647d8a58a05b1e1c816878aa4e70e741c99070a4e3215c38c8786a4df295c29090bca4d329542cd926924db295490f926b814a41c2934ca5502b64882933ce091c16474c4958a58a4cb1e1c3c590a1205a4382931c1ef035d498652d89f5165627ea865c3b32195497e1308a54a4bb3d947b48242a4b726cc58c89baa4b3158c52d525790a61b6292ac3e71f5e0fb2929c32d09714946529818b0a2206ca927c989131641ba926c76f14a5492e52886dd202e49263749072a46f295c132826704d641c41c7923714c9491e0fa81f720d9491652b8375217a129424e8fb91f1a41c2921cfad20e149065448246a47f099c0a48248a47b44bc838803b01f948ee103819d0b820b6c152523982c2095a91bca570a060e441ba523583ee020a919c89b114241ba918c50b08ea1272917c4cb099a41c2916c0d701b641b2915c5050a1e2992914ca5912022c84481501794a21b7480b86d8a44f0a9c1588acb1059489647e8a58a44715c42398568a443099c12f521f84ae09747c2921d84d241c290dc927125a41ca90cc4711361485e1218a83048d485628e8a56a427052c8b85211899a052c250520f899a052c25150e394ae296482588fd0636438a906c2e102fe4512905c761036a2acc0d752098a9e152c152520794a202a40728110a40b0c94265920389862ab425e51ad874646b2900c96112d6299a8ffc32508060fa28fec8f50d2e24fa8fdc6fb0dfa299a8fcc6330d7947de7c19070a2cb23d48b251f58062295a8f9c67f11ea25028cccedd1dbe46645098a58a3e33b942ce8ee6a3cb14ac8f251ef8f1e2bfc3c651b990a646e28f6c5850799476e4b791daa3d7329c65e51e999e609b467a51e792da252a8f2c32d0705478e0898a50a3c345b452d51df920a29628c7ca23231d47762708a64a3b7218452351d99d8e422476451d795860a9a8eaca5105b604528e9ce0907fa382a8e8c83705b245ea8e7c11514a1473642b885b2189472e1d18560a3930e8c2b151c794a22a2c0875097815e425c52851c59bba37c28e1ce51210e394a8e0c9d5137946de77491b6a37f11f42ae51bd95c615928ddc80314a946e641b86770e8246544165197a32e3bca8dbd1971de1469e8d38a58a2db11ac8b650278ace2b042ae5045a08a409a8dac2a9157e0a928d9c741137146c64bc860f232546be3398628a35b15c42b051ab83f2158a8d4c5770ac545b652d859322d9469e1e88ad307a546964ea89b4a3471e5c3c751a18e6e27544da519f8f2e1e6c533519ba112466a8cece95099e3a5a8cdc501098e148c2a351999dba161c76f51979dda422c7775193a32629428c8ca510c1e46428cac7d10f9e41ba8c2c8f12309464e36c8b0b0db5464652888530cee1b628c7ca2714cd46363e687cb20dd462e33f86bca313082c15251878e6e26f28c2c8ef20dd460e52a8803163e1fea8c0c67912da250a8bfc1ff054d45f63c38b150f1145ee4219146a2f3294c3b68b150ed545de3ab90cca04f409c8375175944228945335173910a22f28b8c4a115a6128a8b6ca5b03f245b28b7c1630a5a073a89ad13514b145b62b98564a2d723d43e6867f0c5145a625f8ad90981459e475896712914596479906ea2c71f2452d5161a11616aa8afc2e1055d45762b08a5aa2b70d2c1a2906ca2b312742528f8d099641c2898c3572261455e296852f0f0d45565088a58a2a7295451487f8a2a341e43e087070e09453e0b184b8a29b296c3e0914b942227da8a4c2bb03fe0aaa8a3c1f3055d45161578ac50551450e1fd83f720e145064fd8a5aa27f11ac2b4513d88fa44ee2c9855ca2672474899513992a22534533513787820f0c8365135a0962404899c91f20e544c61a7906ca25f046408d9070a25b02ac12b512b958e1f4a894ca1f14221592893c5950ab944962ae9123877a0eec836512194aa0984557825ca23f42843fa80a70b3e095a825ca5911fa412c480511d875a0ea4836511b87620ebc83650cf91aa433a88cc385071641c288bcf0f1e3d430e8618d54a22b430c6a95113a1863542888d0c31a9d443e8618d4ca147428c635510da14631a2885d0a318cd44268518c64a20f428c6315093a1263172882d09318b5440e8498c58a203424c62b50ffa1263152848d091187d43f68488c3ca1f7424461d50f9a12230e287bd091186d43d685a8c2ea1e7427c5ec50f1a13e2f5a877d09f17a943b684f8bd2a1d742ac5db50a5a14a2e9a874d0a51749429e8538b98a137429c5cb50af971242bc84d8b7aa1cf42bc5bb50e5949e)) (q (ReplayFast.packedGroup 6 0x43b68769299216e43a484d90e7256949ee4bc845b14a148de1349236a48741ec52b8375217a490c185527fa15e48cc837860b24fd4386850832f21c249ec87252bd8ae616242c292bca43f487c52a512594b6164489253f794b616548925235a0ee029c91a53f5a0f2064c0ae813ca7e70ae40a78246a5cf3824705926725cd4fc60c58ff6a7df41dc3178628a11b423452153eda0ee022c04153eb941e285450892db09494a3683d928ca7d341e4237814502794a2e529879925154f9e83b80cd014e020a91fca53138a1c4c3b9527da0ee49f2920c2670292490491f51ad94b60e8c2b891ad158a159a9f2d1ad14b54f8e5148a55145648e29f0d07524fd498e529803d24c54f7e83b80ab01054f7683b9234a4271334909522194aa055c91053dba0f60c3c236830aa7b341e40c8815f02794f5e8478a46a3b7423c8ed53d5a0ee46ba8d8d1b114a145ee41b917aa2d741dc8b550c9a192294a9e9c35106b243429e8d0f505d54f3e52d83bf224d4f3615d9146a797296c507898d13ed44f689e8a5aa7930fb456c83eea52b038483b80a9074a07f494a53c794a23d447a38114a78b3dc47b283eaa7870fc454683eaa7831afc58186c4a77f25045878948a77b0a9c55a82aaa77710d4846850d0b5e17129dcd081099a05640e8814b02f54ede52981b3154606d29dac861211e275c4bb8a46a767296c2b38ac50ac1471e8e391e2a76341fc06553af8aca296a9d6c55d14b54eae2b38a5aa753200452a53a78ffa29529d2c7ff14a94e8e3fd8a54a7434214434539f8eea294a9cec3cd14b14e6e83d8874a11342244f1508ba11628e29ccd08d0b894e5e83f8670a72b240c52c539391fe296286ed09721b94e4683d830aa71f425c5278656a1bf425c86f538d920229629c5d07902794e261e58a58a70f0f3c52c538587a229629c1c3d514b14e068438466a6ff0f4c52c537da1021cba9bdd07701054de61b68a56a6ef41d4017537586d6295a9b9d08306854dc6840817aa6df06e4529536d8366294a9b5d07d00e54da60d78a52a6cf06d45295365836e294a9b1d0790e094d8612d8a54a6bf097452a535d84b229529add08505f54d6612f8a54a6af0dd452b535586e6295a9a9c36f14ad4d463b98a52a69f1db4529534da11a290a9a5c9fb14b54d264fa8a5aa68f27f452d534593f2296a9a1c9f714b54d060868a50a67f042c528533d8abe296a99dc6df14a14ce683b8628a66f1b8c52853358db22942999c6e114a14cc636d8a50a65f1b7452850a9a11e172a95cc4d109aa2992988c04114ad43ee87d9311184e42cc60e8c1f18521bbc5288c09181a2fdc95c8bdd01da2f7a852cbdd0d2a2f7a988d311214a302460390a9214a301c988932f25722fe45f090ed253242dc874909b256a439c5b98a7b16e942a65f98bf721524ae2997cbdd01aa2f7a996c1f326570b6c15853298362294a993c9530d0a4362992c35d06c641b2991c0e901c641b2990ca5105d20144085531f99421e74651531d873e450c1eb531b88ee41b298cd08f0b6e172a8b7cf551e9245ba98bc11114a14c56491892914cd4ad695a8b86a14b42946085199a3323b8a989d1991dc14c468528c12a16f42dc5d95299a5322f0a987c187031e432a986ca57007a3d541b7530b84d2099c52b9071062a48dc1ba530986a20d544ea89b0a60f295405682e925454c1607781fd25f54c0e4df89c3231d4c061228aa904914bfe29a852514c94bf66dc838d1b754bee83b83ad25294be6679880d19e94bde70489211c154bd6679880f19e94bce30789cf0f0d4bc67a290709f67295c1b68fb306dd4bbe3d581ef20e64bb68419070a5d734bc87a8d2ca5d334046818cf319ea339c5648cdea5cf249453352e58ff22952971c37114ad4b8652b92df86ea29e41b852dd86320f3296dc31914b14b6652a825f254613047b4922ea5af271494352d594b2450c969ca59073e10bc1ea52d181d616fc15852cf82c2213c52a52cd9416281453352cb94b6463c5338a0513f14b264ea923313614b1e18c8585093944ee89d8a5aa58b0c5426584a0a5870c642b8849ca583295405692bf8b364a8a95ec9f911b2296295dc18b05720ab28a9ca550ca6454a857c73d0e8641ba87ac2df05ce295442f8a509fef0afc15350b1842a084c836509f8ca61b62813d02714b542b60c582a6a1571d443a9906ea16b11cc284849ca4a714dc92950f1a0ea17d2879c74d0e8e41ba7bfcf7f1f5241b2848c8e111ba41ba849ca51218a2a3408a50a387f20fd4532509d92862ca449f52b7a56e4274851909321fa313c84890f321e242d485590ad213e30bc60e8c3117ba42c47fb8bdf183e1a6c5d84ff7976e2f2c7fb8bdf17ba307c60e8bbf178203fc3638a509fef2f645e38bd717da2ffc7fb8c14a1e343c45f390f521662fea879d0f5216643cc5ff8c17216a30c284ed09918f14ade6468c8b256e31ec84e8c7ca56f43f46259105221a429e84c8c76a1fb43f485390a5182e4adc8798c00a14f30b48528c11180e30246158c1f15423072852d2b717fa2fec85892b9a1de2f8a95bd0ef21e22fa2877d0ef256e4ae485290a7256a42ba95cd0b717694ade94c8bc4a56b2e0c3088b84a56734ec8428d3ca56335d48418d76a55f360c4538d84a55b4ab45288e4508b6390a956ce4312f23912955ceb5242a) (q (ReplayFast.packedGroup 6 0x16442ce9348a0b3264486090ab21e1415682a905914cd53fe1059484a9fb425c0549334a0b70cbc48a83e6a0b3416482d89b4a9f720cca7cc733105952d62b894b4a9ef294c9b68aa526dd53d652c831707ee4e0aa79c19d033e432aa78c6470dce1b92a77d0bd228553b63a4874520dd53ae0c3906ca9d3425c0569334a9cf114c0698428a9cb273c3cd878aa9c70b6415854e1917a23048239276a9bf1cfc39d906ea9bb11bc236906ca9b726542438a5aa9b3261c2c89026a9af050ca6ac15f27154f761db80d927b9534e3a594d193aa26c2a67d35315a24d52a66ca5504d202949b0526fa17a49bc4e58a52a99720cca64c7411059531e2c385712689521606f9484a98b16542d09348a987076c0ef9142a7eb081c9fa54c1941e4d0aa5fca59063212742528f8d25a952f652981d5297700f49db54b994aa4d64548925ea96f15dca5ac587268552ce3a089c513794c6e23a931aa963053c28d8319258e52be576849aa95b425c32783eaa9570c349c854a9806603740c09376a94f0cac9c854a582964d92a51c82d041652864288a54a93f296c2ca93ad0422083c836549d94ae00dca43549b86224e42a4cc1d103aa450aa4bc30f20da051423d820f292b05749c55493890a120c836549194a6146c0a7948fa6d22ac4994548d83a20754838548b812e4e72a44c0eb08a610a2a43ca570632146c9bc548585b20afc0bf82b0a7bb02ac04593dca907294c01e81d526cd4b5e3a092d6a903294c163947f82864ca2a3eca5b141a261c9a1547b806a066c9bb54798902518aa3bc36506ce41b2a3ac98d131e41baa39c98d28e322149cd546f914a24faa36ca5712aa110452c546b82924d92a34c31b14ad519e70b8e1923a637f46ef8de8a8cb13242c684c2a8c7166c0b084b8a8c339cc74550b79cca38e485b545f9c1e388aa2ecde51bfd4fee6f28df8a80736fc6ea51119b2a36a2958cd951b5d4ace95992b0a21f33e4686510b99f2344aa00d3f919c54a9e6668ce2a80f333467450f7a1ee32f2a07cc811931426684c8c92a82332046495413a81a3a64a098e84a81b4ab4a098e86a55b4ab4a0694111ccd4ab69568e74a81b503485b940f1c755036a05940d1c49502ea04940b1c215026a0294091bf55016a0294071bcd501697594051bad4bae95792eb1b814abe95792a71b554abe95794012216443c6af52afa55e365aa00d4012222500c6925401a7fe500468753ffa7fa4ffc67d53fda7f24ff467253f9a7f24fec66753f9a1ee4fe465f50f7a1fe43dc65450ffa13243fc64a5099a20e4264641545b9e463c8483a805322b600baa2cd07701ae02341048082a5230e7446488cf07264a42977c7a303ce4bba8d7c8f10c6241dc3e1864f235d515e431865ca8ab276c38f5453947a24c2a28ca3b11a5513e17882eea333117402e50eb8b46103a955c5a3016943be2e1805aa1fb43f48775299a1fa303494c92ab1849441e87e910721d6303a8ecd1d9233150768ec941ca8335064a0e544d9d223a92a25ce931d4551267488ea2a88f39b474054459cda39faa21ce2f213551067028e1ca87f381c70d543d9c0a386aa1dcddd1be550e66da8dcaa86f36dc6e554359b6a3732a19cdb71b9950c687c8da0a1873464861542f9a36430aa16ccf11a0950ae6778d04a85333c46835427998a3362a12ccc719b54ade95b8cb4a8474adc65950ef981a441a87ed0fd21de2f9287ecbe117f1445e77b9116a1f73bd488b51059dee3bea886cef51df55086a108c9ca14f508464d52b7a8424adc64f5109a2123212a10d421214e443488290fb21fa3132a10d1091911507e8848c86a22f3be488b51979dd6465a8cccedb2331507676c9198a6273b5c989541b9daa4c4a8ecceb323b1506675891d8a56b3abc95a54179d5a4ad2873ceab21cd505675490e6a82739c4956d4111cc5426e720909aa1d338fc87451c39c7a470c9568e4aa387470c72c5411a81e504471b92ad1c8d50468e18e54a81f3884a06ce0d281737dca04cde3280f374ca02cdbd25d7369c953d2af1b2543e66b290f8a203358c88051039ac2440a958cd5d22154abe88792af2562356c9538d6aa5634ac46bc52afa55e361a861cd2b218544566949114a227349c88952b39a464442887d403221e4acc69092eb1a614ace9598d3ea807342ca00ccf727ff33849fecccb27f732ec9fccca521ef324487fd09918fd441e6119298a1334aac84c910721fe311461090f6a133426463852ab981643ae5f08bf4a1db2dd487652a996e643b288bd117255243ac78252a9a5523c3288bd117255643ac78152aba5523c2a8ecd1d91d8a4aac75e51d9a3b23b3a95ad2b51d864aac75d52b5a3b23b32873d0e71d824aac75c50e7a3b23b2a84dd09b255a393a84dd1c31cb943a687492ad1c9943a68e18e5aa16f42dc9568e48a16f470c72b50f9a1f242dc9538d72a16f4ac46c050f9a55e363a880d10121f24a9c6b850f9a56235fa880d2af1b19440e8819101254e35ba880d2b11af9440e9578d8aa217442c88192a71ad9440e9588d7aa2174abc6c450c3a186442c9758d38a2174acc6a35115a22a442c9758d36a2174acc6a25113a226442c9758d34a2174acc6a15111a222442c9758d32a2174acc6a05109a212442c87d8c492205442684c8c74a5334a64884910121f2311a94cd09918e5) (ReplayFast.packedGroup 6 0x58f49fe5409ac7a55649549408a5d758f4954955925d6375284cd63d25524262b54d63d25524ffc68650f7a55258f487b50ffa55258f487f5107a55258f488350fda55258f487e53f9a55258f49fc8ce8a84f508ca135425a8465092a0cd0ed2831476687691d8a83b43b4a0e52b5a1da4ad2a0bd0ed282d511eb1f9446a88b58fca2250e9ac7643a284dd63b1c62426ab53d63f1cd15a96b1f8e6aad4719f4340906ead4319f434090c0ad3f05849c5569d85b64f32b4dc4ed242a26d2b4cc68b11ea24fab4bd06d21960cac1f35695906a59eab49d3291e9a4d92b48c191032a41b2b47ca59063210bc1cf939cad1b41c49178315093d5a2e1568a9d055d5a2633a874d21e15a1e0ce819f20d95a163a792c8ad0747a46805681937e270c533567794a64a2c2fe87992ced59fe40d881920e559f652982bf03164ca2b3dc8530e9620b2b3cc8e511ce41bab3bcb1124995246529803f058e5242b3aca59073e450c8d356739b724a446dd55f992a657e2b38ca57006a533ab37d0f510ae4d7ab36ccf304fe33d2b35c3ff080a2992b34c34d06a641b2b33ca59012e16149c4566594b61f24b31ca29269154a64ea95452a51598615d93bca357296c2ca91aaacbf296421991a6acbb307c3778c1ca16729646f091d32165596e52a859b02c64d72b2cc5c11289595e0cb82d90559595616d80d10555594eb1e92a921fe4c7c8f5565192a61a0c4a0564f930e4d1ab26c9671295592ea3483c91ff24892b24c14f2c9156ce2c295b2ac9300fc28d81baac8f1ee43df8a55041a591616c82aea56f465ca0d91b72c714e8e9d18b1b25c958de2df9260ac87113c1cf83e6a8474aa4a119643191e5904b1b92b6ac87429c95b5641ab3231eab1fce5f29b63982954cc4102a2310a876c9d51d7d58f6b1e90ed0bfe4aa2b1eca5314ae4aa402190ecac7738d4aef8e32ac733bf488b5637a2125082b1ac68b0c9a4ce2aaec0d105c25572b19c18b2c6314ac27f562f92da57cab16d31f18f958ae196852b097158a652980330a16589e0a79328ac4b1c5c3d1878eac4701248fa9376ac4314e429689b4ac3f065c0cc89b2a94b0744a52561d888e10a2a7ad46d08664efaa9bc0d12a6d566eacd94f520e1586e84b865307d5586683790f32c2f1a3c30490f0ac2b0c941fb93c2ac2701444b68a50ac2310cc214560f865a113c1f8560d8d161a3c837560b930e27fab04c9d51179581e0199376a00340048049330ac0b296c5149344ac073fe431e937eaa4b29543239524ac031934a8f55ff8dd61bb453355fd94a21b9c3239336abf72964a3495f98c7a4892afbcb0323bd41368269049272557d652890730c0a492aaf9c9d50c1e43cca70533b94a21b9c323933aabe347d40239376abdf14b427f53d58c9a4f52ab7ca272add57b64d69348abd7065caf4c2e12369579e28d921514a642bc4da55e586225782af1c9d50c1e22f2af0c3292721577eaef844114ad577e4af8a58abbb00dc9bb55db94a2194c8c955d9a05e1e22aebd22f22d1551e04f9546abab1bcc3788a66aaa74054aa955d3857e062c15455d18972130419295cf9f2241c2ae6c7950e2e4332ae5d0a1219957262c98568ab8f029ca2c554385b2550aae2c35114ad56362cd958cab872894ab755c18f2a41caadfc7970f1556f691784a0ab77467474f55b986a60d34ab355b790ee4e6aadac39d26e956ce04b9578ab1b0cbcac65015a03a405499855b19d123a6aad7c159099a45a2ad6ccf3102233d2ad5d31f195556a628b9298ab4f54e42bc9160a53315fc9cc50b39bd237f470950fda1fa42cc94c55a586a60d34ab155a39b3236b2ad0cca10f5e328aacfc70d21af20f486b559d935a4d0aacdca5901260fec8d355999942076465155979c121024705559594a641c4a46803929ed564ea9e924cab23167c2c99344ab1f12f456b84c0ab1b54e425e558b94a25626056933eab0f43049a15585a21a43eaac1cca10f56328aac0c59d0b224d12abfccc919a155f652a87170f1e40d48dd557b94aa1c5c9d490350f1d55e60a78240aaef15cc2b455758c1a4302ab9c2e10551407e679881319e9486e704921b1c154096812901f271955c60a784a2aadf27449eb556d865612e2ab5c2d305ca54e2ab4c36106b641b2ab3c207041241b2ab2c2d30551558e0fd81fd20d9558605093b0aabf230459188c2aabb0afc0bf82a8aab732843d18ca2aab3355ca348d58aa731324a9c555785860adc532554b900a552aaaac60f14a1554e80d938caaa34d8c837554f8656480aaa6ca5105c24cfaaa5c80b14cd55267008e16aa8f02149bd55459fde3fac8019276aa87065c152554185b646227e3cfc714c954fe44188c4aa7b27044e38a66aa7739ec7468e9eaa73131c5325537857e4832a9acfc7097154ce4049072aa630b8c532552f85b62942a96c7310e6a41baa95ccd119cd549ea938b232a53181c4ea88c2aa4f181c4ea88c0aa4b20249d25523898e149c260552194a225cc52886530c1e4cd2a8fc631267154761528ab30555546e52a8717100e4ea2a8cca510dce192499d551794b607fca8ac5772679544e31e883d0d79544639b874f1fee294aa87c83729f1543652a859b02c64c1aa85ca5101d60b6c99f5509919a232c533550794ae144401f9378aa0b4d84555935eaa0741bca7690f0aa03)))) (q (q (ReplayFast.packedGroup 6 0x503ea0f940eb07f18cc328916ab07b254c33c8944b07729440509316b0730e7cb0758379e663cb48a157fdaffa29529d1d3a314a960d63e187c130672294451906ea68329448f18a99268160c68f990c0b05f28449a2582d94524d127e4cfc914c960ae23f848120d960a63df9342b04f283452d58258d0a608e42787c92a1d608671590e8a29b296c4c9914cb03f183c3c3581d80aa4ddac0dc51f2731606615e82b314c9605e83790f30e321ed4c03581594b62294c09d0c126915786a4995e0b01f603c52d5811930e28349a3580f91b228443dc9604b01b03c4836580b8bfe4de2c04c0df01f9601e3859362b00b5a242fd9378ad131824b445801b002578ac01ca5b0b7e4962c00c8852be55ffe3cc878caffb0b6c89057fb94364d32bfcd0f52a39572610595c8afef454483757f58b7e5e12bf9c47908f641b2bf8c5f721e15fbe077937aafdb0384073906cafd7294498b8a7f23c55fa6927925aa887510ca2257e79b223662b03c0cf0302581abf2d7bb24f22992bf1d0ff21ee47acacc8c8eafc3254c52c57df92a625128e7ca51262e2a048e757dd9eca3da412257db9c265f66b538e2723855f5e1a48a56afab04943778a50aa0b541452a57d39ee23ddc1224f6d9eda3dcc12257d19e6a3cb452a82db243d5f3e3608afd0d855f363cc95c0af8f1d0441b97c710595f2e428882caf933ce48f157c78f8e1f1483757c5983e3074092965d14a15ecebda894112a65ecabe1c89d12da24fabe0ca1926995efe44e9784a4f336e493c8dbaaf7b493c43c939aaf7736ec6dc839714ad5ee66dc8adf1b75517ea2f90b6af6b238cbda57b7a13a5ed61d18a58af670e8c52c57b194b64cf457393aeaf5f49ccbd6c96d2f57183c460553f92ce54fabd4ca5112da4cd2bd3c96d2f4b254c4a5536f94a64dbc53e9364af475a4407695e8a74b4e9458993a6af431a1c5ef90fd1812301cb2e80d117e6441abcfca5105b64c5abbac67f0c621edcbba579d830a0624836579ba1e626c2bccc3a314b2238c99357979f6e41c2bcad22f1edf09047b78246af27295466e92f919ce33f2a9dc52d097e2b64b9b5639a8623454a1c9115238a4404a1e8d9d288636c4a228dc72892376ca0c8ded232e3804b1c8e17236e38aca0d90e9282e5a94a9d57919eea4f22bc7c96d14a15e368688b0d22cd5e2e01c978983aa06eabc3c31529195e164a48b0d127d57e650895f8af0757e452c5781a182228c9cd53d790c24f5aab0d12f2ac14876133921caeff0eacbbec5770ad15dee25c8fb109815de63ca87170f1d5dde47488ed20dd5dd6476865126714bd66798cf525ea20545335773833e3c841ab80352ec55dc601a9378aedf161418b929ea573047408f92b9225d4ba668192e919ba339abb6c3a30b2a488abb5c2ad152a0a92bb4c3270742526abb3ca5505b609ac2c780ad26bd5d960739376aec741b49169376aec31834bafc7352ebb17e4878575ba4f625b47a25759ab5a407c839575791be5d564a98940aea71cd49f0523994aa166c91c5751828606eaba7c0e12e8d477674a8e9725064772b3fccf32cfe33d2ba6ca53057e4db2ba5ca5725c62b3c9a95721ae42142452b52dda8da254c52b92dd14b15d260f481ed14c95d1e054937aae8b0334067906cae8710ec532530d9f664c348385741ad4a39eab9fc31320e15cf65679384ae7718e483957398a5a12e2b9bc52d09815cd634c869720dd5cce99f8a9326815cc63e48a2913fd5cbe19793c2ae5b22649cd8885110e4f0ab95c87920dd5ca61f68ad507d547de9b2969323ed5c9e52c9383150a4e1ab92c31720e15c86b908a56ae4702b41f6571d94a61444b8e5721a99e00ec985571fa0fa100c838571d807e4ca2b8dd12f21255c669ca9469028e1272b8bc147048140be817878cae2b296443c8a0d23bd4b7e7da8fb725bd5c4e52b831924895c468688967113e4a82b87ca5526b22a2c9b0570d82865c2e1638240ae1307a40f690a2ae0f3d0c8495705a1ea213c52a80ad25455c0e3999350ae033d447a59366adff052c26684a6adfb02549c256fba18a3d9c99f56f9ade63d14b7bd25520e15bd66d28dc51b224442b79ca510232028c98b55d38b82037cae956f1909a56fab77c39f01be113cb0856ed9942328c0f381ef20e15bae22b96e9815a0f9a924c6e724915b9e52b83190a124de2b72d3291f124db2b71ca51265e2c1499956e184823e2c12256df94ae0c4c9ab56dda14212f2b6dc60f265d5b6608e811f14c95b5e09f96d582aa4e2ab69c3a1065652aab68cfbb20e15b3e42994faad9b2274b5656cb8a124b1ab64c4cb2d8f0c5424d56c59ee63db411f56c394a6053cb60c0372d7f062499456bd887e295ab5dc22d04521272b5cc5732b915ade2df947cad6b295c9ba8add26a95ac652c96b127115ace52c80972cce1614b58cae127395abe2bb939cad5b25b4348893ead57420483955fb94b22844afd55f794b257dc9c9540dac7658fcb1e955925525032a21d63b288542deb1f963b216d50568769414a55b4aa4b1f963b2c7a55649568e8aa38758ec8e1541fa552507a959d5592565440eaac9102a7ff4aa4b1e93ff1a254406aac9100a8635564a1850a7a552429a884d2a9221150869549420a80b58f4aac92a9280a37e2957d2a92ab258f49575401a55258f4a0053fda552) (ReplayFast.packedGroup 6 0x295452982b932a565beaf188c730a60e349ba57a78cf25e9acb6c679129565ae90a8fe730a66582cb4c59b31a9659e52c907122860c4c9bf5965aace2952cb1c2012685658652b860f13aa578c4638347071a4d5acafc59d0b224d1acaed239040e2952cadd06d028a6542bd7d07107165ebacacc589268d655e30788f31fce614c197888507f60e7ccab8a5510ae5ea422980a307dd655e2cd80a507d55aaeb559070b2ab1094adc82a4b2a7295c529936d2dca5a2cadc930cb2a353749179170b29f3f944c9979ab29b1d2c429878ab297275487989bcb29351b444e9180b28f10fc52c5945a636142427f594385b20a92ca0c0e900a24dda819c71526c640cc3c9552181d6616ca90593f92da5382c9ec1ff057661bac9dc56f273164e69c59937a2464572c9aca51326702b4bcf579b93aa5e6ac98c3a711c62962b1cd42119ae50b467590c32afe58e27aecf5d1ec20f9ac97c3f11ed60f9ac96c5910b3a4d2ac95d0cb20da51dca535929885e0e7c2145927a2ca41e4bb45925873e0e9c86c514b94b6237c8a5592394a2015caa65921829e0ae4ab1808f0481647e7f48fe50c1e626ac03c98b300d647610283bd01524fb2c8dc14d099a128ac8cd2f71be955fe68092e925f255fac8bc98b25ad6456acb921b20fa48bac89c5730b220ed40ff8568b2231614120590fa42a265ca6d849cb21b51b421b843f128255ee46f8a58afff181cbff5543acae2a54aa1557d94aa55f4584957ab21732843d88ca2b213183c429902cb20f36e44678dbab20b47a467e5521aa42215c5285903913e183445e59018c0e1e643c557119fc23f7c34c9710ae775cec52c58ff8bf241bac7ed08320e563ee3df96ceb1f3024407e4f8594aa0b6c9af8f85254563de1338246b1eb3e3425258f38c9e4cd2b9dd73b2269622e52c891d311563c616d92a2aaa33f847f287310e121c64aa858ef94a2295405082db23aa63b67b9935eb1d70284be8573982c65ce2c74c26b04ca2992c73c0a1239d431e3e190c6b1cb1d3c39b986f0572294ac71c64527dd638652a826702b65c3ac6fc7c10f8641baa93d0f505554df638688070f2a4df2aa2d5452a4d5d0e2229742b1bb54bca8e5167913a459ac6dca0d2c15433e44e90ceb1b314dc8a758d794b662349a458d5815a114c1f3587f94b6261cc3f54219a3e615c68e5447a88e5084c698c96a843508465758d39942328c55d8c8eb1a337446e783a711c62962aa8d4752aa1633e42b98b4b19b544c0c58a52b1970ae4075818b2659632680490729f3309047cc8242b18f16242a4934ab18b07d4240969eb187025c163824131832af411f54a1a1ea0ac48da81f3294162fe2148439085a29927d5cfab1f5e4dfac5eca5b1402593a8a7c593229d62ee344868d20dd62e60eb81d314c962de3199338b16b03ac52858b3a0e2487404a97dd9eda5f4ebe997dd276162c64dd8b17136162be2e08197056162b652884531e89494e9298537065a2bb425d58ab94ae10bc18c90bcab3331f4a078a53195632b4acc8c8f282162a606f82bf23ad629e87a82db2aaa1e2a8ebd1d70551629652c895527195d568489754b1470e8cbda975514b1628615c9563054d627e529814903ce4d92c4ed85922ca24fac4dd0f30f0d538e0f994e2a993214433b94c8b13342ac42898978cee20b2c4ace131c2a4bdc6fa93fab12727548c35891b11a49ec5729784b11f294c3ca870f26a161cec3990f0b11b0e9c46f8a58b11721ecafb53e19fc64f82c44d2332ec1621e21a8a64b10b0aec06f82a6b10759e4bde588188fe1204c0655db94a225ccaed587f91be61b2c3ec0eb2bd561ee0ee81e1228561e64758969127d4f8685793e0b0ef33cc13d8cf4b0eb29649bf8a89270561ce0218a56b0e3228c452918cb0df0a9c54c82acb0db2834c33542994b615ccbd8542da85a50a46798cf519d6337c5648cdcb0d75fcc2b893b2a03b1afc80e86bcb0d30aec0ff82b0b0cf296c9a18b1f268d59160cb9644b0cb1a2434690c0b0c7051c9ec510394a2301c85290fcad4b402c8019332ae3348a4b8c52f194a2432c229925525e13d36250936526523d34917509ba1365a92a22d09b2889444e8899102a14f429c6575447a84232c2b52d6a5288d6186b528e7ca1f3470c7078e28a2034404aac90f91b45617e8808d9ead4f44046ce51c3a3865a9a874ce2d21d16036077980ca17f17fc85f585da3a6296490d87a90f4a4b9ac2dc0ed0cf62942c2cc0ed0d2a2942c2bc2cb1086294ac2ac0ed0d262942c0bd24f302d578679495e0af7b3f9cbde58539fd2264491994692735558679a9560b0a30aecab182aaaed34c94836931b2ed15a5633b9694abcf1424af3584f8b820aec06f819729c55366a6d94d8b09b113c93d8457307a2942af2c35b07525792bccc3b52f31522e52c858529154f5e4e993d6a94b5294529564fac9e296ab24c2c72c9154463a59510a0b7167482d584b8a12146c90a8a530e824a1aa7fc5bf29fd6126a348999029e162424e547391de51caa6bc17d29ad51ee1ab947aa93711b4195949aac0f0144b0352dfa5be295ab69c34f08fe5b4aba9c6092ea5611e4649273119e5aaa946c47507420c449465845841203bc1db93deab8725c4ae155a9887a56a2c21c46d07660cac94454cfa99e295ac20c201212a20ac15255abab56)) (q (ReplayFast.packedGroup 6 0x7cca5b82ad1f3a294c0f982b924820e8c2d685b524aa0fb4b8498b29f3b4d247ce80ad05b60cacbf687f724713e7699c8ff904825ac40a18f9d2fd954d6a5a953501ce5372c5ed4d305b627544d8874f3162451c529597594a600f49db8f471ea24d02a9aca5714b20c6424e814b028a5fb41d08fa132c2490ab8aca53050a16b42da974926d965a6b0697c2b2c7658c1f35849a4264552cb1cae107d1451e15c9146b2df264492d94d313aa62c47f38fe92d0a65bc5289963309265a2b96cf7320e1655ecab9348b2bf450ccaf9070b0930b6c90a8a5311e641ec7f18fe9057207cc1579859313a5fb486890d924f6050c4a9969326ca02b452c81610b36098c7c7921d2286657e19283e8b2d3295ccb1996f14a2264492d89d53162294ca698fe71fd25a14cb482b903fe61bc2a685510aae16b42aa85b532be07fc52a921511e626447f18fe713d62794c2497812e5a0cbc442978524f625ac4b083e7212e5c545068a012d022964842884921464b9485095352db95c5652994b12bf25ebacafc1ff14ae485452988f32f0a5e3493d995f03fe294c15c8a57242a23cc4c8971503fe294c15c8a57242a41ec94a997522aa053cb49571594b2254c43c9715244a62f4b968403080e10042048ff92dc241c401e9700b2bf52c4bd7814f32bd5c06ba493b6b2eb294cb7296d7006e41b2b84ca53007a5c249db5955a1665f62cafc8f314b257e4a348879093945568a1961507da028c838596993222754c588fe71fd25a1492d996914a60ae452b921520f65b0cab1596994aa23cc4c898670b12295c90a8a5332d24552c24c589242a294c4cc9155a9624554bd7596994aa2674c335963b2de29444c8925b242a2754c588a5329a63f9c7f49685136223cc83d8a5732c616fc2359912b2c7658c15c96f714aa619ccb4921530ce28a44cc9848b2d316244cc99692f5e5b0cab156f785b661060f9968ab2d3294407588f31322114ccb4914b142208043dc934714aa168416d80ad2f3e3e147a2984126be1084b7b596994a2114ca348a57242a294c479899120f62964217996932be6554c33858913324b4c1ef997125aa00f4cba9374b2ab295c2178a5108a603ac52a82db015a65549e2950b26f23e1479c9566b2d3264452b842f073e294422980eb14a623cc83d995f32d264bc1f883e727960fd4054970126fe41b2b7bcf732ded65d67a499739ea64d02cb8c14b099a126a9bfd6692939658e52b88f3132241ec7f18fe72f022214cb1937eb2d303ac3dc8a5505b602b4cb29840b2c7295c52982b92d854dfe5288a5326fe1084cb1832f14a2657ccb498d514b229545089866b2c70ae4ab1968b05b62954c3385892f5e283452c929520da050cb4993651ede091c7c7973f25a94dfe52880eb3142294abd7ca530572053c9f9969326ca3dbc7c7922f2d8e41c2afcd5f914b165a6caf8a5108a60cbc075839f2e5e64bcc6a83e707ea2954054986720da283cb8051db828a1272cb0d39d1ee24e0ac5eca590c7a62f2b80ca5114a63c8c0a2846f32b65c048b89693058255ac8628f471e864d9acb5c16127d1470ea1091c325525564b1e940b1c51444ea109112a56750849595115a8424452a17d421285d430ea1090c2a55f508495752eba8424baa9e2ca5108a60e7ccb6c0ad27923d148a154af8b0a053c24d8aed09396126a3493470b1261240a794aeae03294ccad906d028a5c02cafd501163a657ac5ed8bd14b165be4b688f332de51b4cb6596fb2de4f144ea89913162294c52b804324b6183c4b68fe71fd25a14a6988f320f665ac442867912961aaccb0909726661b9405691dab2c35e9c52c832f14ae485452989d532c265a47d993532f5e0ae4b7258bd942248928edc85714a965be4b688f32f094f164ea899124b6534cc588fe71fd25a149e2996eb2cb106c21083e6a78b425c307896d14a623cc4c8907b13aa5e9cbc2867914b2252c52b946d12ae65ac1978885073e65849e2803732ca16742c891db268e0fec2c480952709476e33c9097242a294c2ce95010b22166c8ed8201268e29542c4864710ae1f9415c94b1260a5a2c4df98bd20da57fc0a1932f26ca0b849bf5965af0a0e7c1f3841d083662829e2d21514a62754cb48a5714a63ecc9a997af05725b929bfd2ef0f1165861a98425084e6282cabcb1d268d65a61cf83fb07de1064a435953940257facb7c8f32f4e25b4479996f28da65b2cb7c96d1322534c92d88f332de654ccb48a5912da485447989911e5a3ccc33c995714ae6584442839f25aa0fec2c4937f065e657c9e25969b2d62214307896d13aa62c4529832f110265a44408a590c1e25b44ea98b114a63f9c7f4968520f63fe407c867914ae00dc01e996524924204838914306264b4c2c48ff914b2295c01f803d0cf22a2496a908124924ccc37286c501d643d4c2b914532c65a2acb2c6e50d8a43d442b985732ca5a2acb4ca59073e19e452b803d32ce420492493330dca215ccb48a54b2a725b44799784b2df25b447997850c1e25b44c8925b242a3f9c7f4968513aa62c4a6988f30cf2295ccb78a5714b2183c4b688f3132227547968f3332ae4de41a3841f083222f41978885325e4b542ce859132b165becb78a570cf2183c4b6907b1102654c52b8a5306a6109421398a0b2a73ecc9a997af2102492437290f510ae) (q (ReplayFast.packedGroup 6 0x3e4c83859df90a21ecca6557979eea3d4cbcb59dd8c9a66d2cedcf8f0491676680b993eb3af295c28d9374b3ab296c46f982eb3a7053cc8859d1af723692ce7cee50b3a3b9aa12d9c519865092974cced25d14f8e528845505b6542c029906d2ace4f8ac3dd0a10b3a563aa61d4c330f6428ace6d4ed10a620b2ce5c27f04f641c2ce4c1ff2851671e52c88d512a64e32ce2ccb7040232e2b41ca5519be33acb4159c394b60ed42ca997eb30f3f843069986b2ff296ccbf93acb383129455484a0b37f487498059818b2a6602cded32314a166ee01e838b2e9566e62df9346b36f5d0474659b59132227c83759b394b616549f259b1b34e4de2bb8c43f2ee166be16d97ed055553ae0c794eab35b294c0c582b92d266676920999cb357443c95959a9a3ea5d2acd3c5ff0086294aa2cc0ab074a5162cd2c2c12b51668e02186bcb3430c649ab599f8d06227cbb0599da43a41c404a8248b3370fbc54883f0b3330d2452b5997a14a4c7c52996ed2f8a5f8accac2db01d65472cc9c573048d664616d818b057e03442de82b0b31f1704c65598d887e5c22cc5c5c12a8566260a59366aeef41bcbbb939ab30f48ccaaf53078b2a4c1a92fd21d24bd441e88390a597ba2f7c85280ed14a164166698ce7320947262ca91c8b1e302b4c785985ad4e36c2ab8c50b2ae1630e0a798c2b30741b405583e6b30311cc2dd83b52aed65fe5779258b2fb1eec3de906eb2f711cca145107a20e43f4b2e8c08b2f360342279928b2ef065ca71538fb0ae2084c375061857207fc8565019a0321f7c830938f145a515c5175639a8d20c64afc50b982520e549c055ab9e963d4c97151f19e923d0c971570994b20c64b5954b7862a4b1455484a4b10f10acc435831aca260c2b00c0a32c015afe52980332d7d5aae20189272d555c562cd9581231a2952ca7d097015a45ac52a58b5a0e20c5c8ac56e98b365ba2b92d725228662d483856eb865a166cb75596fb17a261ccb7994f13aa6164b8a88df11ea459452c90f30c1a26d490a975f14ae294c18c94aeb00b0fec05193c8a5b7295c18c948706ee4dd2c5ad22f26e55c56c2c996f329e2754b8a98b521e641bc4da921525b665bcc5a90f330b2653c837860d2ebe294c52b89d5136a4854c5e898701d65d5c52c8319295d4b6e528896d32d2252c2138a5712a64b6cc0257a1a4c641c2c5ad859316a5e84a0f944732de653cc5e94db130e2754a5b8737136a4854b848cb91986509452b831923a636447ef971530b246747418e6f23e263446fa8ea70b0a52bc963991b18f6051cad590b919820e84a4d984306560d1470f9969313a4364baa8da514a249ec96e8de132c23fe411482192672425c1f397fd0b361644c118cdd1da234249bf9638b16b2964bab97a731694dfe6dc92731b755c2652b8fdf231a2954963859b028e42e4c21832b32d26274528927b32eb02b4cb154b7b17a294c4c38a570a360c64a575701a22633f468857959b72611c6dd58bdb2de653c4ea925b316226c4bcd874f0e9a62f4bca8a55231a23d4a8098592e02425c3268a5101d6039cc4e975524f6295c52c996306565fb4a5b88f52a02658c1958a5120ee294c90a99752ac6050ca589709141e4d0c1d194932dae4552b80d8592e026164a8f950114a6053ca5b9708ae0362dc52c5795b2de5e6c33f9794ae2b6164a36841521b142e6bf6980d2171580620493c8af2b27544d8874d32de62f452a918d2f3623d43a798b114a6534c92d95012f2a52dcb00814f2e113e761d0906ca17365a4528570994a60ae490a969326524d94b8482b924f625b452890b9212e4ce47fc8241047e3e3c8aa83a11f3a558a85cd27b0572658c192832b14ae00dcab18f6f2172091ab84c93f12960e7ca36895314ae00dcb848ff904825c549ce5709873e4ce4b1a909714a2114cb845715861a558a7cec03714ad42e67c79070ae13658c19582b922aa3e3c1239563006e295ab00c8f52f2a52dc52982b92a024854b00951f14a2425cb84814f14a55c26b4993652e120ae40ff83a32a6a4514c37893f05ca0b4c2d6927b279245540f290a2ae134d0c50794b114ad606e1d19154af2b23d483b8a592eae254cbd3927d1296425c93d8a512a02294c90a82b92a6a4d0c8a5947d0b12053cb49979514a60ae490a96c314ad5e56a6e9697094607ecbca553583fe16fcc3758bdb2de5e6c47a89d513621d3cc588a5329a6653cc5e8a512c1a65a4a9a81f324b665bcbcd88f5317a29444b6994f13aa26c4a698a572f4e2964b06894b32d203c4211841d153a51b4307874f3162294c90a981b057252dc156900f2e1154d647a8a5112da183c15c914723ae43d4210841b2f5253a480794c507ce0cbc19695e2ae1343d4bd4581b94a241dc52982b9055a606c87a82dd232653a4807864d298a658c1f6925506560fecb84921d20da41c40a99360b17b2754c58996f2f3623d44d8874d0e9e534c92d9215317a616407590d928da254c52c95350f864634100858514a60ae452c80eb127e49ec05682db029e4fccb49921d217248e4bf6553594b2295c075893f24f602b483b8a53242a5314cb19535015a2964075893f24f65314cb182db14a648547ce94c501d624fc93d80ad05b6294ca8f8a0f268627fc10583a30fee4d7c1f68f851fa20fd48a1803d2e2a0ae4c374f9d8572) (ReplayFast.packedGroup 6 0x412c8129072a2af03c407784ef22ae07ecc95515789ce13bcccb814f3456690c0758a5101e203bcd1784f509e2276495d90f50a5a183c8ab88e711ca626c8509a28a2af03ac528860f09de13d4a0993e92d3e428452a9157135a619aa09c0f101de13bcc955a29a7d264aad17da4309e24184d178953332e237cc2d90d8b45f07fcd1751f5a3ea68a2d17c3b509de139c2789a2f095655dab1dc589209558fe70484011c15665e52d81ff332d502e43c9782a5532324839563d85a20aa2aacc8d512ce251a7deca57310e29949ab8fbd0851559615a9564a843517ca1090b7a3a6377a8e1cc1d2f8a56ac83857e38c1a61caccbc4f109de50a2a0dd41b236d3f2615a968a9f7f4de49718fbf1f9168d646a89693079690e3429a42b4571624506849cb487690c41a9a2b0f7e237cd1a9326b48768ac46f9a42a1b7184486d59c5b38a665a852d9c5214a5f8ac68d8d1338a42948e15421b1a24294ce29421216e5564b1e92a92816388ab29d9c5214a594aa06d9c5214a6344a10940ca1db6344ce290a5284243b4954963f2c765564b1e941321cd4ab6c6899c5214a50849565403b1a2500a9ffd0a5338a4ffaa1dd8d128754716c6891c4a80b634485299c528425012a00d0a5338a50029fed0a5338a4ff2a04d8d1338a4294a109408a133429484c56a9a14a6714b5450f7a14a671487b50ffa14a43fa87ed0a521f947aece291eaa7f3671485293f8a84f6714a135423b38a508c6628cdab39f673c8cb51b7b39e46da985d8d11bb14166ce28cc29f3367146605237b1a2376ad21c523264e053c27384f53486615c41b932914ae00dc91b9a2b029e139c27a9a4330ae20dc9948a5700861f447cc89ab2182183482c4f9989ea139cd159857029e20dc10087c90f9e1f4440f8a551f3216242c085730af6161427793470b4248ccd1f9a2b029e139c279930b13b23fe44a99a32a6170924294930aa46f48dcc219562a46f68ac0a784e709ea4ca452b80372d2613bc91b898709423d3425793e93256432c847c09f010e5fba91bcfb1094e3dbc9175a3f894268fc7a659e1a1421e3a7ccc4ef09ce13cc4ec849d094e091c1208fcf1ff20f1caef92333465690e9939a352c9a68ac0a784ef09ce13cc27a82010f922954d218ff91f3267847cc857b0b0a16042c4874b34863fe41009a2b0f922954cc087d10f9e48cc27992eb14ae053c27384f513b2261c4de9347133e57dc82f82b9049268dc13293c1246e423caff5237b4561f2452a820109e6295c273988726ae42f491b82b926016786250859b0af6160452b82b904924c2c22899e1007a4b8c7aa81bab46b13c4d1a4fb18b1215cc9a159e184d2295c90e99e11f723ec497183e907e200dc127938b21953f3e9ab90bd1f724872985c26514ae621c85e930a9f33690c7fc820134561f2452a814f09de139c27984a704863e647e782693471690e1009a2b0f922954cc087d10f9e48cc27992eb029e13bc27384f5348613cc27399a3040268ac3e48a5533021f443e79233029e13bc27a89d9130e2834a5993470b4240f4cd18a5525d6295c2989483347668f42538fb9243a541492e907109be3fea81ed03d0b0a129c7dc99aca07b68ac4c389d90fa21f3c919874b137a267c50684f309ce668c1bd87c914aa4bac52b903d2bee577c82f937900861b1481195ff20d62154a70860f331e2942d21c4a1093a16243a5852934860b14d2290c10c1a5d84d205a45858a295452b89d9268e26f42d09a370d7a577c85e9a3f245d690e27992eb09ce68f2d20d873265168fe25794ccb46f669c3b49328abff26fc4e187c914aa57fcd1b5a3d8af63fead1dc2c503a64d927fdca57310e4de402189530d7942263cd9088a07b283435e9a33244a40f47fd9194b473295c294922f310e42f2d1bd98f14a168d63a5967b105a294442798cb14a968ce4c38a0d137a267c9125a318f9e1f4491990ab1379668e9ab95df14ae4baccd192e2ac9b2274b265a2f829e15cc2535a2b94b668ac47184ef09e216448135a2d92e6182c45e5a2b89de13c452d9327076a16448135a29808a4ddad13c8530c12626aa99c8072a6568964a986851281688e01b945ab443577c9bc5a1f828a4e2ad0ec0373281686e0a785730939686616a81213075685e4b995e2b42b054c9c5564d92a61a14b264fcd8d0a20b2a8cca510cee25cca8c95f49f8f12847e3849d1f9a1282975ca57086e541a957d9c531a24294957940333a24baa95bd9cf283a4adad09d4db2bdd68468f48cdcb41f294c0a4936f1f1e091ad06ca5b204e080c8915a0b8c061eacca65a0999fe33249535a07a2862962d02ca0d012e2962d01ca5b11be51f2b9cc59b2e716806307901729c167fe4ec852d136167f64b6889d128567d607999f4b3f765f4b6759f98c1e27543c559f581ae036ca6e829b054667d4a1480d701b653740688a5105360a1c14f985514ae0c3c91699f3028e5a7c52a87c9106e59eacfad9f501be0a6c06d82a301ae537489280d114a25b34c9888df2915442e8859112b3ef42843c359f581ae036ca6e80d114a20a6c1518287053e6154a1481472d3e29543e4967b14ae20dccf9ca53007e67aacf8c7cf1326635acf7ca5b141e60a2cf6d27b12d20fa2cf5ca53028a67a628d9328b3cf051cc8859e5a68a2cc4c6b59e394a225b4b6d59e19f76))))) (q (q (q (ReplayFast.packedGroup 6 0x294c39b89d9138a261cc4359159cde67048ce84cd09963a0c25584af322a55acd1790872f7650e4aff889d333e19fc60490c1137a36448e189c1138e5a9ca008db119fe371c6889237222650ec6cc8dad1b864c2c6f7943f22ce14a42648fbf089a148c7de9a392196028c09197c8a2cf387c8b39785288637d44b594491c024bd470b910f30424accba091111d1a500c74f8deb1bfa384cbec8e771d123a6c95a91d9256e673c76895852aee15cc8db83a3093a4c4c6ef8235199243b2d37da5730b613d427891b514aa0b6c33c8a50b10f22744de5801b4ae19e45285a6b94a2183c585897334d619ccc005a6b8c924cc29c7c1513455695e4a99a56b4cb0284838559394a6467cac95a57b4ae6994d2b88df271e690c5299a6b106e210441d985734ae13bc27384f309ea13c44ec98873426261c4d589a5135a670426784ad095612bcbb090c120ee18cc93e909734de07cc0fd8a5532564f54d24864301e229448da845321ea658c1f497792826412c4938a0324ea3fec8249088b4df0a9cd179a6eb10f690c5299a6b106e621caff9a5714a213d427880eb236a0b4c7ea81ff30ae489aa09d0f52f9a41cc303878ab10f690c529988734d620dcc2b84ef09ea13c44ec82ad30de0a9c87a8a5101de03c4307917d214268bcc955887b486294cd3584f1106e61f4aff8a50a71f690c5299a6b106e080427884f5271e615c15682a714a2621c87a84ef13b2183c8be90a1282668be0a3938ab10f13bc27384f309ea13c4af757d5b0665d5ad18c2db01d60a92d35da4314a61cdcd2b84ef09ce13cc27a84f134d669942299a31040207cc0758a5511be608cc3e91b521ea3f5416995cd113a5d84bea8987134a4304ce0924d0c6649f4d2486430a46132425684ab212e295c8399963310e412cc059a2f34555f56d2b9a6b34ca68c427a84f101d6690c52981f314aa608c8da82d31faa237c55f81ff244d68be0a8934ea44f148c10084ef09ce13cca3e934314ae67042c49a2b09924eec10c821714ca68e4a62c0a302460ffc9d85a31b4ae6994d359a4314a61cdc27784e709e613d42789a3101d62274bb094c5130e4304ce092270c66148c29484c905660aecd1786bca98b690c52989d909e213d427384ef34ae69acd329a3111be2274a62982330de621427a84f134ae03acd218a53304646d47ea82bd056613cc46f873709de139c4ec91872faa27144e38a23144e67047d8956b099212748438fbf02a2467c85f54c581d6114c52a80ad05b646d4b3d94b3298a3d1491799c0a98b028c52a94c52fa168c6d2b9a6534d6690c52984ef09ce68c4bb088df2972261c4c889e733824634b8a84af31e152e627884f534d6695cd329a3129722c7c3e4986f310a5f52a5cda5734ca69acd1884f309e203ac27a9a4314a613bc27389d914aa0b6c8da94b329726702c78d8f114a95f5615e82b30a52148cd2b84f309e2237cd218a5309de139c4ec9187138a6704c8984c9268e68bcd1c9a2b2782028cbea966b044208cc9d85a71895e4b02d18c4f509e227644d589a711362284d18918d14aa03ac16d91b4b4d7695c46f9a6ab4df03c4c955a6d94064d12a66c8812b6d52e625784c9095614a42918a55297253341679a38aa1336e4a848dbab4d757fc5285a69a32a59ead33c3b5086e539ad32c8df21b153263e494c89f9f41d493f54b994aa52e41358a5714aa52e413298871f9d698e3e59a618e324d8ad2fca530e6e2714c4758899fbe6222893c3b5224d697652987950e1a4e7ad2bda5703fe296ad2dc84f1059696642488592a79695e27784f12851628e1da98a2a49b294c3cc85fd249957d664795f4b4ab2274d29c96d128d46c693d8a5121e6183c42b91b124e2191c91995f2a00b40143605a5184021f2415c82a6a43f495490f5a4f8e8e1c64c035a4da1624eb2d25c9530d79692632898b6b48f0b8496855f5a13257d2d20c60d21e151c643c9470b48b4ad495b565783e6595acc7d59720e241ae70484031c1557d68f5962d2149593646a964ca6774cecafa59ad9fde57d27fdd20112955c7e7048e0b2b2e5c7c90d525d8c664f52d1ecfb707d1465ec45973ab4671024838502f8f461eac8395035a06a40ba99aca51266a40a4c8f58c58286631281ec5a10b264d1aa8cca5110a65462d07d857106e683ace5ccf3339633d28abcb07266d439ec1989691295403eccb906cafe3180485597f120dd4cd652889730c1e4cd48079a29a46668a2d17ca57310e66c2ccbc143271540261da90269fff3ffc804878aaa2b296c1d59514b48713bc27384f509e2690cccb9a2f3346439c4a988df22ae665c87388df12a6616c86c5157a2ae40f4c189342a2af080415c82a6ab13114cac45625ac4a5de49b255878cfe561a873da2f09ce13bcccb99a321ce455cd198a5111be690c8cb8a56b477056c9b8503d93564d0a8cbc2012b3a13bc27384f309ea13c44ec81fd236a07ecc3e90f5325657748cb86110f15668e0a79a2aabff2274bd35a33a1ce68bcccb84ef09ce053c0fe81f303f668ac52a9a3311be665ad19d92b346641d431990c130cd68ceccb9a2f21ce080427384ef029e68ac0f98a5503f607f4c9593d520ea4304c3351978572053cb6180370f3a06ea873d157348613d427882b9054d576681a95d8b453183c4b9901730016886d1086c0a04b) (ReplayFast.packedGroup 6 0x3f4e3a589b114a62944a6d99c1095a4844c219abd1fa6536cce084af095a114cd5e8a5305725b0c7a69ac3325d3f4e52884532f3a0a4414f83b7015262b4b685abfacd60fa2896ca5514a65b0cab1979d052244b2a6cca5b0f925362923da75359a27643a58fc4b4eb3f1c9558a5b359e6b3452b8a5334ea294422992472556296cd66947d0fa21f3cc195247b086491c52b984314a6053cd5e8a5b0f926afc7e999c113265a8425684af246641dc93e909723620f9a923c89b114246547e994db21820ae483b979d347d46c6b61979d358569d65299acf1f8e4aac52d9acd14ae69d4c2191b1113622848ca8fd30572536c86090772f3a68fe52a8a53029e6af49949a3f006e491a8d8c14f14b61f2445094d8b4eb6b349558a5b28fa1f3c3e898329f8f4c9cd664fd3829e296c9a18fb1334612a424d54d9a8fa296cd529abf2182668c9a156ab88125aaa955c9d914a66b3c9559acd0e9622747e25993829e664a9efca57007e5092d67ca570a36294ac5ec89d130e62f2d65ccab1f313f164da8b2f13613e5e0f3920ab59b295c52989d9359a166c0f98f971f8a06240c290cb35966b3c28d93df359a536452d8987217d4f7ece0814f308612b4257849d2f3a660c2c080ab27be3f4c22396bb1f8e0b3c1315acbb59a5364a6d90bf14b53f1652982b9359a27647cb96f72bfe2942a6cc9d914a63e5c0f985bf332a57fc5284f97913a254caff965112822944c2c867f05b6451c3a789b1243226d49279831242a686c52d5acd94a60ae452b89d914aa6b347cb8a5313b20ed42df851b255653647e2874f113a26c27cbca5b30da053c28d96c330866afcd1584a1357a4844c3384ad13223e5c3a7817f030a5e74865907735960dfcd3a5acbb596114c8d85acb87ce5b44054926314a2215ccfc5acd94aa295c529889d12a66b344a9889d128219fcb288a5314ae27642c881ff0a364aac92790bf13621d3c0a785732d8611acd659938b59b296cc36983130ce053c28d9acc9f2f294c28d814f094212bc256849d0b024844b6198432ac66af415c968b2d264dbcd618fd52da23e5c2238fc69f8b16fc1da81ff14aa294c15c89d92d160a9c7ea80ef01e2524c7e281ff14a60ae4b458fd50a6e0dfc7ae4fc5b59e050c9ec8fc527a2513c29d5acf81de6034a53d669294d6b36d5f99a2b59712bc2535ac997e631f452991eb214a556c94b5ac7830a65aacc1d0cb33056b161c296deb4eb295c1a390cb34ea5b42d61d84321966b06ab19996b57f536c25498670b12126ad5ec4b309566702c36ca5b130e61b2955c46b343557861de9aa6a1bb028c20483e89ebb07fc2c8832d14a60ae41da85bf068e5a2cbe483e7325e0a9c12a8f5d01e24374af092ab02860bb49e851cb8aee472ad5dc51b2f5d4bbe9778ca2b55718d4d5555e1a24657848365ab99b864c2ad5bca5b14221f0c9a1574d807e5d329f7c64327dd6ad61c798e8b56750448f5531d812e4c72d58c203040a41b2d57c03f14ad6ab633f9754b5571edcb1a569d81a25a72d54ce091c16663c20384012e914dce1c29372b54f02a41f35aa58f8e4972d51cabd26b95616ac28e96ae8f4c8cba35aa184862a8c1225a9fa3d6334ad4ed90f13696a6e92a921cb533214cc0f5a9783e64fcad4ad1eb254d6a4e1cf926ba28649aad48ce091c16565cb555a8fa62646daa01d1112f2a500ab55c92d2d556a16d4290709f97370c9858de89f8b3f147e59364b51b294c15c817f26dd6a2ece59a89a1065d62d43cca119465bb4d42d07f205d4f46c3782ad26de3e5c9e85a0999a66822a27d44f0a795b0e52982b92d854adeba08ed3256d5b06b608a52b50700dc9945a0999ba5e4c6739a08b50337f4bed526b87e20fb4190926ab4ff28344ff5a7d9a22444ad3dd1eb19a6339ad3cc08726f55b461f8992f2da169de05593df24aa021c8385a7594ae00f41c592e2b4e702b47c252b79d1a3a7ca0b92b6ae2b296cc6f914aa97304bc53257d1815a4c829aad35514ad42fe44e98bca1131604532504983e615ec13593f2a8270c9c9c85355a6ae29f49aa5a498ae6053c28d97f309394f5628d9a1ab257038c054933eb48f0ae40ff9a46ab0b138c2729070abd303acaf457c9857254d27a6ca53029e3d32d1cc84f2b993ef687a884f2e0a295455e80ad26b93efeb9a90cea967261ca5950b7919254fac4acdeb1bfa625485b8e12a2cf028cbf5547b80a2033ca3d58bbb17641bc30590f0a10f0ed421b80df08515cce0569732a65b034415d932cb1e7286c50b8a66b4532944d14860f12e663cac43c439273164562b593aea44f4444a01558781be0344c2c97c314a169be3da87b720dd509652b843726f1690eb998a50b053296c5089828b4af13c4d2b8a5b09de6722d2bda570d0a690c529852d0e6e14a4d2b985b09de139c27a84f113b246d487a9425040207fc0f98abf14aa69bc46f82d3113a667c33f95872182280c5049a2b24c226f49138151144e2704bc289612402467c41d878f273e1f6c34e93a0b00343049305a6fb4ae19e4528542589ea13c4d2b985b236a43d4d218c7b2212511ca1290590a5a323c64b8a53263e32ac7cc8cd7285a342486187370a56369427784e709e6276415382b3057a0aec5f99107282247ac66992e91a2a44548809a6f2b9a600446f82db19ba339c4a999153486)) (q (ReplayFast.packedGroup 6 0x384c8745b4383fe6cde0689b36b6830b64c205b3fb12a43a2ad6d5ad252d6766528885312da6762c54c18b31516cf6c2f8db0b677385487453e784224f9a8ddca550e2e201c8dd5997830e665ad8ac3f531d142168428a66b593337452a8cc9191e31f45f9910728226b22c62c18731896b26d6492a736295c8e2ca9722b5ff062c8308a9935fd694e33c9a52af1f6164bf6978f128d43ee30388cf2abd3e367c69366b64b29440669b24a5d7295c1a892eaa21b443487d5453a8a624bad43cd9114ae6ae49858db91b766a1c888551badda6b2aceeca5133ba5ea2d69c1ff05725fb4d695a0d8b2268348924fff9ffe41ca8ddd1bb1612546abc9d79334f946a63cf87a114cd4cde5288fff266d5456a8a8af123514cf6578933cb67341dcbce5b15b35656b4b369b15183e307494b812b2106672aa38c98928e16cde15f817f35a56cd687e9410b66736c4d98cdc720b16cae1da9b2aa3530eac8d4589b913648cc457989ab65f42c49685b2d8aee025c12259158b166452d95c5912759576e528860f10ae576ad94c17f35fd691e0bf9a46b5ab10242009ad4a82b39e47448ea1282e47648829117351e50548ce8e9a9f773eec19083e8b64f47d48365b258152478a9b5c04d26d568fe6648cd1280e68fad91ca53058e08ecb8e5b219c06385ad8fc04b245d6c7605697eab63732840f58ca2a6273a6c9895b1999924ff4cd59a112d516ad6c74839535695cee7f88feb2e756c5e23593d4b62b31f452999ab2d52407c977d2ef19416c4ebce9144b1371c64c4d51019452582abf8c6811fbe5fc2c90cf291e426482c41cfe31fd2620aa64c83729915e067f18fe72f016ab67ef9aacaaa33fa43e59550b0c711bc0fd9862aee73c947919772a85f50bc88050c3a1864402a18d42f286150ee8619430a20b673c882510db39e443291bd23728756c4691b8deea0b348dc6f650a7a14e4162a23d44720b1445668b91149f3332b47cc5aeb81a26baa98ec433263965e61a39978a60f4c1c52a586bb0d6296ab0cd8332c31528e10094a2b5ef6bdc52d592bb25629428e5d1cb14b56c3e46f95fea8e3235ca3858899fc26222cddd9bb14ad67c6cf88a5aaee35dc452b599184166642d1bc521346d6796cf28a5ab30f3f7ccc351c9a392296acc0c1f93301644e2359912b1971704c655b0d8d2263ea9f0cfdf27c16c2e1fd859b073e113c052832d07e55ef67f197bcb14f0b64c5358539fce614aab0cf332ac15dbe79a8f312edd682623481830a1657bac27c1f3309d6aae4709aaab49f1ed4d27591d819a6472af2c46d2bc9526e1d0949ab5cb6b94d045895b12a42cad11c18934456bae15f9aeab613022c9f352b38ae64cf2d0ec353343948d60479234ab6b00f4ada5a79813669e2be0c95d2f815aa6b5492b2b43b0604d0e5b0789be13748385585ab0a3a52d82c38d26a9444e42795ab8f6620b29acd2a31ed24d62c82ccfd22156866d0c8a50b5cb6b94c8251f1a3e256ac8e35ab5b56a48729ffd3ff22256c0e10582db25a15fce2b997f32679610615c9840b60319fc341906eaf7f259cbdf5aff857207fc1565afd83e666528abca512492455c92555798ae655e2d7dd1eb280d6be64b39902b5ef28249a35af38b7e6bca873c9530cf2439ad7ad7411cee3a347448e9f1d36505c9895af384166652accd5991f314c2e6e2930ab5e344bcbf550878b7e421a983c591076a2944c6a832b08a602b4983820f04224c8c9909696b5df296c8609828b5db536c2359828b5d75e749955ae9a4f64272cf9ca53057e0614cf95ae78d2e60cad2dc74b34b56b96a278cfca5bf4b7c8975a33a3fe68cad71ca5b1fa6619a872c32f21c96b865298a570a360afc9ef99f32cd16b7e4b695e2b23f215cc8f5add87ce425c33c97a8ac374f0c1f8961b24f6464a99bc603266d46de60f812b18394c4e8ec9415339e4c4c88291b7222d60c6c1890beabc3115caf05adb914a228cc0b5aad9fca6ab2d6cc4a5154a127ad11c0e734456b5e4a6896112916b56ba49070b5a70b8415854b9983a04b4a5c5ad194b60ed4cbf544fa5f2337a887d10f25655cceb998a509eff5e74153549f807a675ace1ca5b076a670ca4f82111efd4bb652d820b0b7e65fab3fccf319ea59fc13a827125d94f4644e8fc49ebb61847465087889e0d1c8435939b34e1af28d8c2b5056167166dc88cb1b756a1e464839325666a1c887da95221d6b265f98c7d359247ac84199c4a55336e46dd99072551401680286bcadeb440c883953717e55ee698597b92de9644e2df9912b5870b6c8a34f4d85a6558c1585051829e14642c0849cb44f01448655a3fb41247a467e591f8e32647ad53c453354d6a9652d846b339153667048e0b295f10042038a64b3d3294c01f99e8b393672452d500994b61644804512d8e2e1e22955c27b26e13f4e4c8918d24ba4302923c1e314c969d6529851b2d813f1e68a9114b59f5b0ca6e54bb94a66aa4a5d998eb59b295c4ec9acd359e3f1cd3a92471fa6295c7e3924730866b3cd3a92ab14b66b344ec912d0e966b32896c9b1136a536c4c9899130ca44b452d87c910a220b48348a5333464d1415c814f295e2764a6c9aa5106268fc0bf9a270c125a243f8878b0d6e1aa4359905d271a1b94828918eb47f294c0a79a37317544b6ce084af357a294c15c912d347d) (q (ReplayFast.packedGroup 6 0x11a42e0835f379570e652c8433011a4e72b7eca590afa102cb7e5c3785b670d6ab382a4b45b2284d165c338a225d2ae18c3111f42490ae17c691385b25b484e5c25b84a296ae15c9c514a600fc52b5c29811a5d3a9edc32b27b55d3652985112e99497e92f8a54b84f296c4759c25b05a2cc4b3253e7811a4f9ae08c677382217e49505c11b82266d447998bab343295c28499a0b8470ca49ed52ed94b60ed49765c2191da5efa7d7d1d31c2d49060f982b9248152560f98191028e5252b91d27b08a6250ac6aca5101d6114c1da8a5505b66354b9180ad1e8a3ebc7c29070b567323c5298c7b263e6acab70c1ff0aee5b82a4fca570716527ae0fd4b114ad707641e9a5cab5b5004ad699aaac6b1f34b1a4fad9f5a5b7ae0dca51023e113498b5bbdb77a41c2e0cd071062a4562e0bd3f934f9705693d896707d96e66838922f373145ce4b39172b8273854bec5c11b36a5ab2a82ca55015a5412dcdc267373566a652b9131335241b2e07d1312e257036528974520da01448495ab584ce09a4d5a8391073241c2e05c8df30795cfea368a5922865cf49c192a52e7d70260b182e904c5701eb6687510ea64592e02c8df264d6b562039ad4abf3296446f95f8b69b294408c9b4cb80702a49bd5c018a164562dffd96124895586ab0826f04e62992918c14f24616f06de08a5ab72b237cdca8a5a9ecf3dd47b383ecb03b5a44c0e573d94b25cf49c35bfd99a25a0c676957eb6270afcd895bfb9e663cb4051914307d96fe631e89530d816fde1d0832b27856fd652888570cf26fce30797a8b7e3166c1f95befa1965ba2d1dd22f20e24874d1d5beda46662ead72c44f065a64ba9fcd107283e325cd658cd327f26b948f55beb865611fcb9c5be994b6237c9a15be7885e5efa842c9c5136552be49294af12564212a27d3fd289d459e528811922cd5aa666f96a8b7cb022cb855be388d248bcab85be18c8a4ce2defca5b22ca4d0a914ca5926f63fe44a99228b7bb023c9bd56edadda4c7c5295bdba12e1b4499f4f879f263e1c9ae5bd994a6615c0a79328b7af295c21796e6b7ab1f249a45aa184021efcd505727a2865c9ade9c1fd2cc16f461009660ac4f589c529562994a60b1cb14598994a6450ca4c9988a533146494c5bcf8b6616e4532510b85b6559ca8e5a11846a0874c37508ba59a422a9ffca51245e54e402582d7024e4312d1fc2bb03e659528f5d107283e325cd65941123d668fc66493fd27fe68448855bcd8a2258cade5c50b2c656f26b43932cb78f428419784b8b78b53ac28884feb7871a44ad55bb5b76a0d2452b5bc18b264572dded22f0646130addadbb514b66ef446f9326b77f0534266849eb76f296c5069bb6b77b14cc2348a570a126e9a8b0c57b22c16eee52a8163257d5f7690b97dcb773214ca8758878a0e16bc1669886ae17053cb855bb7a8ea4d0adcac8e311be6e52ddac19708e614cc2de84ff0a12295ac7ad8f509396cbe1709b2eafa70244be955ab90a256aacefc69133bd4eee2c193bab76721443e49896b76302a49515b7387666dcadd7d1c528795f064e497c0b75b18ccbe7535190661c449a8553185a254c2c47d73b249a623c8395bab94b61efc8a557dda43a5f748385b5794b62834dab5897906e625add4c2e914a960b652d87c930595cde0b19736b74f065c2e084feb05f296c3df982eb023604452d5ba5938226f2dd1c96d336a4272dd0d0712232013c1c155b19d064674ad8508ba116299adcfc48f09856e460cd9b90b73b09f413c9070b737055c131591588fa6452a6bc20329ad4e0608f9380b7330564b9b5b97b066252abeec0912fb96e560fc859522b96e4ea07931f35956bd6428909eb26f1654c9b58698b7a0344c3458e794a20464c73521784ce485ac4acdf5312a519cbec90e935e96e460c9906ca42f053490b5b8f889e10a2c34c19705c261a2b98c9872e616e3634899fcaeb3294408c983ab20f114cb7c54359b4a50e4a1a8db91b76641c6d888c92d4e5d64dc5ccfd22296c1e60f8c1d02566c1aa53d4a720d96e26a6d89b0b60f5f14d8394b8a53b66ac94e9420b6675a9cd99529da53a52e2dc3c27726e16e1641189b0b7071bbc07e5b79a20e6de2acacf2f1e5a3cc4aca5b819b8e48daa10d9ab25f26c62a02d40528416df652d846b0b224572a00db1928026df2dbfd0fd23023022dbed2f933556dee529850b36e16de6a079acab6e3294c15c9b70ae9b5d345295a9db53a26c2dbbc5bd11be296adbaca53058e5c72db9c35b28256dc60a79364b5b76b6c7e25b6fa03e6db6b3692eeb6d7078c9b85b69909e2944348860f24e26774cec5b6786a2699adb2c42d2a7159f6529850b029e59f2a8dcfeb24356a26abf9a892b066b2ac67d0f5319e5472d44cd013512546adb1c74b29a620d4b509112b6c3213c3a59b4eb4f369e48365b5f937626d43a690c0ac4f0b1cb135b5d8572558cc375555aaaa5ea2dadca5118126b22dacc50b029e1614253551b9a0255fcb36951ab6af51d4c335b558c226c92da9c0a92791621e2c09886a20b441488b5b51a16e41cada7c8351f996d3605191e2b69742c4d9b5b4992a6694a9adc12726b56d1e216961cae470ed4b91577f83f25dfaa5cd4b9183d513e885944f27fd4ea63079016ae47114cb9155d9abb24ea2d6ac40335a9479e34891e6b68b) (ReplayFast.packedGroup 6 0x66eae6ed017265e402c839549f94ae0c64a4f5cdbaa5a6982e6cc8a706a25ab2918c30f2461735e2cd9696b507294c288931b029e6a0ae6ac523098e7122e69c89922e56636cc68a58b9a329444b99af4b99f0e8c8a183f2a8270c3ca09513f8b2244faa40d48114a56bfe2de9afea37f16448df5ccd831e0d5caee5ccb94a21a444b69016a0372944307901aa2f305440a79178b99341ccbe690030f19731e52982b9291d73160af9168b9870b64ddd5cc1aac66212e5fc64b123e246ab7ad447214e4424a0f8c8f2dea31eae5ec7372b31607606d8035303972ee7b9935cb9732944307897310ae194c99857cb8f925f2a858d0b10ad172de44e873713aa6a72b8ac8a3114a5c529ccc2c327315dde83788852eed72864c39ca0b96b0c941fb83eab9675b8c86f5cb185b65ccae57d0f5109e0aa2d0fc213343d72b618b84cb3381728ee518a5aadc3025cb705cab8b220e8cb0a5ca987464d0addbca5b11ca6edae53c36723e9729652880a93159728ea3a9ca1941e4d2ad6cd21335b1727e2c485713059552e4e689d12a9572768608a5ab93311a429695af39322942e4dcf6f37c572669029b99225e725e0259092b78b0d44de25c9586ce581add3c351374d724e22c9318b92307440a581bab91f2954056925eb91b295c288803f1f65575e23495d6b917296c2b8846b3781470644e91c0b9135e747fb5c878c0243c2d51daa3254571fe1009c7eb90b0aecab182aeb9070e041bf933ea28328048a05c81873e5842e3fc559269171f610087bf2b6571eed1f8ab72d394a3e52d8987251d69fe5149a7ea8e3226ca38533d94b64cf492c5a7f91b2261cd3f5c79865a115c1f95ad9a0e248bcd6c58c994b611cc2de99c8b37b3c9479186110c1e66f4aee501da7824074c645c778b36660ae3aca5b08fa16ec8045c7385d2015c0e75c7194ae0d44c555bd794ae0d44deb5c6f8d8a71b6cd38a56b8d7295c1ab949cab670b1cad95c698b1215c4def5c6794b659e4c145c658c5a190499c5463865a518ae31c1832bdd718652a8f351e5a42960f99268abeb441cafa5653aca642945295729865a45aad03cf331e5a623446f9a072e51717ec8d8ad1377d71763e49a5aa5674acc52d58a5b14a51a49bc558f94a600dcb724f93a3d2407c52a53f98ae607fc9f952bd8ae64af452d59b194ae0d24cd8552f8c22183ca97933ea44716f491151eb88a664a2853d0a71942511c8848c7d18f62ae46515c31a12a06827d2cfa5386169de0fb9a76a89f513c8f554a7a196529ad69c17f35a5439e46a90e69e9b0acc7a658998f926262b5cc1f92d715dfe23e977eb7db42acdf656dfadbe295a87bd0f727f16076792981cae1f29540ad970f1f26563ad07c835341d705e87b9c16afe75fcc52d5937b26e296ad06da0d14b5626e456989aa20323ac88057f19fc65fc297dc1f725f5716e3df9694b83b70745295bd9906e6f62ddcc67737716456c8a8a5ab5eb6bd45285515aa2a296ad95db2b14b56d863d99b60ae773fccb9d5c59890a083cb4f51bd94b646f49d6534b94b64d2c5969342a74b4e9452a53e787624f9ae11c345384558d647a9634b7b743d4ded57c190825f02d84c1f736115e064799780b7276e4cacc5add94ae10bca4e4f7b812a5cf2e1bcf311e5a5bb2b6ecf371e665bb28b5c59b07d13ea685081c70f19520601f9480b0eb296418983f730e9547e47a951e9f433e847d484b8afa35f445285b1db63a2942df9c59b240943bed4d8262b28716742ca99d4b387670c1a88a56b8af450cccd55b9865e2214b7452fb81564beaae7c4a32b9e4d92ce1ca57069a0d4c21299c314ae56e41a389d5069a0d4c20c8425084e229ce2b94db130e166cca18a51015a0b6ca85979f38a6184487780ad0b360734df950efa1b643bc0d1916b136a5b7490a9c37109e3e148908f73245e41c418a99c0b86f45ac16d80ad0b36261ca6d9c372a3a06840b08f7b04c64b1490e56dd815a166c4ea87872142098c7b9922f2dba0c9490e516b8e9e1d2ce1b5bf3a40a7024ad7972cb3ef5434cfb92c0b287295ce2b8993132256e41a38419083e229cca1874b10a66fcaca1ca57068e6c3c52c88a735be0cbce2b899313225834307859b130e536cadc89d5069a0d4c20c8425083e109cca1874f2d366fcc87a951d14a649fc83b96691ef64b1adf9dadf065e58344b6860f0b362754a7483e711d6245c4a59bf30dca1aac35386e72c3245aca8694e0b28770dc152994321ea68a4d6e5c57ab720d1c1a68353084a109c45394d3261242fc3a3874f386e0a94ca18a5121ea19e4d145c558e6e26d2e29ca51015a62b2e28c14f38a16ace52b803d356567be4c399eeb7c318acdf05c518a364b1aa47d48f14a54eee15e93bab87b70f452c5bd5b7aa296ad59c38b299d654e5039952abeb57d4d595c4f90824d32e26ca59063247b2e25c585062248c2d22ce9b1da26912e24c4c3155e12fac54c5c13151570e42a95c2b88f3ddc7b5935cb5b30c5cd6c5c4588d241c4917831736b15dfe2de85932efd710e44188bf11924d5a7dbc8a121e14cce528924920e61924999525794a218243469256ab9f5a4cae7534f94a620dcc05934eaa0748cca8156df94b20c4cb6f8fb730e9710652c8319291570fe049922f338162060cb85c1310257bae1ec30d273970ee2d79398b797)))) (q (q (ReplayFast.packedGroup 6 0x25b444e94f129c1748e89792b9064a480a9b6ca5332c24e74a4680fb26d97486d6f89d5208e5eb2e8fc8d52f49747664b9acab75b254c33f9bacb4e769cc52a5d1ba12e19343288a5108ae658ae8cd0fd0cf23022c4ac8a527c143a63f187e70f0d449e2dd9126b2b3025c1229b2d32b1485e2c29216adab11bcb6a50b3b386539aa7cc84f29f1586e52b83572ee167962ce988d0aa667929b9cf371e624dcaa47ca53291e4da40f399f8a787296c2de820b033a067c27c93f6a9d30fc41f594e92786586c52854e9a4f653a452a4faf9bea37846f48e031f5e511485990e92e82512cc4a5d17831603acd2898cb14a9458616782dd14c96d9621c9b64ba1f5cdce2484bd2142743a7edcfdb31d24582e8ac1f305760aaac99ca5108a664cae89c913122a22fae88d8c520d9743e4ec981eba1b1e2c3f4878cba1752dc90e5d09ae6a4342e83c9d5113a26d28d6ca5b0b2211ac8d659a78692669aaacc9532ab174164ea93d0ba0733ac6805d0194b616441d193b2b51746dcd455cffa49e4212e7eca5b0aee07fc1d19b7cb9f723a4879537d8e2e4df2dfad09737e946f652d820b2379427e5288857213d73e67b48f7707d969864cd9a60b9ef2754c0f599b88960fd4ccd5c57873e715a8f3c8a537bd66b67f599acb3b3295c06b922d22620c34a8352d98b3a4982c4cc83531326fb63189634b35b3fb4cd655aba2320e0abefc8df2fbd67fe84e8953114a42444a2569794aa1654c785931b2620e8cc1e8a58a6e7450c1899372a47348e4b4b577d8b225df28dfd1bf14b5529619394aab3ef29641cf842f30e9529e18694a6b3d7515432d4f8f9f163e3c9b258bba42a14444dc58ebb1d62952e03c837389b1d047e64f57b65a29628deca5b0b2646f27b0cf371e66294c0a4948d35196156d4681d514a567d690a89c5297973b652c80970aee70f29a6c9c31072255c503934cb59f2274a69532f8c224cbae50dca114b573aee759acf08d611b42378a5b2fda60343e787d114a260cce769acf39d611ac52d87bf33ea11b423797ed14a26154c0687cf10423d847ab9c4cb9db537483a896d3139713652b90772faa60cc52c9c4d0b0a6484aef8a53277e250c8b293e10bf21b2435f5693829e5a4ac7bc14d31ed683e7c181bab527113cd4958c78b3a631ad67dceb359e294407380e129b96b3ee759acf08d6296ad67dbb914a6295c28d8a5739d66ee4529846b29b60a6c1439c5b359e053c7ab824132221624df48a58b3d3294c0a799e8a933294c28d949914a573ae143985505360a7c1519ceb114e295cd078a5101d673b4e038a5901c20a4cc5d8a5b14b2229cc2a99eb14b61efcc2a94cb106a67dc89892cf38ba4b02cfbca5b30aa229ccb78a5b114e4342cf5d9eb22624344cb758bbb1463ceace9ca0514424d12e76d85505360a8ce758a57341e294407588a7285203848689ced226265bae76c28730aa0a6c14f82a339d6295cd078a5101d6229ce038a5928524344b6c814714aa65bcc118add14a65a4ce765c0792a65d5c4a088e32565683ee7588a7341e615452b9c07068e0a7c14d82872eae2964ce988a7068e5d4cddc87cf12da6272ce9ca5333d6456c7ab9c5b33a5701e52b9ceb084e229cd079c2f12da61544a1946d2d5a23ccc469699053e0a6c1498287380e5ab4479896d2d32537ce0887cf3771701e529851b380e62eccfb87cf14a6146ca52899333fe56ac0ea9becab57296418c914339da4e0c41a95ab0b1264b496c59f790a6183c4ea927133ee6762c5dd1653176053c8f35499a94a52648a19bed807a53dad07c29b054650a2ca2c60f33b152ce86089b09e7715c489f5cebb9d629642c28f3ab34f1424b1856d582825b5279ddceb14b2295c18c8f3b14a203accd38a5b113a5e3407080e705460a7c14d829330aa0a1ca4d97ed33d620dc4ea996f38ba52cc284994534e21292a43c5092bdd67ae52999eb32d600f452a9b6139d9669ee758a5905460a6c1d1913eb9eb485428489b89e7773ac52c82a305363cec52d85712f613ceee758a5914ae0c6414f829b1e7610bce7a984b31564de4cd39487341e1f3c3e49bed14aa161483d980d342a4b52d07c28705360a7ce758a571e766154d0751b98b1215c49a55487850e0a6c14f9ceb1e76295cc2a87d1341f683cb3d5cf5b9d62964143829b053e295c4c39cf539d6296479d80f114ae10bc4c98991290e3f7c8dc5cf594a6146ce2d92d0a90f295cdf6927f290d3cee52b8a592d9a701cca4896d11ea23cc79d89933822521cdf64f3bad9a23cc47a988d14ae652452c831930964de479d99a737da41e49ed906d1eae7132a43ca53334e521ae79ca57087e00fca435a0f94b20c642c28837341e294c28d814f2d264b52e78ca590af2102c9c45a21b8de6882968d9d30b0a053c04a969335b173b628d831933a616140a78095245e129ae75c29b053e73ac149828739da294496882a3380a50a2e77c50934ae13fae76c29b39d673a415184230b2255dabc4c03d2f11479e2fc99a7265173ae52d9ceb23ce2942d66dacd098573ae52d80eb3809479e46f8953113a479a96cca5502c64b62e74c89d385d68560a09a14a1e3229487856d9828e5a7a95cd2b909a6135cb6c5ce78726295a7ffd9091ffd739684b80ad39c7294442986912aa97386cda89671179737e52b85110692) (q (ReplayFast.packedGroup 6 0x7fc87e8c0910a2746415d9c4d0f8a1f1cc1997b33b2a09a47ab57b3a1fa302415d9d952f66296421f80973a8615dced0c3132739767ec348c8f3a7e325c5299a89332233746755d9d807e034415d9d9d007e034415d843731f24c32ecedd9d14b210fcc7c930cbb3b296c46f925d229a5f52ecdd0fd180e30244538347068a7464ecd80d103e60aecea4979d191e6c2464b97b52f666b2c49f894114b63284651896f12c6255c3dc87a70f5a4b2aecdca533a7e5a44eccdb092f6a25044a9929514b1765e66f8a55284647a4a155d95a13a5d5436a93e0b493508c66b942cb923146ce485787af0e5922a4bd497349152961d094a4bb2744bc07e5d919a1250ec0689d8d05b64f32ec7d0c13879763666e8a55284650aca1692f919923352ec5ca5907567102a10d83313796aa6d5481e303ca53628bfc2b922fd4ff69fe9420a46b0eb491a56a98a1653ac27f570d812e15dc101970ca8435084b545d8994ae0c64bb8540d9e523c84d589be4a55b4ab4a068e9ca16710cc8595cf9b9f241c2b7cca5514a202b416d9a732df1761e52c839f30e94f3e46f93ceafdf022404e83ad04125fbaec2cf351e5a0aec90e809103e64c02c73ca5101a20b6cc735d8393565c529c8d7cd273d545e52d911b2a2d4e8641d93a0ae4f29641d19726b49b693452d5b9fb73e4e42ec0ca5b2182452abdcd7b935715db62de976cac0b08040f9960514a97446df59d10b223025cc885d7f837e06f499f5a79a19669e28ccd199034975f652880ad08ae473c7ba9728ae0f3d2cb8357b5af6a623452d5bc194b615cc23581f9378175ee44e97b507465f844a55d7994a2034489791d4b007296c1da9802baef26449435c3da0de1c1ce6d51118aee16f423e8568b79316f4de4530bb5724c2cce89110a15314d48545c4194b210fce205947b28e70f2ebac30f0939636619498d8bae7296c4789c24bae32944345864d2aa975be52982b924a175b652d857336f9427e5288969213d75ae794830f349149763e6925cbad30b1c52d8201360616fc0c48185226e6c24bf951ed94b2023c8f65c3b8b060b242189c3abacf0d442dd84febacb73acdc75d6388fa16f4ead57479e523c9cba35c878bee721aeb0c3652935757e0ad84cd097965aeab3996b20d975763e78853312d756e0ff977cbab31704c425d57945246349a456ef8b825bbaeaad36f14ad754ec808b132ffd7546c2b88330555753e60f8c1d2f8a1bdcbca51518e324542ea6c22f04c54096408826d14a94d1e70489251c155df61d1977cb9772944c1d80a13975418e28d8a590632476c2179add223a6ffa8c1ca5b11b260ba85dca53138a42ea9d1da1d20d947467e291d1136141a6aef842f33f9749e18a9070a56707c4b355b85b5e64602b2cc11b009a045a8e8d4db38a158d663e883718f605fc30787670eaa615c35a86bb0d5e1a944b6999f2c6a5b8c52a91d13a0e03cc4b698a92cae5964bef916514b241e4cec563582fe5a7452a82e12c6a67f4ae992871f9f26447e75d4b823600e407e5d47ba8e752c52d85bf2f3271d44ea8a5b03fe2274dc294db25653f3e86089931f9d40eeab193eca2a74f74bce56898306142cd095bb18b3a28a4dd8570ba0da41dc04590c11f625c2a8bdc991259149d652c9275271a51a4cd15d4982fe457ad36ca2334d961f62e0987cba8305fc0d38c8f19427472ea5dd473a966e4c8838bf30d72585c860907730ae7504ea39d493a966e4c8838bf30d72585c860907721fa301c16d80d30d4a1aec884931f22f66b2c64b8c8f032a5a24b485d4194ae10dc52999f3007e146cb349379061e5e74cf45d4bba92751cea59b9321fa301c2e09d413196294aea5dd4b11d642faea5c96d3726441c5f986a50d7622744a558f9823263e2b44d07b132625b444e927f11ea252aea4db93220e2fcc35c86b514aa58d4ea490c1114a5a22ea4dd493726441c5f986b514aa1a9435d90fd180e4424c2b9d4b22a6325cd658ca1194640ec44e894b12de1b4c4b186d73a4e1eb4ac1925b20d2463c53393a30ef61de44d853a394aa4b949d191830402418c40a9347365a40928a9ca550d4a1abc35d8c8f10ae42fc4b4865312961b94c38878322a5752e47590beac2f1d344529616ba936e4c87e8c07220e2fcc35d86a53a8e034c2e084533a92623446f8a592c220d4452b5d4992da22744a554f190ae53c2ea3db93220e2fcc35d889d230175160c591d6a9e3183c4b694f0b5bf2274d6f5d21913a7482ea1d10717e610fc04b90fd180e0344b70923cba836e4c8838bf321fa301c884883701a257ace9fcc8f263e7472e9edbfd1f8d4e5e3799396aaff5a0cabf8ceb3a774cb466e50318b826ddc9935037a06e40c43c64f7f85723dfa8aed25915e64572d8fca5109961334897845321265bccd8f51b185a646c2e9cc5230a522992e9bc469242174d64b69698b8cb23d4e324f8f94a605247c78246ba673cb479a98b29ef7450c7bd9070abeb57d495354fbb2fa53eae7cca55014a73e49af5d31906220e45335973b2e60e0ae97c8f3339944967958f2514b6120c8925d2da1424b3c3c35d2bada2130ae94d27d20dd749e7fa8ff1205d64ee16085ad0a3e64eaa1bd27b2f09535e24294d6a55707440a492aaa86750cca1b99d11b61606e2c8981aadb75b6c5285411a20e5042e92c60f10ae) (ReplayFast.packedGroup 6 0x69f2853d0a719a9402e8538cd6a847429ca115447a88e3352e1ed44719ad501ea239422aca7594ca0352a7aca64a9aa07d65319a5441e883940ea83f441ca0f50fda1fa503ad2dcff134b5763ec6f9d8eb4f34c8cd3c4fdb9fae3f6ae92c6793a493e962e094f3371d3dee7bd8a58a94f3ca4a534fa39f463e92831d06314ad755eeab8a5ab2d75e74cb55a6fb4de70f2a43c469290d66f61a999bca007400c7f5900b39665a92bbbd9b52eed43de87b944eaf1f6034bc752518e66211c417882ca2a31cc48a854f18cf253c2b77c35f2ddd58160ff9604bad3295405697fcb4db69b452d5d178b82745ae96c15f3a59449e8938a5aba673ccce995c658d167192859c39f21655b660fa96d8b58b6b1452b5413868a504a79dc3a31e7564c61da9930b9270b94e495a1f88f6687acbdd97b14b56ede7f39bb6b96372c4528581d86966072e14c3a538515ae623596b8b40f23acd0355058b3a5412bf8cfe12fe140662ce9018b3df67bc52d58e391b6638a91ac0e32469655ecab8a5aba07039c1ab819f23e95d1e1db9746a4bb239c92e515da2ba296aeb5cf253ad564ee21e993aa6e70c849b95c4f938e255ce275ca781d2729ae3fd4db38fd6516ca28a50b4b75f343868776b6cf16ecdb35a898b125642da1d649258a5232b3dcd9130d1751e4ea97acba7b50b4e9e5d45857e7512c7dd86531f556667e390c2ba7b74f48615a49a9b6261c9625d9788ae5be2c34d86918fa4424a239d9730d231f48849447349250eca188d092b326924a1d9b611a1156666648cd537fa566487e8c09180e751c33b860f2cf6275452982bf36860a84cf45b438e9631f48848a533686323c64b9a8919d633748749a5aacf7296c3e4967abb2f2954ecb943b2862740cb418d0918fa4424a238a5319ae566487e8c09180e19dceb48c7d2212511c66b959921fa30244299d47180e294c15f803f031614449289b753646664499696e5045608e452d9aa139b175a64ea874b38b65a5468487bd0f7675a4dd1923323a22962e81ccc919aa740ae6cc51121fa302433b8c0701a20afc01f9031105a29643a48745087e4594c7c9cd9261976363a59d04b49361a463e9109288e508c5299a493b1a50b4acc8cd521fa332460396353b2243f460488570e9e301c06881f3058e58d4ea48c8f192e6b2c65096dd39ee1fcc4ea9d410c1e19e44b69d25113a1b94ecd86b1370a7672b1ad0fd18121eccb4a5869b0d258d4a23941f21fa3024b7a9d5d389a296ab7ad447283e43f4604896d2dea296ce05998cbabb6ee4399896d3aba1f44e085635b0d2429ca23941f191e442487e8c09180e31ecd238a5b2c6a0b8406882bf34d2429c6479447283e43f4603910918f6650421b803f2b4a558c28d830f26f169a6c579d490e6619dceae9bb927c269a43e8917ab0d3508cc348cc92c8a3324cef943b36c23422b22ca553b2e50eca188d093a0620cc66b964514b66c0ca71889d0e822954e2690fd372631ec4ea846b23a229642b99b95264d61a666a942d287650c46849bfd30d2740ca518a5b0f9220dc34294f8a7c322849f054a3a9465fcce8194c9181243f4a0f9b933a7e691c63d54a3a94616fc41b9d03360633746758d0103fe33d4a428741181219dc42898970f8a1f1c3ea923327c25f1ce7b907b05766504d97991d2d21521687e941f372674fcd9b8c7aafe72944603867721fa507cdc99d3f18f6608cbf954a38e8216fc41b8a51180e19dc4b694a321fa521452a8cdd2cf6464467587d719ea3402bf9d4ff14a9650601a819506a66502c34cd093a0661a4e818d092fe6538c66e8ceb1a0233d4ed090fd283e767c4279ce30d0a1f5ca8757f39a121d04e8197f3113a1d04db09a1b21fa6dfc60386bb2f65686ea0f9b933a7e31ece839d0508d605fc90a9a1b3b0a5e1abf9ccdd19d63404b369da121fa507cdc99d3f18f6741ce82846b02fe4854bc39a1ab0d3609452d5da1b0ee59b444e8d09057630246039ce90d2225b4cfe80d114b25edca3680970aee768491e54e3a9c661a2d84d0fd283d713644e8c0939d21a444b697b738816c0e52d81f30b7e521487e8c09180e6c0ce9f8853221231eceb49c4cba87296488e9c40ac8b591487e8c090f7e6ee2b22ca55283e74fcdc98c7b361a29440bf964903865912881c3b329cd538e0cb82bb0b7a73aca715869ba7e61a4881941eb607296c06881f3057616fcd819d43032a44dcd8497f2a5af261c96b5645b96266342299c04b3bf0aec6649a493b1a07cccef9645397a0344ec887373b461cdcd1f85bf113a5f84d1f85bf113a54dc63d9b9321fa7464dbf8c093b3251b44a9896d3af673b4b4857e1ba7e2754884941f18f66dfc8e897e0bb47768cea48c7b372643f46049da52e1172f6b2281f30576294460390fd283e6e4ce5e9d3f18f6215c30789d505b205fc157985901b6035ceb8909f113a6b6ccb7949714b54f8630593e0ae13296421f9708bb4b6c3c52d5da3ba7e2754884941f18f643f4604885733f21d8444e89b4ac8b07cc15d9c7b180e43f4a0f9b933a7e31ecb2280db01ae7442c34d869332274fc63d9108a90b507cdc99d3f290a31eacefd2f933be302487e941f288e508ca16942b19aa337cdb08cc8ba07295466f91e93a05750e0c894e2a4a7058c9294f5794aa337497c9d02bb2b046404980fcaf67))) (q (ReplayFast.packedGroup 6 0x5fcab194d4b98f4304855923330e6731acb8d97125a976b66cd8dad2f7176ae2b99c5ebb5315ccc8d5c91857e00fce485da7873e114c8aa53a3b0864e8aa4bc785369d427e90a9620ae131efc3c288350e963f32a6ad07720da050ca6a502599ea40946794f379e6e3cd49bf5da59fd63fb49545d999e5a3cbc9bf5ca39b223ddaeb9ca5b0f7e75cce51598994b61efce5058fdb1fa5bb2acac5910746409a9c1ca59074610fc01f851b27065654cc45d678a5a11f4eb35cd98d2e7362eb3c1833acd572623595c8ba336beca515641992e5902bf9ccdf2fe62952942ca57068e0e2ce265533aa664a12a9bd27b12da562ab81ca530efe5c0aae4c3ab0ae25722942d28520e55f86d5c9b10b5b36584d6c5ba58e826e92ed1c89d2f1952ae1a694aaa203283c8805cbd94ae0d1c8315787ab424a5a7bbcd991eed5fced4f97f2bb0b6a7cd7d52538b36494a9ffca51245e04a49ff5401a8026ae4be2937eaf67294422980ad2a153ddee598f76b6ff27344e089b4bacb1704eb25a1ba4f6114cbc25d9f86a210bca445b339b4a6cca9d5ca5b0b2211f49d5538394b20c642b893829e9751b42198948a4431674910926c9e8749ec22997deb65f6cbc7a18f4b14a202b49a05c33b866295ad97db2f1ea23d1c52880ad26817686a6d874f09f226c28c8d4db09d248549435b2fa6d2294cbe3c51b14ad625e529906d29d658a2a42d22f31a54fde647944f21324fdaa64c8df13fd683e0a49a0ea21f295466f91e9221d5fce67394a3a3d25c02c76ca5114aa0284c76573394a2114cb995b93a5ee37d46fe54e3b23662d2b57c0972d5d6c0e8a1839f07e54ace29695d6b63732846519b1b25665bb2a8acf5719926ff2d58ca5b35625452bc5c1832f1563b6c7691cea4470e8c9115589ab122942d78ca5108a66bc2ecddd9b14b168e63999a38b3bf5044d4a99ab1b4a489cea792aeb40f065caf75531aa6246d2b01d1432c054d9e891913ea90f44c4a434f81814e54bab90d1312e4142c62b890b0a75b238c46f93ac9f3b0e947ce4f839f063e049b3557381a255ca8bdd2a7352a5f1497754c1a982296ab37c2af156e0aaae49c5993925699652a9a6524bd492e528867724955bae528804501d2478aa5eca5303061444a5e5d678a22759a9bfd37f14ad70d6dc099d1246d67b626699ecae53441ce9f8c7cb89b10dce2659ed82b612eabb8c31906a65dc2cbac32d0b36115ccba4f71a0da53740a392c6a8c74c7cd9a9a94a89f323ca274f77b6624164ce8d9d11b596076c0e906cad27294c15c9692a75f29440568f44b273295c28499a12e9651b4c9c52e394ae142497150d394a2014c8695973914a61ca9e1c18b05720ac2deec0ab074a6f72971ca57070a0c54971571da1ea214c15252ed94b616549765ccf865a14ace6784692e3a4f0c9179973275e3ddc2e0859b2c56428492994631ee22754e7b9a9921ea67b4276848d36e66034b949c34b3db67b4196852b08d25c749e1922f399e65cc9d798ab1eed67b652c832d0a5611a4b8e93c3245e733ccb99b0f275f733c19684692e3a14ac2cd8a5b0b7a082c9d7848b33d965ce5288457009a02b4cb94f77b99e0cb423493c30b36757c52b911932926c3ccd08a58ae53067cb115ccf8692295a944c04d07055db6105976c9ee31cdcde58a52a7874f0c23485c11ee2669c52b4f71a786113c052852b08d2518c19694f3033e6fc47b8984520da4a2452b53c3a786733c46a97bea787733c052852b065a11a4a32946339aa166c9e18a5108ae5ca47b88f7507fe3ddcb758a5b39265e7cc2c97573b0607ccc0c9300a7ef6a7cb16940eadd72944b75805326814f0e2cd832d08d25c7429594632786733c052859b08d258ac850925311be4fdc7bb89530cf2250430789af13521e1c0f9966ea7ef733c46f80a5309a5ca29e1ca5b278616f410593f7275e0d8c245917ab3db296c9e1917ab99f029479684690b360cb4eaf8a593616733c52c9b0b08d2166c1969d5f1e5a450c05299ed235a681c44e9784b99f294422b9ccf32c62274bc68a5aac8b45849af517b8b7a11cc27f5a69a182534ab90d721356a295ae08c269245e742a844c57b2111725e528811b392d634e23499c0b59720dc529850b37b14d0ec33934304025432b2dca55015a543455e965aa3bb561409191dca20f441cd658f9931a65042907d20f3831713601d94ceadeb126c26f9818bb3b6becb809a7d370b47a4d505d9b8866522aea0d1093612507c63d8c0717e60b1cea456dd94a2301cb2e9098ac836b2cb2090fcbb2305fcda0559b94b20e7cacd571d8a567122ba6d74d1f125c72af0c591065a5782888c3a32221472e52d859123954d469a88a52add7448cb755315a62a5f32b1adc3d2d0546f652d85bd237944462c981f9222147468919d6cb03749ec4b3981ab9b3259c476893eb16f19fcc5b5aa199ba6a52d91c4a315a2127adbaca5519be47a46739b8aac132274b045b9591be296c2b99b94b28b29443489944a1fb43f4d658f9931a66cd2a27db09192e3e64e9f8c7d36696de65298c7b263e6de2e9ed4273a795666a039c3d285a3d5cacc56a5a80e70f4a1696832b313ebe7d78a58a5a34b4452950599b924162d88cdc9362148de6e49236a867371cd88585fb0be50cae59d85f1b655a9eb539432a22b33fc88a5a7d99fe) (q (ReplayFast.packedGroup 6 0x62de47098b6b5476a8c52a5bdd83ee6f72b29d40f2ca570ee2879c3ab8cb1f0ce3256d988de5b62a52c3452949687e0c29a1eb76f3f8cddb57f191425fc2a07d107281d4fae52d87bf27d628a4c6b53eb94b20c6452d87bf2372635c9f5984b0b3a48bce1f9c4727114fae52d87bf2696612c9f558d7b1ae6d9aeb3c39d14ad70e652c851b343a0c64ce08a5929b653748dc83ad3871571e1d695c6b5131304d449b22b6cf296418c91b9309665848ac5d7388d246a629691a8b563551c83654ff94a2046c0259092a29f29440569bf335e1537eb5194de9ed729440698a590232024cbf58f6b2cbd4d46ed8998926a2453cdb094ff14a94d469a89ab1331276c2d58d14f3302453ced89ab10b766622d58ddb114aa6ac4eb9914f36ce759c52b5b67bb622954d589d7336ce6f0aeb9ca5b1452460adb3d14f36ce295ad58ca553b626ac45289d733562453cde19d6714ad75ceeb9860b0d1a7342de1ca5114aa294c419874137856ac6d588a553b62709c8a78a59075610cca735ab1a29e0d941b38a5914aa76c43d99101356153ee9889618b5cf259c44288c6a29f453cec653518e96294c4e293510f021df44dc8fc51312262c4529ae729f5453eed899890b7a453c52b9af528f611f42889c63069e6d2a8a7c5bd3b62453c52a847d14ae6bd4a3d95950f664404a388fbf20f26832acad14f14aa2964ed8847d0f664404aca52b9a572424a8a7ca53106611f452b9af528f614b40b1914f376a63643998a5927ce6e448369c7338b21e7491f514f8a5a11f48a79db112ce0cbc529871110662714b819608b5eb76c4cc48a513b6225a4d7a9db114a21a4423e889d385e2964c3c91bcb5eb29543079af4b69716f4da55af594a21a44d7a54f9afe6753c87f5db1bb6211a4a7c561b94ae0c64b0d54f7917e2c9446159efa54e6412c4cc051399953e6ed894f9313276c4cf782d929ee6c440cb859b398a5cdcaf78493251e4fd485582092262295ac4cca59380a6322e62d9ef05b20a74e6290abb9ca6eeacf7ca55251f20d43429112b98b1ecced88685106a6c442de829d14b6283c2968a572da673144c3928f33de23d447990ab313220b4b9c87e920da601c83a9bdeb98b731424993d8ae734a5452854f9bb6214b48d48a56b6231a14d889db129f2733c4b6860f113a5ce419789d511795e9e46f97a6b6236c44a7c82d90f7e73aced89bf938362964ca1889d39325cdcbac9b1f35d1724e283857f08864e62e0dd4f914a26fe4e0d90b305b273ace4b9db136227014b9c9bf30a5a166c0b19b993926548c08c9b1cb83753e4ed88a5137f20b64e759c97015a706c2db85b137e6166c0b19b992a46024c1fd9560b7f353e452880ad36220b643df9ceb106a6fe4a7c8a51015a6c44ed89ccf0f7e73acdf5973937e614b42cd8163065e56bca91973729ee5f443a094cb292e5c14b0493212acd5f462649ceb14a214b4e49819714a65f44528852d3926166c05682d939d6065c144829d0b625c1c7b99c08afa32274be8844d2e4651b452b9c6b334a559c8d88a64afa3166c52882d92fa24ebcc2483a532d56fe652c9c0511be6fe4ca18f4303e65254dcd889d234e5f449784f739ee609bcc9a844d2a714c662cb9318a34f2944d0d91a6aebb1cfcbae54f994aa1a1441a9112b69f25048f988f329d946a62849ba6a9ef142452b5b11b19276c2b83ca5320e25234b8351a794a2028c0929316b63b296452880ad3932706cd8e83fb01260f848d384432ac1596e1cf99c32c216c7e52882e9363d4c8693d9320ba5741c41929d2aa70359ac9c05ba9b752596ac7edaa720d9642eada9142a9bf41bca6f975cab435684c8598fca8cf37d4a335433889e0d1cc945467a8ce50cc70059d19bea5104a1e8e0123a6377c7bb5433a8666744d885707ae0e53da9a3d267268e46a2ed3cc1f0df23072ed8ddb114b6769c1059b4ea4331d2c4ea8fc4a34b1d2c8d2585d983e30748db86f9352146a68d4985ca84b0d34a1257098ae676a4e0c5da7b6c229529c1ca5302fe0afc9c15b4f94b65e64eb65425807e146c1879424af670ed41dc947cab6b56d452b55c98b7e5722a6ac8a739e56bc652880d335e176c6e2d9db0bb5f0654b48956da9ba55b2ed8ddb13b5e2944a6a97b30b36012cda79da6a13f56bc84f84a4a9ab295c44e87bf29aa20cc96b9ceb0e8276c452880ad05d276bc2cd81632e120c644ea94d33a0e48644c98991242a5cd4a7c975f38ce45948fe9a1b2eb66704e5d922eb69f0734ad794db113a534aa6addaf29aa295c3df88f311ea42acda78a5302fe22745289db10b36058cb829a69050641d4a4c9bf72acd53563df874b369e76bced8859b14a202b444e9a1b32c60cac0b19ceb2e0a5f44ab35daf94b276bcd8788df14ae2944e029db12f660144b84984329aa3edced954d5b80a1d04ed881632e124a1cc1494d5260d719e3a096a138cd76ceab3950cb98f2274d6b5dafbb5e6c3c52c5daf94b22844b8487bf3b5e731cc899be8b98b11bce6251138e96444aed8db6114a976bee028a58b9535ed4e544fb78e825a84e3387bf29967014c89927d11ce1facc175c6793264304919975ca9ab1d043df9c0529aa435c38387633226719c3408fb6a9ab1efc50894c90fb2701ae63ca5114ae294c52c814f380a5a844c8899329b6146ce639a1d3086) (ReplayFast.packedGroup 6 0x662ced75ba1865a14dcad79ba109964dcaed7dab7229a76bae56c0df2b4a5982ddddbbb14b57026a84881725514d4633f9d1eba9b1a0ce8f53d7944a4f5aed7d23313aa62c2b1ec2b72c796eee4759956a2e34f9452d917114ae065455a88df229a6eec4c89daf0b366fccac39d4d32d24d445289c972d22559c054921d381176be9f28a5b22e2294cddd8a553b5e237c8a69cad2d2241dcc199651218175360ca8ab530867534b485cada7ca296c46f8a110f7256044c8914d26a3481455a958732d24d42ed7d3e514b6264452b98432d2241dc86093e514b6237c8a68ab514221ee4ac0920530865a44ed7960d20ee60cc0c881952196037cd368199032e6dfce5693e514b6610cb488ab51ebe6c3cd785cad92da182c4a5894d12a272b4a7e93ecbb5f29440549af194a26bc422995af0392690adddd17127ca296c46f8a11032e294c8a5971530ce655c10098b10b3a276452a8ab53776058c0559daeba9b02acc22859b02c6559cea65171b31a295ac1ac987394260d48424f8b9f1645c2de1d43d37854526a0d9104a70746bc7e753e588d64f92a00ccdd14aa5004ed653e5913a4f942df9383229225b433c909ca7cb4e0cd8693e514a605fcce488df2b0e45faaaac8572aa94e0e9f2938314ad4c4e2b69398a18f1a2c8635861b36e3a7ca0b943f2fb6510c73b98611d124c4a956d2ad21d9596622b80ad2cb14f969f29149361e3dac9f288e32bfe45227b5c1ff3ad94ade8ce8e6f1d064adc6fa92f7287e6c847b553e588d629642c881ff1e7616fc9f2914912da2274b4c922313e25c42911ca590b2207fc911889d13aa62c2b88d46f218175de068915eb87359a4bb154839d4e505a9b6c7970f2572b6425885d14cd51be347946eae37167425c52b9886e59a421457fb92a220fcbfd5149b61a294417080d122920aec8a2514994a24524c8e81950b5a16d42c8949325714526d868a5105c203448a4535194a20cacaa79351099a5c6a95cca5105c20344b48832b2a9e4d4495c57e7afce70d2b66c7373a094d460e281c90971709e4e2921537fd445e7379116b787510cde156bd94b628848c14f6ba8866084e68ce6f1d064674e685b0db61a5934ed8520f8a36483ad86db0d08d2536cd675b0dbb626c3452c8f6b11d65af4e138a5326a25b340bf8a5739e60c6428d803f083e72b42c2936c9ed746b452c5b0dbb622964d8696bd0f7e2944e138a5326a23dac79880393b4605fc52b9cf30632146ca419c39083e12449b64f6bb61a76c43df8a51384e294c52c93513b46295ce798419083e70e47b5922eb61b46b452c5c27b84e6c3452c8a573aee14b4ed89c270f7e11a42849ba712ce5c44a7f9c9f237153fee138a573aee14b4ed884690a126e9cb88896714b20c6421f8a5105c2065ca7f916f393e76c4a7f81633aee295c52893510a1211a41708a59063210fcb9393eab93f22748fe90c0a2df45bc52b54ff94ae75dc234850929fd75deebb94db359d75deebb81630e82295ce1387bf3b6223ac9a8889d393e45642c4959139b26a2452b8a5132822964ae394c702c673ac18c843f387e0b8452b831903220a5cb48911d2cd254149ac90bd24863e2cca85c3fb87e046c8e35c3f94ae650452c95c702c60b8418c843f387e597c10393d9342a4d642489071097a3eb420f8faaacbf296452b843f223a41b4b2f94ab388e3e8c0a69950a2b31d04ebb8a5105c24d44e759cd922b24854e835a89a42a125424596213511736644e9c273b627364b889a68a2b3294452c8a570632129426598f5225e10fc8e38a59387e45649ce84172eb1471e02590bd0832471ae4fdc270e822274ed89d7726a273ac52c8a57063223ac5149c9f2b366f544c889933a126c7c84f914eab37227452c95c939b25c44d345d77b84e76c44758a553aee5996a6d846b2cc975dee138741113a76c452a88eb14b2727c52882e139d6295c21f94ff242a612cebb96211326566ce8454ffa6a2296452b83193b62709c4758a55393e10fca7f9c3f2d615c9ec7a9726a9ff29441709ceb29fd566ead79c972b3563468e9943f36425114c685b3ba8824feca229b3b2895445e88b95bb282e5f648ec9104a2df00ec8b796b4a56f51046fe9443285a4adaed2cdfd3b4a3f2a95bd44930424adae13d1ad14b14436a26910cb9a35d0495b5bc3aa9263428ecd1d9233a5d02db3ce77222d569e6c896a6b1a35124c109419336e441474f98d0a8975124cdb910da8323a7c88698d1a82e506aa04d4091c2a634287cce1321f16186c30944ab39f61847475741ae82512a88bd7411d1d50b67018e18a8833804a20542b9c023862a11d4232855501ea03942ca84f509ca1654199da25062a0eced12839506e768941ab51f3b4ca0c57d99da6506a827c93f209e25027cccff9267143b687690a72212325ca088f9919a24ba47e399853662380470b98212e823a3467397011b3236b4d5c8de91bfa384cbec8e771d123a8495a9a8f284650b4a1896a7238a50f4a21944d23b2445cce78efcb5b36b6452c4fd79fae569ad60cf233581635e1cf9d9eb2e71a0ccb95a5b9fea696a7edcfd91fb5529e79594a6a63314a498c5ae791326b9ae48c17f392144063dc9100aa3f19fca8f56afad5e2962e26dc4d14ad736e7f28fe939b5669e23499a6b92716c4e49575d8d025d72a55c3a92955)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2994c74935aa1ab1a14284846911d64f4c86a9244a83b295c52c8585283a52c463d541d9bc22fcca0f8cc9288e5ca46849d3d37fa3f1cad391c5357a4c7c52b8cd1191e5044ece941d27764f166d29b3d0b8216dc2848a590632161427b98f5094a36446cc8dad1b22387c52c85851cde37848ce976f098e1324c599ab91bd23a0c9f258b383e65eececc981931654eee6478bf328224c7c6648cdd352a2954684941f288e5ca4dfe8fc70b823784e9e95a7238a3344ece941d1b4a6cf470f89d50e6e754ce928d9114a23024ac39dad1bc237a452c8e6f233a3a0c9f2541d8b827132d5eca5714b21614d5e941d27761d2c4ea8a5714b24f14e28889d37114f166f08bf3283e3324a23972937fa501ca0e8d912862334452c8a5727766094dba95a7238a29548f48cdf263e1d2c4ea8c8f18f65044d7d9a95320a728ceae982514aa6ee452888370e96275418c8585085e48d43429acf333e2274e039cb73a0e264c86090f502a205340a3921522ca4f14b349357216e6f849c85abda962294a9c8d80b27214eee52c8a570b0a52c46f08bf3283e3324a2397291a1274f4dfe8fc72b4e4714a0e89d514b2295c18c858519a2323c5298c7b263e1cdca089d9d39467574217968f113a26d4d4e9b89028e59a41cf9c26a8075f6ce09959728064feaeaecea71cde387ce26889d1d066e248ce9d5b37855a3e52c83ad23d9507652b8a590b0a52c452b8a5914a65074b4788370e6675745298a5906a247ac9dd5d5d8d0a60944169d5d21ea2944e269bdd39ca65748989abcad1f5074bb68a56a7776ee4528576d9bc2323c5f98c7b28223324b948cd114a64c7cd7d941f288e6ff48f49b8b1a127674e518da5280e50bcad391c50a12296418c858508d2717cbb792c7028e5db49dd9c4caedb37d494f91d337ba337c8879549226276b4d5e8c071b22470c957976ca777296418c850931a6131c264846903e6294c2c28351085e4eecb47835114a6296418c8509085e602c234873713aa4eec96381512ede1614e2f81f312ce62ac7e092453166294483f98570c1e4a2c9cf9c432b815a3eb4792d3073e64a42cd961d253e5aec1ee9644a83b294c52a8a57253e295ca0e9c4ca53f142452c84692da64b1c0a3929f06ae44c47ce9563011e4a54dfa937aa53f275439b9abd14a2183c42b867929e225b493899dd29c16af652c96d306321424c69976f08d21614e2f92952d0e3dc444e84ff3a066af4256929f1ef6450c051989107d1713647597bea83b142452c858506a262ac23494be9f834d5c52c98ab0b0a11a4c69929f37fe02541d683a927125a1c7e0941cb1af576cc6b8a58a83b55ac8da576d9bc237a4a2e8e83233a39bc52c8df533a2474cbb69b3f27f65114a0e544ba87e512ab23dd9d2e0242648db99caa82b5134a0a5409a04a46dca045587999266acd4593fca8975114da2944aa7cb36646fa99d128ce474ceb18dfd288660849f2541da1f266dca0e58d1b1a22962b31d1652cc642fadb7ccdd19ce2954b809b6f3b395ca6a0f9728bb5f378452c95a73b5d69beccf9a6ea797296c47993caaabb296c4758a29268972b652d8a2939594f96cdb97db283b3a7c73b8e8934896c36d86889d283a0afc0bf93e514b6557446f95872c8e7134528916729224f9452d941d057e05fcb23914b29b66fcc16c9c9720e2724452b555db31a295aab6d56d20d976bee519b41a38a6f0ad86d491361a50740bf9b40b95b23649a25a45ae826912a48d49127ca296c52a87b9361a5074e56889d3b5e71348a588df33aa2944a6d95870b3a0b84e4b9167245e553caae5167b436459aaaec17f05c2581ce425daf94b25244e79941cb95b295c9f28a55395a76bcaae94db283a146c0bf814f2a8e6d0aaaeca5b0f72452ae56d41d14b273cca48ca5727ca2954a488a5b1422229c3dc941d392272b4212955cb95b71348a588df14a2536cac3958105c24814e4b90713436459aa48d49129b6557427d93e514b62954ddd90bea923524452b5bc39bea474cde1508594b628a48c29956a923524452c941d2aba13ec45393e514b629543dc9c51210a296aaaed3e514b629543dc9b0d283a55745289cad389a663452b5c4d94b6452c46f9c4cb95b295cd869cacbb5f296c46f986ca10b261c842544b9d0639bc8ce944aa83b294ca0e94db08d222744ea98b0a10b42143a18a5b141e421439e9bdeaee35dc452b541da7ca296ca0e9b0d3b5e0b6446f91712b0e4f32ed7ca5727ca296ced7941d11be45345088a5530ce2644cb48a510f725604902987f2b0e22748b892b53436459a95adb0d14a20b84e4b90710576717c10f915ea83b663452b55b19cee3a7cad8941d256a506c8825c4d9322264ccb4510d9d4e4432ed7ddaf14ad56962e098b0b777296c5149bbabb5f6c3406f91713b5e0b649e65dafb31a76bc52a954727ca296ced7899113262954cc688df0f722844ac09205130e45c4ad28a52a4ff29442299166aa8f4f9452d984330c6551c83a994121824974528554781be558c83690cb2a8d5696c219b0d0576618cad2927f057610dc06f803b389a57c47a9906d0116602293fd071245e56bce2f814d02b208c410f937103825a2aad2d8630576037c1a995a52cd2457c83b927f14a168b68c28911345976bed868a5327ca296ccc68a1111be452cc33820114aa) (ReplayFast.packedGroup 6 0x4a5ccf750f7a1ee6a2cc825a879b4a3644b948cd119ce5c046cc8dad191e6ae4d439d4f2131556eaad92a722f63fcc94b53b5944e4ed2db6ccc9191e6414db690f6b88b062c15c85850a163e3ce22512da25a296452d81ff08d6472a896d35b14b2295c896903336f662f4e8c9a2914a96dee52c935b14ae44b48198a5136f640bc52a96d3318a4bec33c97c3311a6a0c2c29920a5f707cc2e0980d25f568a6d1498bab6f74d6c896903314a219e44b6902f03166dec44e933aa60b29641cf9305350714440c582b914b2161418c9a832d266d64b7f84cb1ef55bde15c96f6a8ff51fc83656f783e60b6cc6297ed2cdd40ce9ad8a57225a40ccb7b8a59205e62f4b698511399a5b0cab15ccda25a4d6c817903314ae5bdcc5e84f70a2229642c283192dfe71160c582b9029e5a4c7b79c44adef746452a96f7389940ce52c912d14ae4d6c81998bd205e0ae40c5986f03f6080428896d336ba5fb4e669d032b1e5b048da8103020e04248a1821704324f249d899e532bd40cee8c9c4314a968a65288679389a68a42e09d04b177294433c9d1914aa27544c39c4d34527414c5d9309031640cab7bc5c12ded710e0f999953899746647591571452576c475889d13aa261ce2695213a3226c43a787470e9a5f24d289662a2af28a4aed8987389a6984e8cdaff3a2e4d22896d35b205e294a7edd7bb2fca54e47ed502f93aa261c44e89c5230d4bee97d8f7ea677294430788572bfa2754af197ab208e4cec817912cb4531d3c3a3984121ea68a2a00db6f28027464b169652a0672754528860f057210bcaed897314aa475cc20985b21ea68a499a90790e8e40ccc069157061a710ab7bc9870572296421781f3246a5bdc3a78189030a5e7494393090a36447418696df26f249bc0d4999cb4c316fc4c38a2934c21d1c3a6918533724d24eab87cd113651cc4cc97e8b4c3261c4ea8fc5250e228444d9d57231a4614d30934ab1a3271439b89b8a21f36449575a01b4022942e07dd3909fd5db694b92a6a9c7051cb34535ba6b629642c28a572962538cbb687cf14ae294cd4e8a53333e4594284868514b20c642c284692d96051ce078a5908d214242c29c71297d703e86c95df2d62023c04a9c0eaebb1834bae5a9d8e661f3c3e8868525926224860576d94b2161452b94b12eda27547538a5914ae0c646f08bf3283e3324a2397291a1274f4dfe8fc72b4e4714a7185851b4a33446478a5318f64c7c39b94113b3a728c44e999f136a26c4d4e9b89242a27cc4c890c1028e463483b910f3b5a37a4c688e1f2cd262aca5f50e993aa1f343e590e92aea4b2294ec7e12b995db652c8a570b0a52c4bb685b70b62295c2848a590632538c1008585253a634c2639abd37ba023c1d282852e7a6c549805abdaeda170470f8de117e6507c66494472e526ff46848fc719a2294c98f8c8f18f65044ece9ca314b274f4ad391c514ae4a74d5e91d31bea5524c108e6f2882510c55b85b70b7a142418c85851b4a11a48ce9c5f2ede634c26484c72db262cc89889d50e6e470c6c88d991b5a6ae46f48dfd2fb639dcce795bb348a5184a2f93fb244e443c9fe9d25ba4a3022d5ec5c138994a766f08bf3283e3324a23972937fa34247e38cd114a64c7c6478c7b282276746d29b3d2eda1704ccf8e1f0b6e16c452b850914b20c64e9e95a7238a538c7378a5519ba1f343e59a95336a45948ce98d3098e5e34bc2896d14a230246c8929d3b5a37a474193e4aedb295c52c85852962295cbb69abd33515db652b976d14a6295c52a929f31ae7132c68ce6f1d064674c6850ad857242b2a71ca5939fa29642c28a5729c6296452b831939b616148fe89d50e6e22744da9b8932de5e3490a8415084e108cdff54e3a962294a8fedcdb14ae6af4cd4c89d0a12296418c985b0b0a11a4ddf96d32d96051cbf68a513292751cbe191812d626234b9f808f3ace66a2d5eca59085e03c407783190b0a14241a8931b258e051c88e9bfea803528cdb75cdbb9b64d6e52d846b14b607fc8e58a58b9b7295ce6d935b28026af48d98a553772294439b8a5914ae0c642c29acf333e741c44e82db29b6430414e8289242a709c8fe9d3324f64ebca715cdb94b2294c2c294b0a3671cdc4ea884f304619f4b5092c92366736c38c9176a80350045f9941f1992511cb949bfd1a123f1cd5e935b280e3644a188737263e27547538a5914ae0c642c28e6f19a2323c8ce94b118f65044ece999f396e741c44e8e83029a26c4dc489932182709c8b29d351c3e7134bc28a513b5e49ecc0d82db275d500666e8a551bc22fcca0f8cc9288e5ca4dfe9407357a4d6c6c894311a123f1cad391c50e6e4c7c4ea8ea714b2295c18c85851cde36946688c8f233a52c463d94113b3a728c6cc8dad333e72dce83889d3a4a3a0c0a689c7138226c4dc48c0913264304a0091650cfe709c70f9c4d2f0a413cce88faf12d64bd4cef5c2794b210bc2108425384d4d6e52b8a590b0a4d6c52b8509357a296418c858519922fccb948cd1283e511cdfe9407191e4c7ca0e9bb914a23024c128a5519be6dd48f48ce7285e0a7414485c10b6216dce9990d52ece4f14c829a952822426463d91b72972053c9e3999ca78b3784ad391c527894d6ea588a52b1d3294c28485852d86648498d53c789b2126aac2ca51250656149d793c7089a)) (q (ReplayFast.packedGroup 6 0x692ac50ca570a365b04c219b5cb07f259cc1f9d4d2181698e0a79795113a2754ed0874f2d364d6cd878c0914a23424d9c8a57258a31f40c281893062323cc21956334f25bb46c899deb67322744ea874f136260c4ccf8a572182610cd9c5831913a254c46f9c4d306148c6bca935b11be6c3c528919d181222744a989d51d4e2fcca0f8cc9288e5ca46849d3d37fa3f1cad3910f1bbe47146d28cd1191e294c63d8a57263e667c39b98b1282276746c89d0736fe4304d9e9ca31b32271c33f8633375a6ab46d6894b01d6643c93d896712d637a4a338df5329e644c6fe945d2896677c93391fb2f3d5e569ad9b0f2f2a0ae40c5935b14a248c4bca8a5126b65e3c52b523194aa07ccd6197df30dd5e3ed7f814f0a160ae40c5846912a6237c4ea889d2f1e1704e639785355a594486098670b12280c50499a3246251a4d3b90c112d622744ea87373126467c3b2953d34c62124837878b11665e02bc7c14f0a160ae40c5986f03fa07ec8989cef061e5e3cc509caf006e5774d3a81bb0c221cdc97b5a77ad82558cbd752f78f3a1e2ad45dda735155e569ad9b0f2f29512e737944ab677294416d80eb38a561766048a5117e65524a158dfd1bd26174ed653fd94a203acc6994852ad67292c2ed85d27f951767418e6f28ba50b4d9d8df525ee512abcaca5108d24d6c46f889d14ae1424bca97852eae6164d3b919d1cde5e5470f910f1bbe2fcca0f8cc9288e5ca4dfe8d091f8e3344529931f191e31eca089d9d394674f4ad391c5389a37d4a2094431b4a6cf46c88d9926b6295c6048dad321e519cc109741113a5d5cc2c88df2f0a1cdc4ea9d532a8216f487c554194a6227439b89d5333e4d6cbca9aad218226f44e089c711be5e144b59cc725ea754c8ce8e6f1c3e443c6ef8bf3283e3324a23972937fa34247e38cd1263e323c63d94113b3a728ce9e95a7238a71346fa944128863694d9e8d911b32294452b8c091b5a643ca3398212e8237a46fe975730b214242348e8321f215cc0ff9da9227e0eec1de96872a8246d466e99df21ea4fecbbc9c13243659cc73b9a31255969de52a81f305b602b4eb4975b382168c6be291b72e1143e673798211d0666dc6f48dfd14a243e4ad882db015a5f6cbad9a90af2b295c2848a5108d203acbca8a5101d617049ad910f14ae294c39b89d51bbe2fcca0f8cc9288e5ca4dfe8d091f8e334498f8c8f18f65044ece9ca3233a39bce9e95a7238a754cc89984308a656dc6fa94413462294c6048cc917e65ca4668931f1a12323c63d94113b3a3694c878dad1b223662d18cde91bfa50b4a228e832892364487c81f305b668c42cd80ad38a653ccb4390ef02b669dabcaca5503e60b6ceb49c53382143e67418de91bfa30245288e6f1b4a33245f98cdd33be4fecd9f99b72b6243e47048e0b2b2e486cd48892d2f2a5022adbc73713aa754c44e999f11be259c514983f21824984eab98670f962214adb9777397e23dc839929d1235643e6d2990ea21f4d6c88795ad317a22744b394713a0a4d448795587b08665aa8f5ca570b0a0c64d4b9ab526a95f7ec2d8a9d2fbe2c94bab55ada21e56b42c2935b11be254cd878a5123d6294ca588a56a3d722744ea999f0e6e62c452b9d073712430418c92150cfe47cc4a584130842109420d8967300a4912a5ccd0919927674db794011942328c82481f12971643eed69ab93a9e4ff2ad6d35b11be254cd878a512b5a616c07590d8ab5b443c9ad9b0f14a2254c2c295ad113a16144ea999f0e6e62c452b89b521820c64c87907723e6051cb3491eaab5b294ca588a56b1d3294cc749c50a21f4d6c8879b0f14a1443e52b96d3221e5bdc529902f05b607ccb6992952d0e1614284846906325b647b884a52fda740c26484c7245e46d4b379c11012a16dca629818a21f2954eb1935b30fe443acefcbf3282233746649a9514aa3694cef9025203e4aa491395ad1fde561a887ccdd26b6295cecf895311be5b4c94a8e1f17e6507c66494472e523424e9e9bfd1f8e569c6d28cd1191e39bc2c28509233a11a418c94b12ede3dc42528a5318f6740c917931f2822672cbe29d9d352a6cf4bf399ab21b276b433c8c09221e37ac6c89c4d1d064f92ad8ce6f233a56c2b89c42f06a217042c2850908d20c64e779713033e0674c1b8095223a0f5a896d0c13aad4d6e9ad912d396a27543a593d0b96b2964e5a8a5b074615dc2c881ff22b972d6896935b396a27543a593d0aab72fccaad9a94a60b1a14ccf91952a1d72d68969cb5113a4c12e5ac89d13aa1d2cca25305a60a295416d81f314ae44b452c9cb514ae44b43428a593b3e4342e5ad6d3252a73942cd995d31c241b4e81926d22860c94e5a916b311a686ada7c0952d614c16896982514a61f244278a570d0a4d6c52c9d63260a22749ad912d14b2758cda7894f22814c165289ce333c675c430793b5212e1bb437593053a5e227c44c99dd28ea6734a76871910724bccca95d2f92da1a144a196ad0d5a74baca9d953231e4a4aab7d9252e464f228a0c7c9109e1a143a59c5d106245044b5956eb69f296452b935b225a767ceb187c9109e1a14da78943105a25ac4b08831228327544c389bd26064504b405d9f873e1704ecf517b99922fccb948cd119ce45ec7f88ff31f264a5a8bdccc92e5233446738c8f28224bbc8bd90f6a52f) (q (ReplayFast.packedGroup 6 0x1d2c416899313aa7014b1d93ef0c1e653492e9233241626d29f7d35b321e40c4d67963b380a114cb5098230e96275452997c7029e1f24427882d30ae264ca6d9ceb37b2184430690c12cf218cc93e93ef212e4cfc146829125a25894839895320965ebc52b534d8f92261c50694c91446213c4c3874b12a622749a691c11f9a26fc4189980af5f1624bd75bd9b21e1d2c4ea96a13046294cbe3935b109e264ca6d9c050f0e4284807990f0e962754427878b26b67014c8996a13046294c0a787c9105a20e441889b520ba482c4739a6d27de4804a70500f94a648cc52b907730865e54b61979d201d69debce9a76a4171d2c52997c730ae5a8486090752fc6295c9059bd93492610cbca926303ce06149e8da7920e158ee3a589d52d42608c52997c7029e1f24427882d30ae264ce0289ab03165894d6597e3218259e431993ef20e6295cecf984334ee254cb1d5acfb21e6b3c818990f26b61f24e02991324c2288c427874b13aa4f44c2b8831104a20dc41c8a53029e5f1c0c5932938da5dfca81860d3a52237ca105d298f1e1c643f89d28aa071f24427874b13aa1e1c38c87f124fa540a9e8d90f2062213c3e4874b1f995a8ea69889b0f921d2c38c87f125925a8c93e577fa0f623947d89a7714ad40c68188a51361e4d6a818ca55321e1d2c9ad9c052062261cbbf990f104e643c81893d1321e40c49ad97c1380a632c52a53d18e9627549e8577faefe1f443e792c92462632c529577fb80a1d2c4c38a0d14aa2754a64859d03e66fa2be0ca0d130e53242ce885510a670143a58a5514a620dc96b97c103e6237c41498eb34be51f4bbf98d5232e622c510895b20e6467cc7190bb0e1248c2818ca572062643c52a874b13aa4d6ce0281f331e329542cd9be981d6295422980ad37d263c2818d90f104e40c4bfe9339029e146cd24990f10a643d49ad926d38095ff6c879031359d49b652a81f30b366cecd39926ca673643cb50899329b64d6c5299889218259e4319933914aa643c42981f3212e5ff49ad9c050e966cece0892153a0d5b1e91796c6b7d34284a978786b3031a1446f8ffaa243142452a846938224482a10c953113a470482e8ffaa063295c9ad990f2c9a70140758a55015a114ca97903112a6632c529883705b607cc3a589d50d0a6c3cd9d942114aa6ceccc080eb06a2237c28498cb14a60b6c0f989d5104e211cdf48a55033e06747b35be9b7d2536c27f9a713a1675a2df4c89d37d26e945019840a8433f343c3878b260a40b43e887cf21422644a109c8f0ebe420c80e584194123feac68c9d50e6e754ad31c0ad2a5e5fe63fa87ef22f94cce528907326661924c2d97f923255e560fd81fd30865b0c836590fb21e4d6cbca9a6313aa261cc688a533062610446c9a7f22ae54843e687cb2d0a6942c20d90f317a698e9ad9b0f34c64d6cc87979514a26bfc46f986ca633114498c5231930e48cc4e29892b4c7643c8178a52af2b4d6c52a979505b66c3c5285795af2a643cd318a55246261043a79d04b4c74d6c918979514aa632cd878a50b3bf261cc6851b58b82067c07891b4af2b643c8178a52a46329549ad990f11be254c8179b0f306243645298a5130b2062cd61590fa6b66c3cc874f6794a20b6c0f9859b08a664d4d9d80ad21963d9c92a921d04c6056c978590f98122944c87814f05724d6c91897952fbe2fcca0f8cc9288e5ca46849bfd1f8e443c6ef8da519a2323cc1885bf0b6616e42098421084a106cbe499df18fa5044a5c9b3d394643a4d648d9b1b5a5ee4d31874f0e8e1d34b608a56b4c7443c6ef8de926b65e54918990f0572053cc188413084a677c8ce85b90b6616fc44e89d51d4e39bc5f9941f1992511cb948d093a7a6ff47e395a7238a5f1c4d88e83307e37d4a3394411bfa5114a249419220a506ca0b8e9f336e6cfcda29a6335524d92b60d83112a6237c0a782b90a365b049b7966329b660fc86090770c66653cc21906d24ea4f24ab196d535a9598ec3396630b120804bd7583f913a60fa874d7df3062104c210842508365f2452885bf113a053c15c89d535866cbc3a7969b3b4243a452b81f312a6237c0a782b9258a7044cdf9a971ff2162493a955d2c965804ade59df913a254c4ea8737333e62c4cef8a573a0e4304d1b87670cfe47e2be4ca51113a053c15c89d514aa6b0c3a7969b3b42677cd978a5503e675a4e088a56b3bf22744ea874f13625a6cccf81ab14ae43049bc9077061e5e72c87d35b361e443c6ef8bf3191e33246848a53263e5e5452b8c7b2e523344a089d9d181236946c88d991b5a2944c878de9283e511cdfe8fc7330a1cdc9ad92312fbe27547538e6f3a7a569c8e288df12a62274c18999f3a0e26c4dbf85bf08363a0c4e390c1233a19fcdd6894b12ce25ac6fa99d128ce37f4a22944928324414a0d94171d3e66dcd9f9b4533be499c8fd9934b1431d844da5231af2a27549ad88df12a66c3c44e8a5124620ae4c1898a103fe5f24abc846b27f21d3cb4d96bb136227a4b2558a1af2a4d6cd878a51246260c40a782b931425e549ad9b0f14a248c4c189afd233a30247538bf3283e3324a2397291a1274f4dfe8fc72b4e443c6ef91c51b4a33446479b3918fa6b24a089b6f3946366c6d697b91bd2698ca2e58a1b14222744ea999f0e6e62c452b90c13a0e68dc33f86330ece) (ReplayFast.packedGroup 6 0x366ce599c352f2a1d3cc379d7d14ad5e569ad98313226717452989d52f8e42fcc189913113a65bc6fa8ea714ae3644a1998432f2a4ac46ef951d1efe5ee482c90f520ee519c6f490c11bfa18343419c871fde512aebeca530a365e52b74ca5108ae0cb4b7482db015a0edcebe5c5d91be254c44e89d50e961a14e83894b1176213c3e49c5d0f1669b4418883920ba4802c82ca5108ae0cb452a81f30b365ba416d80ad076e434c91c51b38f9246cad4accc91812294c66e8c8f17e631f4a089a9514a25ca46688ce714aa6414aad901f3b4e6db2d4eda9d377175f62cd832d089e714cebe90d3390648bce6b94dd02c213129adccc917e65ca4668941f288e6ff46478da526b6643c52d97f11a1207fce9e8fc72b4e45ec2df85bd0b6a16b470f8ea712a622748c09aad14a23024d0c8df527e65b34e828a5318fa1d3c3a3874d21e60ae4a0897552fd24244bde92ef30b248544df89c32f0a731cd0d8e8311526cf4bf39ac314ae36444b58dbb14aa3374dad99d11b324bd4ed6922728ce37acd9f8dfd21366aa42c88c7d1bea3324bed8f5d282a517c9fd8ddf0aee72ac1d19bfb1f1e5bb48aa91b728094fcec878a5b0ae639bcbf8917b0b7e4d6c4a985bd113a46046048a511d4e387c5f9941f1992511cb948d093a7a6ff47e395a71b4a33446478df508d646b46ef91c527e6337467391172b2e41acb7696473946510495b94431bd2734452b982138be6174b8f8c7b204a6a1a88bccc917e65ca466893f319ba339c9ad97f1321e296c8bd85bd0b7e2274741941f288e3424e9e9bfd1f8e569c8d68ddf238a37d47378953230230245288ea71c3e16b42da943d222e510cc3b9cd13042552452b8d912f3d6aa6d54946b2975686646a97bea7e74d6cbf8990f14b645ec2de85bf113a15cc0ff9d6d11c63a0c5f9941f1992511cb948d093a7a6ff47e395a7235a377c8e298a330b2254c8c08a51343616442358df51cde30247538e1f0b5a16d46d28cd1191e0b6c9f99935275e4c7c39b8a571b22741ce2f9985242a663cb849c11287a5f14d0c8f7527f2510c84c8fdb18f67344ece9b3130ba60829f9ccc92e5233446848a53191e31f4a0892ef14b607fc2b993f3057229444ea859531ee09948248a5b0b2a294c0a782b90ae63824d54998f29b26cbc28a83d936e276849d95049a092377c1d199b3252a61aced080e7358541267378df51b4a507c66494472e526ff47e39b3d3a7a569cbf39ca32882510c52d81ff0ae64fcc134904914a202b416d91e90572302488b954919be608412899b7343e5134d4791052fb2505c52b8e9f3ad65fb4ac251179cde507ca2397293a7a6ff47e395a7238a50f4a218da519a2339cb809ca32a926084cdb9117289a39dcd4797db220a37f4bec8de9282e3a7ced68e95250666acd8395f4a2f7643cd52555b999231f45298c8f17e65044aad972919a2339cc82966d22f56a56d4a962d2ab544566648bf32e523344673941f288e6ff4dc59115351657d2bcfcda51f8e6614e519b312e024094b3957f1b21e296cbcc81ff3ad96e16dc59b8522294bbe6049d9d2802307c60e97c50dee4bba7f7d02d2435543e342950ea06376b46f4590fb21e4d6c4ea874b20623fb47f786072fe25e7c42787c90f0e1e2c38c87a92cf2492cc8790312fe24d6cbcf874b13aa181c42787870e3259e4c688a5305721e2c3d5907d269a053cbe3936503160a5cdec814f05721f247d896a31ede295cdea846b241d492e528924b0cee4ed4be58fd312ca4cdce9887f12a895e7ec8790312fe23fbc7f6874b13aa4d6ce02979f29b626444c991952a32643c81897f12f3e26448ca96a126b6430493e909714aa181c83e874b13aa6404c8790312fe25e7c9ad90c120ee29543a589d51f796406c80878714a642840f982db029e5f1c92f9a4914ad5466528951910a66a64ddc90e12142294ca9497c7201d3ef63039c050b363ef485092cf2ffe1e3452987ab0572053cbe3936926ca3cf452b94c9b08641b2bcfd90f20625fc4303907d1fd61d2c4ea935b380a5e7c50694c904021f443e79195246659e4a38887931060cbcc708a510cee214c99b99eb24c953269ad979f141a2954818907d1fde3fb4c87874b13aa7014a64859d335a4d6cbcf8a0d321e53242ce8a550e962754e029be926b65e7cc879031380a295450694c90b3a181c3a589d52f6602b42298fbd21421e348069d13141a53242ce89d507ce0cbca7b5be983e66fa2cd6ca512a3219dc4299a99335a4cdc85097b324f6425c0f99a9b26c167aecf590deb1c329542cd80ad08a663848b59963346657dabcfd90f2062181c7f78feb1fda1d2c4ea935b2f3e2944a8c867710a66534d4c86e934164cdcc8090072142425c52993c1029e615ceaa9b690fa21f3c86f865b28aa4992db4ca5536d20a44d51554594065322bcfca55321e40c4bf886070e9627549ad9c05015a114cbcf87d10f9e4654964923320f626f490a9545040241f487a912114ad5516c80878b2a8a54a452987ab065e56e49878a572db24edc01b9c76af3f4d6cc879c0513aa1d2c8188a5536d2114c30381f339d66fa452a81f3015a214c414881d2f3e1be49e090070f1a42847de969725b16da62ce859524c140c6c87935b20624d34818990f0e962754db4935b321e40c4d6796a13046294c0a787c9109e)))) (q (q (ReplayFast.packedGroup 6 0x2962ce8d9d128ce510cc109cd0a1a7039c869596194ae6584a589351361e2962cb0d20f26b64d44cb08a53361e170452b8a590632161439b89d5113a755acb0c9d514ae7134ca48679361e2274be18a593a6a5ed447983190b0a52c4cb09c2323da579c5298f711f9e0d2c85f846924894d469a8920f26b64a34be494a52fbe16fcb6c9c5d32095b669ad920f251a5f24a5285bf0b6616e49a897df1812323cb6c8c7d366a295c529851b029e0d1c5288df51d4e4bf46c88bf3283e3324ed394472e526ff4a188cd11cde3424a5c8fc71b32617ce599c3533a24674b7494b119ba6b246ef92b13572519c6f494451bfa3a0ca249419217e104c8829a493566506cce594171d3e66dcd9f9b4536363822b6cd35b241e4a34be494a50b7e4d44bef99050e6e275485f889d11be254cccf9d0713226dfc860918d138e19fcd36920112954d46907935b251a5f24a528a5714b20c642c29b4f2962294ada7c73713aa2274eabdb893aad52965288a57306242fc44e8a5929b60c642c29295294a69dc39b999f396e741c8608147242a47cc8ad95df369e4912be4ca572f924d4452994b12c9a29629a8d28d26b6483cbe49da3106e0a8c8d98a5511d64d4415096d9053a0a2452b834713aa294452c96f506321614df39d332bca48d4a6d9bbf20da4914029962326ee4854e3657c9a51a295c90797c914a652c452c90e914ae5f2452994b114b260fca5950e9a1d22952be4d28d2966536ce26935114ae483c52c83190b0a755e39b9c273a0d52ce9ad8a51389a115452b834711d6483c94694b3251a713447593513aad52ce529814f0a36688ca598a530a3627542df8a5101d6104c44e97c91362619c3a797aebaaf483c2df85b30b72295c9ad8a592962161452989d53162226c4509d5714aa07cc8f557d59326430434197d4adeb29642c2829d0b7216cc8f5ca5108aa03ac52b834714b20c6421791eb14a61cdce7a935707120e1cb7a8a59012a73c4c1d56f5a2320534b7a98f6bb4f511ca035b1bb5226c6ced392aea51b483c94685bd14ae4d6c2e08ab7053a1a14e678a55304663a4d5d8a590b126ddcbbe9866a51b483c2e08a5114ae4d6c946977d0b7a6ddc8e4986714062824bbe978f2b7e294a946d20f09ee295c52c83190b0a483c55b850926b60d2452896cb31ea67040a38457251a4d9cbf69d0328b63ce48a1922f23ca02541b49388b937053ce4d57cdaf9a1e2a8e8d1d114b56aeed5d8a52ae271d3c3a59ac2a2f3029ccb556a9b4ca41c2bebc12b2125483e9ad920f2fae11a4b54917914ae5c4ccd3819d033e545ce678a57063229549388f9d2ed265248f65179a6b6483cbeb8a5114ae669c0ce819f26cd5c4e52b83192e2645e4b47c42f2d1d5aa6234852b0b0a294ce22992138965aa40fd9324a6cf4a54bb45179abca295cdeb99a70a1245e2bebd7d7241e296c0ff997aafaf295c9ad920f2fae07fc2b999a7033a067c9b352718cf249744a988df0e6e4efcbea89a90c1e49c2bebd7d7303258cc52c88df26b6483cbbe986714062824adfc737113a27548e097851382480690088bb109256fab19ca5714b26c3c9ad8a59241e237c1af8a5112a6669c0cf819d0a1258ccc2194f3352a07f4ba39a79291216242c0842b2c964ff2d4ac46938be11540cf819d0a120d7cb19984303fa69e488c9a9538315df646f89ab355a594486051c98692295416d81f3309a166c0569a7338c2448488c9a95809a4792c0cca55241e733c9ad583b94a20b6cc1d812330323db2b19c19f29e65a1c98d9412b6e711d4db957d7a41e294c9ad84690a165f5cb19542988aa0cb4df75b73861e6dca907d20f285145b68b68a5aa41f483cd4a95db2391483e907846b03fe5df47ad935135295df6bbe8a589edf11ac0ff8573029e0ae47b74f5b94ae483c0ff857314a60ae4abc9d6b34ee3d6c89f5a7794a6053c15c851b34ed483ed4a9c4d241e296452b935b01d650ca907d1c9241e56dcd4a520fa392295cd4a8a53029e23ac28d935b344652cca588a590572483cc37874f13aa2274c1f89b0a41f52c4e2e8a58a96758142c49d74a2f33cf47b85c6dad1a71b48bc51c9a3926a549ad94b3389a2964af28a5706321614e5b814732f152ce8e49a9526a31cdc4ea889d12ce667c9a894b2a393294c8e49a9514a6483cd878a55388629428e4ca592962295a907d20f3529699652a82db03e63ccc79a98eb155e6992907ca532c9a2964a588a56adbb2fccb6e5d7583fa558ca6e9d74a853296c23581ff285152c62c294b0b0034974c004f6f9ede483ad4ada95354946ae8d591c92f6a6d2452c5a95913a4d6c85f996f352a6c3c52c858514ae50cca589d351f9e294ad4ad0bf132622744ea935b19922fccb948cd1283e511cdfe940714a23024d4a8a591bc265d452a8cdd19ce4454a179bad383e3424bca999f0e6e6dfc6c891653a0e5a9cbc289c7238a25844b592f520a67572bcada9514b2161452994b114ad414eb808f76b83f1614c129c1f14a56eb69ad9a9514b22274cb7943314ad6a569ad90bf13222274cb789d512a660c446f9913320a6a54ccf873736fe43048c69d070cfe6eb4d3689c71296414c7fd88bb12d6467c424878ab52b4d6c44e996f30625ba45f9941f1992511cb949bfd32266414e2e8d091f8e74f46048a5114a66a54d6482b930be) (ReplayFast.packedGroup 6 0x6a4ccf6852522c24bfade1ce83233a6f0a999ce83233a5124ad85d61bac265aa7f9d5e532d56376c2d867931b93f2652d87b9141e693cdef5b53874a6d4a8b0d1611f91580e1cf9602b8f316440549c78a53310c416092989fd73fac7f99332a4072954325880927495536ba9906ea31718c48c55b7da9b6261c8e557b1a3a66c82cbbdceb32ed4e9e2ce93a6b2c346a452d81ff2352296c2b9996108d61644bd89b7d23960eec52c993111c62944c3185ad0b6a0b84bf691d1113a0144d0d90932a9a5bec1f19202a35346a4d879244a70f294c15c814f34ea610cebe90cb211e41b2922ca5914ae4914cb091a92962294c18c938729c66a7452c83190b0a4b4c1fc83f5270e610cb479863301a5a44b34906d2be248bc96a8159029a126c28985172b5216e4de794c3370d538e18c850938e259b2922ca5714b252c452991a927c20c642c29c4d329219e444e96b12f8674d404a808f22ca3f3c83c90bf0a1211a48989244b7ff296421783190b0a5a3cdff94e3258d46a6cb08a51375246a4cb09b2914ae2944af494b114b27014d0e94dd08da11bc991846915da11aca6d814f0f9249842ce8a291446289c0548453219649541f384b530aa294452c9c0508a6432c9e497eb1f864954bc8874105c24a1cc5692f1138e27043b093b9255647ec13b8279026204cc875840d124a54f442293a0a353295cd94851b32c2053caf48a5138a22964e029a1d258a46a4c2ad8431ec26154c319d7d27a146a6af4996114ae6ca4e288a5914a270148d4991337521f243a0868512a6237c44e90ff380e69b4dbf88451ff56ca6af48a5332c229443429823375157a65288a5732c20b84af482b902fe6ca4b4581fb03fa4e8ad94d96114ae2944af49b29057205fc0a7851b2f120b84c90895311be4364c2d867f228e752452a97d52af675d401b805103765d944539a1b2d8a5b1ca465921b2c2295c52c9c513242536ce2690beb6530ae428d814f05c26ca4906855525865f7c52c55e9abd257ac210841b32c2618cbb797df14a20b8452b984337525884a6d983f2f224e3c836992b2b5e0724ab19ca4ac4357a4af58a53113a2754ad25ca5ad162944ba39ca5245e58829c7c99114a241d402890c1231a553484b98b6abd35dbcaf59961306213dc0cb8a572ede6584af597df11be22745289a1b2bd26ab4bea934330621424dd4957b2ca2294c1709c5f271e457c52b996114a26ea4bb7889d355a5f54af597df11be686caf4957b38be4d0cc3196512eae294c17085090b6e4e3c9b19c5f14a2142415e82b305c202a4903933f1e8a70640919539039654ea9b1d36320d9457e8af956326c7740c02896fb38314e3e284830f271e4d8aaf4c5bd306157aecb095eb14ae2274af4511da23a10bc21455e994a257a40ca80eb30c60b84b0f84533086432c90a96912ac669e4ba780a9394a64ac9de922f046e08cc1119d7f038a126c9b89d26abd76584bb78a51113a5d5cc2d95eb30617666ecc9b9d2fc94e2e0a381fb27155dbecb08a5714a65dbc5289da714b20c642c2929530865a44da795e8bb4f2964528929532c2295cbb78ea717e6507c6649da71b223424a1d944718f6441cdfe8fc72d4e37848e28c091cde387ce268e83233a618c812919d1d0637d452c91d3283e3324ed3943b288e31ec8839bfd1f8e5a9c6f091c5063216146048a511cde4a9c1d1846b3956717c7bd937f236e594c6cc8f772a926084c308dfd1bd26ae46d6915b1b494096de18f77204a594c66e9d4f24a66ccabb7c89d2edd5a3e52c83192d1d5b2e23496caab5f07f47948f2114a203acc3182e108a67294c95974734f248bcb10915f038a45a2b10c233046e6c8ab0fd84314a203acc3182e12bd2065484a961f2d22432cab1962129b67294ba3908f277a56bc11b82332d194d8e83d918d20de42bc38c9362af8b2fccbe2515b88ae456cdd0576f94b2294494a858530c60b8423485092da6717cbb78f712fda740c0289c191ef66244b7d59218b0a7144c909c4b08ee4c6cbf69898af23294405197912fd55f16b2997c519922fcc63d910719a2294cece97871fe65682901d3ff24055e1e6648bf318f6441c6688a532ca65e1cece553194aa0b649345b27a2b66c9aad4d5a92a6159b62849484a1ff2824e275815b0e26052b29ccc918f6441c6688a532ca643fcb3655a9857a56a2b36d7012cda3324ece97011f265682bb6cdfd3b323f2a9c3ca590b0a02541fd839f270d4a9e52c83a3012a0fec9c350259992302487e8cd119ce29445f990252e0269f484199cb236e4a9aea4c2b93a91409687e8cd117e6339cb809a7d204a5db2b62d6c523c63da47b2823eaaf716242c2957b30cd6586cb08a5b0ae675ecc98920f14ae6584ebd943114b615cc9ad8a512bc22ba4dbe55e1a96229644a98a5b3ad6146c2b98f6f0572688c4ea9a19113a00f4af09b7d23a269dcbce88e3343e5d4439b8949214207bc45d878cb263296c4b6993136f975ee0ff8a5aa863483ccb08a5b0ae650c4562867912da75ecdbe5431b2c2296c2b9943103fe296cbcc9b7ca86330245288d9117e6507c6649da7288e5ca4dfe943114a64c7c6478c7b28223344d7d9b852d4e658452d846b241e4d6c52b92fd1cde342456285bf0b7a767439b8e1f1d4e3664e839cb3242a6e04d189b1925626ae4ce89a192396)) (q (ReplayFast.packedGroup 6 0x652452c8a5b14ae767c33c84570692183ccba8a5520d25f0cc4688f311ea6014d378a530a22737cd62907130ea294c87987b9065a283c4c39817325a65ccccc5875863274daca5d961130e295c52c96d3252a5a1cecf867932ea295442b845720d25f0c44e902f311a23cc47a994b14a66014c3a90f3242a737c15c989920e2627ccfc5a6f8cf25f0c47a88f3113a7004d375949b2922944c628a5b39ca296cc629d6532c2763452b8a5b318a294433b9823329275949ad8f6132c252f4e1d973eb9cb2954e729cc30f7e5a52e61ca5526b607cce615d6594a21f24b4a5949b18a296c5289c5b32c2652452d98c53aca1d2c5288677371a5f2aca4ca55399e7632dc6ca5110a619dcdc686ad33c5759652d8a5914a26314eb29c5b3b1a6582eb2ca57068e0e7c2179d64b18b3a0cc62919d14b2474c6fa8de117e6507cca49729387a301c528965d27ee4ba4a038d091f8e50bcda095a7238a50f473794f11c3e510ca248a5b1b2225b433c8da5191e5b744ea9adf113a5f0c950832f3a6a23cc52a97f321e6166ce518d99374e6804d4e8dad1d4e43d4c108469336e757cad89955357271849bf54f194b22944da094f114aa166c52b842f318a0c6452d91a913aa53bcc628a51368253c452a8a5b3ac246a2a77dadf12da227485f94ef33860cbcbd594db14a6757cd6e93552b0e5fbc9395d6194b2295c217896d08d214244ea859b35be748444e832f2f56757ceb0867914ae0d442848a59085e0c6439b883d301671c4deb96752c0671bce359a5d249175865299c712cea71ae1a8842f063271ac9aa9d61011249caa78ca5b318a46a43dc9949368253c452889d5323e215c52c8a570c1e11a41a8896d23261934323923329c2578caf98737135a410452994b520c553c6528885735be2274a789d712c5e410c85f5b41b18a46747378bf3283e6524b949c3d180e2944b2e93f725d2501c6848fc7285e323cb6e8de114b23a0cda0832d14b2295cc2192db14aa166cb2180ab1fe6296419692db14aa166cb21909714ae6314a608a5b2352294485f93e113223f3cc6f951e9fe7294ccb58ff31e46660ccbc5b419c3e6d049508a5ab6832954bf99ccf30be728c7539b40a5b7295c52c94c114b610bc528885714ae183c4ea90bf3ae22274b2b89912182579c52990f332e64b6aa60c34730861424234852b0b8213fc0ce9978b18b296cc5e98c52982733c52a58c594a2631433c99492982295452d898735be74844ea889d2f8667f44b69d353a8e23cc4a790f332964394d0089bf1116223c87a945128ae400c4689ce73ace4292bf9ccdf19ce2954bf99701280270dcac1967eb18b296cc5e8a5714b62964a608a55205e294cb6981f3318a603485654798b825b4c196852b28f265e2a60d94914b65304950540199922944b2e8c0717e65004be252a194a219e442b89d512da647ceb899e333fa4a843559616a983652452c8a5b2982443cc5e8a5714b2296c29596d30b8265e47938481378a40bc52954c1b49e296c3dc8a0f14a2215c4c3994914b25304c9686792aa23f248f393cb11ea294c3a6860930e657f4b17832d29d20fecc5e999994a6295c295999903161444e1991191f0612ec7c88f8cb293294452b994933ee55a4cfb8a5914ae54c4a588a52aad32954ab4925314b646a4a778a58aad355a452954efa7c21cdc2cd8a57063219e485f889d35be741c83494db13223f3ce00832f242a757cc6f951f073e670ca7794acaa63296cca4965794a2215c85f9d711f9d67deca498bd14b5652652c8a573292294ca58994914ae67dc52a81630b36294c29694bd057207ccb2b953109ee5deacfbd94933ee295c7b094bd2e7d53a642b8a5b130e19e45078fc90f7264b4e54860929d15cfe528885714b6261c33c8a57113a5f0ccfe99e33ae26234479894f0dd61aacb9f994b2606585c2c49292b29367dc52d9949205e296aca4d1a914ae296418c8a512d96161411c99492d61554652d9551130e283c3dc8fc923ce5d4acfbdd7314ad6e9ea179daeab57115c02b83492b556266b6992953132665e2409996b877295c5298511297a14b47b08a5938760d442e0842f073e6e9ccfb9881085258748388f7b08a25bf4c5c9d6f351a00dc10d908f3055665e0af81fb332d6266bf6989920d9438e0758a533afa7522c1cd839107a296c508863d12a66c3c46f99d536024e3482590e32f9e401482f902310fe5f5c82b96ab28a560e652d898711be5302ab4d4b114b17006e9a8fceafaf294402597d6b18f11a48aa9805318e700294cc0ad39ad434e8698a509fe73fcc94c52e7a68e4b9c424878e9fe70cb42cd8209040e0a5414c85b3073e113cd858ff32ad260e4b21999b2c460fe4129824d38ae48bc25d814b36d64bfa94cd299089e0e7c10382092ad22b0caf28ff30b366c2c196980d2f3a588ccb1960f24d642a4ccd922f04a609341fc814b26e20794923520db0b61a149065a9d9bea474caa4524594b649149a454e394b6261c9a45cf994aa114c16d9b3b34e673e2842ca5b22a24212922cb312689766679b9d98a15b1704856516194b64304ddd5615864a5854c489962b3db296cbbe914ab527462c8605b0394a21154196859b367602b4eaf9b02b78729646f09b313785660e1cf844f153a16cc1969ac70b3660e4af2999b07f2660c1b081892c46) (q (ReplayFast.packedGroup 6 0x454639b8a5b1422619c8a888e7259164d652896cb361e296a98ac7970f364c52c4dc89b1142213cc0b989b26b5631e52d9651317948e64739ab6b587295416d80ad0b3603ac2299ac303e60624eb49239045e5d1adf7c45314aa02b416d995d37dd5946b2898c72d96296cc9a9651318e5b2c52d8a5708a617041a888df12a663fcb2896cb14b667b452a80ad05b66574a149b0f21a563fec7f8a550b3602b4e61863d142257ec9c69a5723fe1424234984309fe067ca799567361e73e2c9ad77d11be254cc668a550b3602b416d81f33ad269cce679cc3361e227486c863d14225e14d0d985b271a5d6cc9a91ff2e59633652d88df30fe619c50891a8b1ff296c46f98ff12a6296c46f95fb319963fec369960b19b296c3dc8a5706a217048a58469229a2644c219cef3602062cb4398cd14a641dcc7f59edad965944c6399ed065a295c1a885c112a6296c46f8a112bf61ee4ac08469308673bca799aa72d0d67b6c3f9960aca35b2c52d9b0f14a16f361a49bccb18f631c52b96cb14b6767cb2891a914b6237cec199ed2efa5d5cd0d82010f72655cc2d9d6914aa1674cba80ad05b669ccb0a9a4eaca35b2cc63965114b6283446f898730fe4d0c52a997526b5594652b98c73b3e5b2c52d8a0d11be261cc3f9d83229a593c52a9ab734365944837859d015a658c43c832f2f01631e52896cb361e296ab65d6cb32c2296cc5e98c72d964d6cca4996114b2296c52b9899205e294ab65d8c73292296452d8a572d962754c249c5b0e966d8cc5e8a5ab6c773ac18c889d36c6534c8d29b8914aa264cb5092150b3602b416d8f8732ba65b493d9a1b31225c8c8b295df2eba1834c859902b093631cb6589d53292296452d8a57309229542cd80ad05b662f418c933f24f642fc44e94db1322264cd0d9891360223d48b297232bce667c30699032bbe3e1cc85533f94ae296c52c9949318e5b2cc2498bd233a39bc52a80ad05b665742cd8d0913aa3a9c6d28de11d062fcca0f9963267e0cbc1958a5318f66de4bf6931f0e6e70f4b1a96a5113a54bc6c894071f8e62c44da88bd2b4e661490a91c53802295c52c831914b610bcd495c019c3e7004dd39bc3181253e2cb6d96d2b1664947ce95df1e823ce49bc590b94a62304c85972eb0933424b65994914b6612452d96cb31796126c248a532b3242fc44e999f13264594d0d5599ad96296cca487b92b3261245298737015a2754cb795990b362964ca480ad32c60cbc52d98c72d966124529873714ae0c644ea842f01d62274a9798b1136a22f490a9a92b2df42fc44e999f3a0e26444c9996f36fe459486089c7360254bcbc2904f2a3e25ac3f687f326da4b2ad49c83d3386667c499980b3525612652c94b114ad4cfe52b851b05b602b42cd8a5932c60cbc19590bf113a6b7ca6d8991132665bc9d7933f360261241d2992532d6577c7a0949cab33296452b94b11cde5b2cacc8a592d96294c39b8a5713aa0e7c44e9b89136a4854dff55999bc22fcca0f9b792b32631ce1e95151f8e569c8e28da514b6294c6c8998518f646747538e8314ae387cd379daf37863024bc99d4f281d5b2eca48a592d966d849e556cb94b6295cb6596d314aa02b416d995d0b362274b0a8f8b14ae740cb544f8ba52a41b27c3ca5502b63e1c7c5935cad9729542cd81f334e54f2e52b8a5932924f2cb6558d38ec27432b65c4690a120c64b6992952d961614c698f712d0e053411c823504560874d089d0301ce62d4a6282af0b6255aa9e5ca5732922964b6993cb14aa7114b7b8a52b49f22744ea99632a5e0cbc45e9adf2eb65cb498b53cbb88a4f2a959cf331e5e056495953cb94ae652452c8a5b0f724f2c529818b0a225b4c4c3889d349e3f24d8090750e9a5f8c5299295057251fae22d02f14b5631e52d98c7388a62f4cb05c45b88a295c52c98c732966524cba8a5514b642fc44e996f3a3652c45295d1b9326536c52b8a59113a275418c87b908ae0cb4ccf873721824594e839b7f0c62547c4e3994f3a36648c2ce9581298e28149009785384e50cae22ca5b317a631e52b8a592da66524c639c45318e65848178a5ab88b294cd1195633889631e52d8a59329265d452a87b914ae0d24ca598c73292296452d997514aa1ee49e58a0f08ae0cb444e8987349e40bce549bdf325a6c0452998050e9a5f8cccc58c78632142444e98c708d2295c284831914b6767c1a48457107a667ce34899113264304d808631329e6704c9c9a21099a0df488c8125268171a6ccf8737113a27542348a570a120c6452d997514aa1ee42958457065a45448c39c6922ca6f7c4e089c731ea5e14a808a0532c6480405195aab18f294cd119d37318e26444c989ad36026d4ce6f9a412fc6450ccd892e32bbe41c4051956eb6a711a428483192da6115c1969a233a6e737c8a19b532ed2649ccad91db01461624ac09962b18f11a42848319318e5ed47ce94b523b5631e28483193a6e0d242958457065a6014c6391192511652e52d994b20d262f4cb05069b2962964ca48a5b20d2296c52c994932ea2954ca58a57085e0d1cdf69ac4a0d365d452a9bed0cf2115c1968a5734de275483497c3113a62f485f9ac514a66d7cc4694db15b64854c02949f24265c92d62ca570c1e275444e90bf36be3f3c860921513460c64529997326f1652eca48a5b3296) (ReplayFast.packedGroup 6 0x632c91d966f236a639488e895314a6615cc4589c5311d688ed118a532e267414cb05a23938a1cdc94355ffbb0e5b2c52d88d92bfe2942e56ca5b14221ee4e56563194b6761cb6588d9229a58c47f39382ac6358c44ea9a2314a61cdcec396cb301e29549f082db01d6296c46c914d3776295c919939336be296cb659d8711b24534d1196312466603c52a93e108d2767c8b95b5fa5926e24daf90c1242a41d4e2998432ace7044eb4517394ae14241a885c113aa294c39b80eb142223644a99639270645ccb9d9cef20f6602cb4384111f01767eecf8a56a727685c442954ca7c3761cb659a232c62294c52d88d9229a29448d793e1246641bc4429a16ac63761cb658a5b11b2284431e963127261f0ca8f9344a7275b2cec3980f344629549c98a532ca20b6c22a80eb14ae0d1c52b8a5b2d962364b1c8737301e29548a68a11333e6adcec090c10a5614242348201207a47c4c76970f37796ade46c92c913224e0ab28dd872d96296c46c914d235e439ab18d6cb3b0e688c529939301d6296cc078a5514ae1154b18965111b24534d5b8fe727056ade39b8a57063210bc1a3950b2591594652d88d9229a46bc8735393bb0e5b2c52d88d9229a29448d790e6b447761cb658a5b11b24534d11899127056296c529392b5bb0d4cd6e5175a2ea4d12d11da2301d65944ec396cb301e295452d88d9229a284452b934b356e0804e8b9233332a2754bcd968520f62214e70841b2a5e66f48bc5a23bb0e5b2c52d88d9229a29448d790e6aa3f1f0ca8f890d338d5946ec396cb301e2954b288a573446708c83b9586b847761cb659c2314b623648a690c1246675329c1c95312ce22747c2db01129575364b39d4cb847761cb65980f14aa594416d80eb14b62364508934b207a0804cca9c2314b62364d5b914d21cd708ec768a5514ae688c1a3851b2c72104c2109c2332d64d5c0538f8522315946ec396cb14b623648a68a51235e439addddd872d96259c52d88d9229a6eeca389b013a3d6eee52d89872e29761eb658a5b3b0e7132bc6d9b52f19579e4c98991235e60ccaa6d1af2a9958c623483470b821424b18819f2bcd761e52b9d873776294ca588a58b777275439b9bbb08d22274dc45bbbb776761cb28938314b646a4b65899313221cdc4ea8a5714b20c6421788eb113a667cd8090c131be6f84d2d9d07242a7074a588a58b83b670cc05d80b26ae7074da85a5b8e6e20f452b8319085e0d4428489a53342602cd2d9b51a1f66d429c1ca5b2d962964ec39bbb2ca246a49c19b02aa17264439b999f2182637ca8f90972a160df4cd09357242a741ab28ca5714b259444ea889d3b3e62c2e5ec94f2a79579e1a385c1334e067488e5bbbbb0e6eec52a512dbaa64df48395bbb93aa296c8d487b92d9628a452b8a59063210bc4759bbb113a5dd4a6394db132244b4af3999f14a672f483195b5330d418e52d87b91452296447594c720c6107cd6c5d8794b6761c4c3924514a6271439b9286a48b594492282db3b0e03ac8a3874f3a09491652a96cb3b0e594452d8a2911d649143e687cb0402261c9649a6131c9761eb288a573b3e2962b28ca5714b210bcb289d8732c25b2c52d89872bb62954920902f32c1490652992413b224d6c1a39b0b28f22274838925b242a66eab28d65114aa296c52896cb235e296452b9ac314b2295ca3c9d60b5876b0c4ea860f085e296ce508987141e655c3e09187068e4b2452988eb2c9e43cc48a9853360a6b9ad61dac314a6295c28d8a590632670cc55858532e16b0e4ea9383113a62c2cabc9d514b672844c387c1246668b4d0b891532ad461e4ea8a5b394227143e09233230d5946aed96cb94b65b2cb2898313586294c52d98c7235259448c59c5b14a2114c52b88353b621efc3a596cb236629542cd80ad39d66cec92a952f30526bb4c179c672d4249f441688552032435c0f99a6502a269cceb482312d196fbe16d90d337dd462e52d96cb2ca260c48c59ac314b6294c4ea98c723521cdcb65863d22a2295416d80ad32ba03ac2298a5730866ea40f998f13ad208bc1139747335e5a2ce6b96690b6616e479e8f3f356a5624a6786cb0d9e577cbe7525594aa02b42cd8453311a239c472925514aa0b6c056859b24da6a8c9f08fcf21425fda8a8ca5b2ca25b2cd618a53318e46a48a8899313221ee4e278a5b11be5b2ae27da6d0f721cdc5088953113a713ce839b0136fe544c7fd8763100a435a8c5ca5b2d966c3c5285ac394b6631c8d49ac338b62944b65814f2316295452b851b05b6237cc149a4924d96b0ec63918b14b646a4d6196cb14b66c3c528518bb18e296c8d49b61231563f61969a2331f9462e8c58a5b326a03ac22998c72352295c28d98432d96284431e94b10572053cebe96c3319a6924c1c90e320ee5e747bf906d27d247dc4a984212c024e32871ca5b2d96631c8d48a11326a462c52b94b1319a60e43dc9345029e146cd24899129b6438c15c89d5218243cc3069d0d14ae146c93191a9142218f44a9963932e6412c9089a8526d160e652d88df2d956336c6696caa317296cb2896cb318e46a48a899350f72295c50894b111be4d148c58a5b2ca25b2cc6391a922a2264c4c880eb0f720b84c1c518ba31663facf6c79d3a19462e41e873712a6741c3b4918ab1ff264c39b89d5218248cc30698d336bd))))) (q (q (q (ReplayFast.packedGroup 6 0x658431e96cb03fe41848f085bf0b7a254c44e96fb13aa1cdcc189d0736fe75b447197f5398e25aca0f977926fa2124a9e98f320ca4e32a0fcddf365634245f9941f2df65ca4e1e94072d9616f48308d91287629642df8953113a46046049cff14ae11ac39b9d07242a68c49fb92e91f8e5a9c8e296b903fe60c4eb698a330b2238cd0d83bd07764c7c6478df51d4e387c2b99c5f32c239bcb39971f287a510ce6898212a923ddcd989793382e661416d958b18f63694029996aadf72964b659b2b0b7e254c44e9181355a5ae42c885b50b5a16f4e7f8a5708d615cce2f996120c2478417092052df6237cbea90ff2fbe155c3dc9cc7343662c4bc8954b20e2435c025815127fe424ab7dd86305c25b2c2b9846b32c207fc52b91d13ada039c028819511c6424c8a29a1b046a5bec9ffd3ff364573feb658a5920c273fc8179aa4b9ff22744e285bf0b7a6ab4e7f90af11ba2624bc297bd116226eae7fc89d355a73fc2fc889d355a27144da928739fe262c34190f1116e67fad95db2b23c241843429822b65741843a091e114b25b2cd95889d36c21a14d129961213a628c0ff9aad11ba46fc7e29917116e537a8dfc5bd237d6caeb6581ff0b7e11acd95506194b25b2c529906132c2616cb5b9aff317a294cc7296cb03fe164452b83b50b7e691c804912526b61214c7e58e5ad9622744a981ff14a66bfccb09aad31ca295cb65889d14a60ae40ff9aff0b227524a6b8f6102fe483407380e12fda5c8cc51949320f6553c19596d133ea4862c72d35b3a0a43ccc7288dd2f7a22d4bfa5219a1e6741ab5bd06132c25b2cb5b85bd3b195adeb65889d0d0a628c0ff96b720c265842c88a5323c229648139219224a46fc2429aad35a6626ab5bd06132c2478452c88df0f927014b5b8a5920c270145299219b2c25b2c52b9a47113a4d6c90c847d3799616e52c96cb30b616fcd0c585ba0c2658452991e114b25b2cc2d964d14b1616ec2d81ff2e6275248bf88d5224a4d6c0c281892f3a448c0549c79124248a2830d6cb14a6478452c9061362e5b2c8308a590b7e6862d8bdb6135fe16fc44e9aad362e6b6c52c8a1d11ba502ad8bca5914ae5b2c4a98a53057207fc31e8591362e11ac2b9814f0a3651a418a9b232d8657e48e89d6d030a687c47195cf09624e54d0d90dca0c35b2c2c88a5323c229648308a590c7a294c8f096cb267a51c450e97752c9a2962bbad85b03fe45fcbba9101338e44940c281892f3a248448589d5302e448ce3c9af8a67b294cb658a57362e51a4afc9aa4a0c307fc15c906136c26bfcc3781850312448cc5e9027267a524c11e974ea0c35b2c0ff859114ae6c5c2359aa5275a58e2c4dd89b24315cc615c985b32c2237ce268a0d2e624184a9a874f3a09444e41a96a1222540fe52c8737333e4b24848906f207e5e0ad6dc9d521e66b6a8f0d6cb14b229548f09da304165434cd785bd0b7e60c44a982db015a6574eb48593113a54dc4719bc0aa6f16fc52a80ad04160b6c86c97f534366164bad9537243e448c0298f3f26b6089c8a259afa3c22954ed182db015a6574b65820b0b2675a452c889d335e295cb6588df14aa164c10598eb12a602b416d889d361e6bccc6a8a5330625d5cbc2902f30b25d6c89059afa24a66bc11382253986600c92c91ab21a6448ad79c20b35e6637486c51e1ad9629648f085bf3431478652a91e114b22954ed196cb041651e4d7e996105b6616c155985734be462484a96770b26465c52c8a553b465b2c105947935fa65848178a52a32f254c46a91970b12600a8f0dc4d23c151e652c96cb2d7251e2c2dc0eb30b62274aac547994aa45b4ed18a552d96082c16d9c4d01d60aac1139d68b5fb6bf4a3c524d907a254c9265479913a6374aac56b98b7e6862ed1ca552d962964ed197990b7e7014de05da394aa5b2c0fc89d50e96768cb658a55076a5ae2ed1dc05113a5e6489d913d37115b2e52d96cb3b4623acbdf5da394b65b2ced1996128f2624c52c88d9302258c4a3e87cf0fa2283452c8913121e2464afb92572e55624e52d9da332c251e452c96cb2c6223644c3947d0f9e1f44c498a5b2d9651e452c88d93b466584a3e8a0d2c6260b452a89870fa21f3c3a598cb2591624e52989c5312551e6b1894790e96768ce829960a8f351e4ed1935b2a3e6ea452d96312a3e51e4e728a50a9bf66d4a6f5479aa3e51e2c49d233312551e652a947914ad547eed199612c625b2c52d88eb3849768eb188a5b2d96768c52c88d9229a460cc1496a12a3d6e5e48389091179547e52c8a110c7a23644a999c72a3e241cdcb5da3ad9658c4cc49da314a652c452b5da3ad96296ced1963114b61efca8788550d0a4944b65908514aa1d2ce2d98892c62296c3df950f10aa1a1492896cb11d61d2c9a58a05113a259c8e09cbd1295674ece98a5ab113296c475889d12ce62244a590c1129e255cdf092cd13aa227452b842f06324f4ccd09a5b06f2542a966db7f259a45d2842ca5b106a444c34096a12109567e3dc88072b3d718e288847f38c5493652c863d2192493489a59a7ad0e669ab18d6cb14b67134b1895ff26b6761c52d99612d962364c36898728e22954ec88a53138a4e0ceb98a56a7074a1c39e9382abff761c52d963132c22834b6588d930da261c52a95ff01d6688c16d845501d6581452b83470b82) (ReplayFast.packedGroup 6 0x4a8cd1a90432d2e632452880d1057e296c52a82db228a1d3ce8252a3a546294cc6496cd2d2d59660689658a547295c28d803f057e4a8c52d904314aa165452c9697319222744b696cd3a0a42743a7874d0e8e583499490912f7a12642498489065e6b32951ca5b20865a5cc648a5125465b3452952a394aa0b6c06882bf228a1d3ce824f7daed63df49515697ad2e686452c569794b6410c52a820b14b21654b4b867912a6296c44e896d34a66584bda997eacb30b6cb2c5d97913a70b2b4bca5b208629541058a5931923424d868a5118120344b4b82db113a2754ecb94a3057e45143a78f7d031226c4dc49aad26bd765e15d98c9361a295c52d90433b2e275444e8da51a12323c6049641289e5a0c7e39b092d4a29542ca820b14a269cc05682db2d2e03446fa8e6f1bbe2964b2a91450b6a16b43a78f7d13626e24d56935f1e7e63bc8ea9d791d064dfc08e811b23ba41ac8e254a399be2954d3d94a2a6bf18f44a98a5b14aa165452880ad04160b6c9af80d1224664dcb7c858934365c8c46e86830d4a6c04822902b2255765e52a859504162944d3980ad05b65a5c06884573b2e473cd52912f08f63df47bc8fbb24126c8ad52ca5114aa165410590d32246765a8e2ce1f2872728c8e256c383fe5b0a821d04314a6295c28d99f314b66a9456296c3ad8647428e2d1c52a926462861d0c330bd4dae08d936ab0bf387cc2f9baf28865124d4791052fb2520ccdb982139465522821d04331921cdc44e9aa536fe5fd2825d44f1812254c8c057f594b62b14d8689d5113a2964bfd87373ada5ed44a9863d2fea480450b938d20964194494912cad731bd49d05043b1926c3439b889d13aa410cb5c82db01a26c34c64873713aa227452c8a5b14ae02b4e929b892d9a741c4d8921535566e54bfa9a1b2eb65d64b84504394a2215cc8f9adf3a4225b43079b932f567374b06904331616aae4ea991f35566b7c8219ba2ba4b68fcb5cca5914b66a94b5c9b0d31926a94b66919d1b4a342464787373a4a402c7ab8fc71b226614e8392151cde296c562889d13aa11ac97c8cdd2846430cad38e831bbe296452b8e1f1bea75b4ed497b535ae499cdd7944328926a3c88297d9290666dcc109549366236ecb39937d206e22acbfa5267b1a21cdc933921b34b25732bb6cdf51bbe387ce5195a3238a50acc8cd443323174964ea9d24a85737d46ef8a592a9250acbb69a90a6d700ec1c5936aa49b296446a924ca61b44c49864fd9869e3f62ecbca5101a2765c5284f779bbe3ddcad18ddf14b25524a159da524357616d9a9d84a2cb25b48b2989d2d5a3fdaa16d687054d4ea6528896d2751684652982bf34225afcdae5b9390ae5732d40dc7b14a17496e92944ea34721248d151d39bea474cd405a7ba89e323c5298c7b263e6cd4d3d5c2d81a26164e168a50b6436c84dc9942cb7475834dd15c99a77e2524e4c927b2de561be15c818b30dd4ba6b4391d6b67b3694d9e92e8aa37254c46f90d8a063377c8188dfd2a355906b20900abb0b7614a519aa134f95326c3194c8aa37377ca8d50d385b6434a974cda525d23644ad15919a8926084cdb9a8f29065f648825239a472296aa09c4790776504aa1fd43f323248daba0d9b72e825062a8dd51b1fe2500a818cda520615066a0c94832291546e6ef8a592fb6546ca01cda528055b2eb65944114aa45b488896fb14a245b4b658a5908fa510452a820b3ab616f489d88e3224e254c33c9a54a24f5b2ca208a5522da11f410591273ab72964b7d9b0f14a1722e8489b48a2db5b2c8b683a3288229540fc9c8b2df62944ead96cb35a216fcbe1516dadf62944d6896cb0b7e19e452c895333f965f6429997d29956b46d68944122da2952d68d6cb28822954b7d8a513ab65f0cae49b0f14b15f0e33c97c2a0fb41f4cc75d5bbab65b2c2df96cb28822954ead81f90b266b44ead96fb14a25b2ca208a552b926c3c52c551da1ea214ca8e5d5bb89a5bec5289a35235a2962985cd9126155106b6594413ac6756c7eb94a73899756eb658fd7294e5bec52886792f875f0c4f890bea94f5b2ca5385bd08fa756ca2054a79fae5becaed94a729b642faa53d6cb2df61644a208a571fae529caed85bf0756595c5299add216151067eb8a592df66c3c5284fd79fae6a92dc2dd8537093f5eb658fd7074675b40ff96ca9faf5b2c2df96fb14a219e452c895333f93f661dd93da9fbb3f747ec8fd6b5833cac0c29ac0ac83513cd849640a9073a7ca415a8f9d4e6a3aa0ccea7283148de91b9440a38b4714a205b81b70250f2974d237287950fe91b943eb53f6a7c974530ba61637aa900c8b924016006c008a5ab19f213cc675555aaaa2942a53cf25294d6b76d6e8a56b58f081cd6353d792ea4f5abfdc9c72ff55096a128a56ba7b3f1ce9e95a6b2c316fc84e56fbad965beccb081ff1e756586cb091cb2d9616f42ab854d2df6295c2df9c4d217e26444c989f106326c0486c92dd396e472cb6585bd0b7e713452b96fb317a52c2e5bca53047272dacb0d96123965b2c2de9c213179472eb6581ff2df611ac8e55c218b7a16fce1097bf39f67412b7dd6fb20c273fccb0883d14b218f4b65857308d66cac0ff91e114ae1644c899aa5227e44a49d68953113a5d5c3dc959f2c720eec1de904b2f466344c18953302a242d2b7dca5939fe)) (q (ReplayFast.packedGroup 6 0x46b406f8a59216629444ea98a7321274529f1d3e3298e6c345298737235a037c52b90872866296c52c88df2ff61ee45089867229a69b44c89b8f1382268490089531f096e3e52b8a53298e46b406f8437068e6e3c1db83b3334e1cdce8353e3a98e46b406f8a57086e421c1a39433371e29641dc914d27c65c54df7dbef14ae421c52d889d217e25b44c8960d12a6252adf7ca55065a6fbc5285715a35a037ca638a57068e10dcdc783b70766669a9f1d1ad01be531c52b943314b2421c52a859b27c65c5452994c714aa166c8d68a57210e296caf393e2ae2b5c54e8f53e3a35a037c1a38437371e0f948438a5b076e0ecc1dc943314b2295452893e321a60b6cc1790cb2ace3df2e8fc9690cf2747aa63d4c7322646b2a63d4c7361a27546478a5318f64424e9f900b0e6e296cb2d92f93aa6406c52b8d912cf6720452d8a532036295c8d6873713aa531c44e9281136a4854c219771346a46b44ea8737113a26d490a977114a263ece605c8194b2377cc07921b1bea72045288c092afe74ecdc59435375e296c52c980f235a6c3452b873713aa62f47378df53aa6486c6ef8d910f724be46d288df113a26c48a69b891322532c68497012b463ddca22910d368a37f47e5967338be087cc425c81b61a2754c8f885738c9406e8d6901b06a2295a80dd01b14a2531c52d91ad01be114ce408a5911be11a452b850909fe58e4d2b501b94b6596c3dc8a53361a215c80d8a591422760c46f934534da289c52c87370c1e5394cfc89d52de27484c9f97fb227218ec98a501bb61a1cdc307885729ca296c4ea91ad08660e7c4b6889d2912538480b901b126a20fc50589c72119596ea638a532cb62954b0c932d14a15866d868a5b14aa5864e64565ba35a2954ce194c714aa4cb452994c714aa596c5288a59361e296ab2dc59b361a275439b91ad01be10cc1cf90b32cb65874528845135be67ec19791d708d2724c15b9cd52b1a54e453290a33a1e3f74125971cb0af615c41982a8a21b3a0c737919d2219531ea6399132359431e8d68a57086e26c4ce190c7132653eca6754c7b61a323c5298c7b221274fc805931f298e3024d9a9a9f14a21cdc4ea971b14b6295cd9d9835317a39bc6fa87b93aa64be4b3d8d911b4a227485f89b52d3626444c989c72ff23374d3d94353716532c68497012b4668b452c8ddf1eee237c90d99d5375e5114d368a272e826d146fe8fcb338a4aa4e04950934b2467cb5c5a2da35a295cc2197713469532e427973529955fe652d91ad08a61ee4d8689d501be42cc0568a592a5e5fe4cea54c7b61a294c4ea971b14b66cecc1a991f10ae719639b99f90c1e275444e90bf327e26d44c89c64b06b296c3dc9b0d0e6e2754ea991ad14ae10dcc1a980f1452296418c889d12ce26d4b4d89c1138e531c8d6980f14b2227452d8a290f726c344ea991f10ae183c9eb9a2d29c2674c90195d5216672e2a63ca512166480c47590733712531ca9f9d67297d6cee52d8a53361a5c6c8d69b3b3992294cb8d961914a94436cdb910cb993275439b889d217e7484d6f97ad136a26444c990e123de7324e32c75f38c96cee52a8a51367602b422982db3962657479f90db233270c2b0cdb0d13aa1cdc30796f114b64f5c4b9859b235a295c21b99c3113a23acd6f97ad39a626c44da9b89065e264c4e39d5f2c1a4a444a594cf20aa4c44ce987c32c3160d6c1a8a5aad9f5b3c52d5d6794ae00eceb39374b1f763eca695c65b8ca5862b8dd1ad033e067427c84fd09ea5c6c89b94650b224eacd26832b373d5196d8689d514a61cdca328a553aa61ee4a928a56ae376c344ea8a530e6e296ca328a553aa61ee452b952594aa13d427c91ad361a40545289d2135be215c839832f39ee5494850971aa8cb295c9edc59b235a53cc27a84fd09f2067cd8689d50e6e037c21b90152c3a10a452899fb08a26b7c19793db39aa519425c95672aae428415590f539ed5b3e3df96cf30ca60a2aa9ca510c1e4ea449a9552ba7774ecd3d5015886e0d44a15501b94a2183c42b8a5b0f7220249d486472036405449e9331272e4ed437892cab3f71ccc52899450d22227c44c99fa9f4b0d7c7d2542b8b8253cca445acd862a0c94d6651ada35a50ac52b9c05331950ae8d6942b3062663452b542ba856295cc1e8fd9327960f652891ad307a237c44e9b48b07b2964eb1942ba35a295ca15983d235a50b4bbe91ad11be2844528986738f62952a15d83133193fb67bb8fed285560f6cc68a56ae833a0c8ce9740a85b46b44b6942d11be60f2a16d98d14ad47cebea895323e570a6e14942cb46b4a547b8596786ae10fceca9131011a03f408d8f9d32cd647642b87f522f94afe05592bea62b4c549c6593d8b7a64f4c8e9686a35b46b4d1a546394a631eca315a35b46a73f4c198fe10d223fa4cbe8a5714a641e428d96c2b067295cc198a5333e6146cb61583394b273f4d1a86912d9e1ef4c199752b46b295c52d9a3514a22274e7e913d234a48543a59d0508d602b416d80d114b25d6c3429cfcaeb7427493d975b2de65c2289eca51346a296c10585bd227a44941de9bc8b46b2954db09cfca627111428b85ad26255b0eb618a5ab9fb73f4d1a59fd8cf2678c35899fcaef31cdcbbc82bb2a4d5d4e33c97532ea968d6d1a8a5325462964b4b8a1d0e6e27149265a3594b2) (q (ReplayFast.packedGroup 6 0x237c8a59ae52c1e536c91789d5098661ec8d1873714ae634444e9d0706f65aacdbf921526ae44e4a34831923bd4be68d693e30b7e6752df7d1ad395a7194aa693e30b7e296c2e088df229a6fbae32c89d14a65534e569c652eb2295497c8d09235a4f8c2df8a5b0f722754ad289911326532a97ccd911b4a55345299cad38ca5d6452a92f9361a302466e9a7b2e02568c6478c7b22124c7ce8e900b366a6a7cdc591ad27c616fc52d8a572cf650d43dc85c113aa677c7378df50e6e2844bfd88df113a6754d36914d36fe289c9739b3d3946294c39b91ad27c61704e8392150b7e296ce328a5113aa677cd165ca39bbe728caa494452e826d146fe8fcb2a12468c3f898b7207d5d668d68a5108a66c349f185bf14b6275406f97590f72698ccea5759a35a037c528845305b65d6405699330b36295c21b9aa332ba4bc489783532ce20c94d1e5c65b61a4f8c8d685c10b7e296c52989d5395a7194529954d323a6b7ae32ca5510ae647ce3250818f821f0c86092c8b54702b416d859b02b66a8ac8edb0d0c1e4f8c8d685c10b7e296c4ea873714221ee442b991f323a45f43c593450fba239c91989b50eb61d5c3e9863b12da5382d6fca53395a5534e64c59b361a4f8c8d685c10b7e296c4ea873714ae7324210841b35be42fc44e9081065e2644ea3992f32ca49cc84b90c6b95b55348d68a57086e4f8c2df80df395a2954b0483470b36610c8d78a513266639c86982db015a559ccae9a7320da4464c2280f5299d46be8d693e32a9a16fc52d88d9229a46bab04ca532a9a4f8c8d685bf395a295439b85c101be5824aa69b0d14a64f8c8d685bf395a296c4ea87370c1e5bc49eb85c114aa586481a90372ff66b7c44e9cd3122a242c48b908aac132944c998453015a54bc05684530b362754210842512ce2274e839609371248541979d5f25be6fc2845dd4736fe422c46590c6aa9b663452b58a18e6e62843c55309a35a4f8c2df8a5b14ae0c6439b851b27be2274984899113265532b0cd1ad27c617042df9618a7c746b49f19553210e295a9f1ca5b2aa64f8c8d68a5728660d1c52c88df0a3658e49ef5433a35a037caa9943314ad554e8d699132aa5522621b83512911554eaa99b6138b54b9e9738b1325ce4d1c38b878b0c0e486aaa9d3e3235a295caa994250a365b9c39b874f34215b9e52b93e30a365b9c52c8a5b235a237cc0783532c724f7ac07dc5b235a295c9f1980f2dce2964aa9942514b66c344ea92eb3b024f8c15f91ad01be633ce5781892ac5760644e9b890a3618f43dc9b5d14b2296ccea859d11be114c50889d5030a5e748659077015276041f6905b0c1a640ca7b8933209a49d44969276a5d7295c9f191ad14b2296c97588df2c71554e9f182bf14ae5b9caa987370e9e67a2aa9ca5b38b66c345288857235a29645088a5114b2237c4b69552adcf603c52d8a5727c65b9c85f98bd29b67142b73d3e314ae00fc8d6843706a25b9ac07ca5b14ae4f8c01f91ad086e716c3dc89d5057e037cc078a2914b2509428d94d535ba0c649ba90fb2bb6442ceca9203308e55f44ea998738b64f8c8d682bf01be72bcbce907722c155f6abe91bb0e6e1d3ca88907335c25b948418f59247955f6e2d8a5b14526c343dc9203301e29649f189d529aa43ecabe90b720e5716e52a81f314aa4f8c15f91ad01be716c9959995235a037cd86951114aa2754d4c90a125826654d8689d5235a037ca88889d32894cae528932b08a606140c490cb0b365be2960c2db258166568d680df113a6c34a888a5514b64f8c15f9d45332a0aac87a93cf361a46b406f93e314b62954a88999513aa716c44e9d45057e0aac52890f539ee183c816896d28b2578cbd59c89208e41ec87053cf94b228449e750e19362264c87053cf94b229444ea9b8912da4f3caa95c5ba35a037ca8893e314aa0afce2d8a512caa4cacd7591ad0316296cd8695c314aa0b6c4ea90772b8e296450888d90c7a5af48c19aef3762661c450860d223e3ea4dcb878720724e344ae9054b5d75094d755c5b94ae296ce2d91ad01be29549f19d45332a6c348d680df27c6296ca8889d50c1e547481693350a3600fc21b99f912e644cc4ea860f2a225474816897329aa3facc9f513394b2284446c863d268a44ccc5295f7114e51a4aaf9375252226d40a58f96a26744cc4869000aaa7183c4ea889d2aa664fa99ac9d50f821f0c99a923334d54f8e9f190b3361a294cd1c8737372646b406f959f14b629444ea8a572ef2084c10a966934cd567e9f190b314a6567c9f190b3361a294cc53873737264df44ea90370c2257343dc8717100e42048d680df274e4f8c8599b0d14a6629c39b9b9326fa275481b86112b9a29443dc91ad100e037c51493a508a66f6aacfd59f14b14e9e87a8a5108a6424c1cf9bdb02364e9c8aa58a7a166294c9f19b0d26fa1e5439b91ad13aa6e4cc5390370c225cca859d0b314aa4bb48d650b394aa42cc8d695c914b2237cce193e314a61cdc8d680df0416295c3ca89d5314e7544d2e93112192485421b963926f146be8d790e6a167294c41e90b314aa294ce6791ad113a1cdc4ea89b5242a295cce188df27c610dcd2e93112c724de2e67ca5721662954e6791ad01be294c9f187950e6e4f6c4ea98a730ae43244d29bab03e65daa859db0d14a629549f187950e6e) (ReplayFast.packedGroup 6 0x663452b580993aa6024cb39c9b332e41ece258a5911be6764cb48a5738c6647acecd8092d96659cccb9c4b14b2237c0a7850b08d228a4e4d99d9113a062c15d9299163e1674a4296cb029e0aecd04978b1f4e5e42a42dcaf290a2944195850b08d2062c08c80a3286e4c5c1f383e905a63e7c7d383ff080a4144e075485a90a0c3c52b5485a90a668cd2b80392b3a13cc7d081bb214207bc8665a578a1611a427f9c4b34ae2962e31c34f38c5665ec0496cb08d26764ccb9c9b1e6616749509205290e2944d9b82e1225e07f4e0652a1b0124a84c4b98092d96726cdae8a56a90f062c52b998d290e73a4de95b5d831666341ab9c0536b9625ec0499670a1611a4b6599d9113a665c799818b312e25b4e799c0b14b1625e528989703fa022ce01988d14ae29440a782bb007e67a4b2492c50e6e1e74bb1912f3a1a50dcdaa5897829e142c0c582bb20da625c019976303756026cec999739361674c0496cb029e062c15d836706ca13ccba790cb39826ac452888512f161d2c4ea850b2d96607ccfc90a12bae00e40f781bab0136024b3e578b8a1611a4b65978b240a6e62c04c18b2d960aec52b982533d159f6e4d850b08d2062c27f89d934126764ccb96cb05760a9c0fe8a57284a67a4b24906d0e6e1e74cde9d0cb2cf4a64cb396cb2cfa00fc52b567dad9628a40c59c9b33b259f42ce8b1f252a29444b68097057610ccc0486ef294219e4b6d5967b0fe2962b3ed6cb39366764ccb8f3303160aec94c987f14b2025c52b803f087e03f4b3e8a5914ae10fc01f9967391a44bab3eca51294267f2cecd9972d96037c0688a51113a61644b69d9712862964a3699d8b32f5b2c24081fb332e6b040a190a113aa59f401f8a56acfb062c15d850b2cfa06ec39b879d23de1e3c52880d11fd9726ee4d8a56aec741b4bb196070c22275439b99ecb563558cd585c9b89ee13ac0c596cb39362964e2896d31ea248b481794809ea35b2ce4d8a59087e167479984f109ee00fc7a8974d01220aececa80fd14a21bbc4b686790c1e5b8ae4dc59d25323ccc27884f70b825b2c7a8974d113a2c7cecb987f12a66ddc2e091ad05764efc4a4927b2de65df41458fb139353d462e0889d09ee13ac278818b2d960aec2ce8f512d9600fc27584fb0316025cb69843f1eaa5d2a7a8ca5936ee765ccf4814f2c925e2c7a88f4703de5dcc4a989d50e6e4efc4a4909324f643d4d92878f21424e2cab64f5585763d547a99751245a03f2ba6d071064a48bc2614f3383165b2c15d8f2f1e66142cba684f12bae295c01f9a0eae9b5d34b6b92b30e6e27542859d372d963ccc7979be30b0215ec2349bc714b2062c15d859d113a295ce16803f2c920c3ce579a0f0f3a078cae8938b3a1a67e4e9c84f30c22294408f9763089a6c92b6bdbc714b24a64c3f5bc79e663cbcde3902f2e9b5b2c15d818b2e9a295adc2c43f14ad748ee9196cab46b07eccf3504ba096513c49c9c0b1811586e28496d32c3668d2d9ad6cb14a217041a889d5086e440c15d80df395e2c7cd9a917d0c225dcc9829cc0b66b1fc4c5b574f86ce0d94ab194772196022cba75b0999926c24a23944f37fa323c5298c7b263e6cd4dc25295873e10cc04b85c101be0aec94a845329ce51dc1b38365090206740fd9cc12dae0ac48aa90f53a96543c529530ba616474a986c0d331f15b9652982c714ae00fc28894812dca4c349db5bc78b0a6f8ab15c787214258acde35299913a4a627f6d0f5109e59ba94cd29908fa16f47f6859d03fe55da94cc9ef145242fabc8d4372f213fb67f6855714520ef42ad83bb2d9627bcbcc82bb054e5a1c85f4fed87462964e1696cab78f230cde38786a81b15cca065c2d81be70b2a31cc8f28c56a76d4e8fecb20f294406999069fdb568c6fa8fecb57f2944b7980a305a66afad63c453358e4a62df7d60d2aa946b68d69bef14ae5d641a393e30b7e296caa688df0a3658e49ef5759b7de46b4aa693e30b7e296cbac914d235a4f8c2df8a5b361a275415f8a57007e170442b860f323e6edca4788e711ca48cc87998a1371267e4cf99386a91f295cd8693e3235a16fc2e089d5323e6edc52d87b90c7a2844c33934529b6523c307885713aa1cdc8be99f90fb61d743ac87d2a91f523c3a69ae2a29b237c8d693e30b7e296c3dc8a571422619c8a69345284a48e48d693e30b7e296c4c894db361a275406f85c10e6e763c83b979d2c921e748899d0d337a41b4e42938b21ea6782ec7c73713aa763c919860d31a626d291cd23920ee295ccf98a5101be430483a906d219602a481d523994ae46b4a1282bf2f3a67a2bd0c9b531421d84589878ca91f67cc42b803f057e67e49c3c51b029e4e1c962948f2f416ede52d87b930da261cddb88e721e648e2bacd75914aa295cdf791ad284a0afc8a999e8a47348e4964575994aa275452b9bef007e55348d6843701be5d64aa69bef14aa4c24e64575994a25d64c998453354602b4a97912f062a675c44e9ce72abd4c26d86860f27c6295c8d685bf14b6146c15f80df007e18f450885c111b24c248a696cf21024d1448a890f342e229cc52508193aa1cdc52a82010f8642049199075136a6284ac3876121ea4afc7d482aeb7df46b49f185bf14b6295cd868a5337de5534e569c650f724be42ce8a23144e4a1419683470e6e284421b85c10842)))) (q (q (ReplayFast.packedGroup 6 0x5eb445e904739b96e0ee3a85c108a66e0c99796cb01a610a421b8a56a65f644c99790110f7e6754c1198cb14a94046b659011265e644cc65814f0a1629543e4982337aa4d14a6d858934563e7c7b189ad14aa608c3e4884f29d667c44c89735105a6abcd654f639ec66f92997ca59073e5b2c52c843337061704a735011a0225b2c99797b53706237c52c84330b82539a808d91314b54cbe9979011127624f449b9c952d9629444299c7511be23cc52c94ed2dde2754d00532fa65e738ae88d0f510a64ebacedc95324494cbec65991314aa296cb65982503160afccf48a569fff214c4ea874b1ffd6e0e1a88a56b92b7254e3a54a994a210cca549b83265d7256b659c9533b629549ee9d10b3b75b2cced9c953a8a766acedc8df3226676c2e095c52d117256c8996cb392a0d9caf98a510d2252a4b09861120ea608c3e488512dc65ea432694a121824982a50d4a114b157cec278a54a94310ccdc1c0dd00660b1c04b9b82ba8b5b2cbda841f08420ed4b4499db309e29527a9ca5b130e676a7a7cf4f1ea603f2ba3c08b2e8d4fc6528860f0576062c9f89d452942080452a95f330464082ec2ca53029e0ae452b9a753b0a5094ab1540da81a294ceb59c02b5ff296c0ff986323a13ece52b843720da59a401a8fb2a363296c10081f324c2608c52a548185762964a409d42b3234854a5b8a56a78723ac52d5131b04644c2ebbc2bb3aed44c68c69344a903025cd1a576b94b6608cde8d34933b66f4284ad0950e660a9aeb1d8590d220a9adbed6cb36fa63248179b7d3ac66df4bb58a5714a6062ca4091310a2200fc52c85bd03fe03449e182e5332229548d89aff0576644c23e84ff39d2148cc8a957334a2237cc6d5915b22a5d0cc7c96e4aed75dac528997703fe3f84dbe9c2b0b7a405c87a8853257640bc5295017913e3f8c7ef8a510c1e25b480b95f2aed75b2cdbe8a5138565dac8b2902f14a545960ff85bd3226062c44e9164aed72944cbb860f36fa5b2c15d81ff0b7a3f947f4976b205e70aabb5ca5303162274bb59ccb2c5d3f86b658a5136fa07fce1585bd30b21a449f8902f14a565dee15991314a26df4cbb8fe11fc6758c52c88df32d165dedbe85bd322629444b696cb03fe65dc52a9c2b26321f343e487cb336a6274b3053198b7a07fccbb8a552632758c52c88df141a582ae65ca5112da732c80b9859054d5dae87a88532ed565de15d99772a8570aec649b7cb28329444b6889d14a25834ca05b7db6fa70acc89889d3a0e496c3a69aad249d70aeb659215138a70acb13874f3a096df6ec696cb235a2964dbe9215138a70ac52b8a53087e5c34c9d80db245a446ce76593b94b2294cc9d843f235a0aecb70809703fe6cb42bb80fd1eda3e6c1d199472e7a5abce44979d1fa23f0c7da85b5276e29940f69070b6fb29640ff889d36fa496aa64d1ad37ca5e72ca0c9d53401761652b91ad0576294ccf999e937ca0624a12906cb3b7296cc119bd4ba7b6ff4e9e5befb7de2942a40ca530a2252027c4cf8933b55c5eab1971720d970a60689c28a63f43f4647931f3b0975f65299d7d37ca700e15d8a532f3a67a2e2ac0d131f16b36a6d96cb130e132ccc694b713aa6b3490a9c54b047608c98c96cb3062663452b582394ae608ccc696cab047608cb658a57361e2944e0199412991608e98c8a2930464e1c85f5c0381be07f404583b738054e1e9c389ed29b6295cad998432d96037c4ea9319163e1cdcb5097a120ee3f7cbce96490f3a7434cde970b390a6b0487a95caaf431cdc4c989d524664304bd08ffd2ec14e1e4c389ed29b65b2c0a78a570a3600fcad9984301be275415d8b1f33d275f4cf996bf0e9e5e74b8590cb01161834e019d0d14a2215c9c35823ad96295ccc68a53304627b44c98991333e430439b89d52632288c58f889d12a643fcd8098b736fe3fec3f891a2b0474c6451490bead435a84c1155b394ae4c64b65983133195c2e8d695632e15766e8d68a593b3656cc1889562a63355cc44e96cb14ae5e9ccc6557394a255cc23493192d96621cab95319a632167451496cb14a255cc06885c1113a602452982bb256649fcc6889d50e6e3d34295852309ce13cc27a9caf2b9a53cc528845301a241fc05196f3369a6afc83982d30c220cbc25b966b11864e2c9e48a571192432c21b9670a9e753cc8fa8a570b825b2cc219825398153cec048a53205e41c491794b714ad3d36c048a530b3a28a4ab992b324fe1cdc4ea98d12d962944068889d08a63d34b6595730b822944a79948914ad3d367a6907f2de66d3487a82d30c225734e86917d2c5641cc3ce90a1119245a48cd9b65270255aa7a6c59d20e20c9426584c2a6330b9498c54f394a25b2c08d980914a61674ab9873713aa114c2e080d129e60ecce5390cb3982558c7a69a2f3a5a18448f183e307b6130ca9c9b652172295a93fca5108a65b2c06882bb0a5a0b8493f9d23315e725c84981fb344e74aa959d2b33012294c8178a572d960534266859d163e28a45289573252a296446f980914a66c8c80a8fb113226cd4ccf90c0aae7167444e957332ce6ddce6396cb14a203441708953393155ceb658a510576659ce638197380a55cae63d9673012294c39b89d511be731c44e96cb144e288cbbe951b21fe1a8c352869f137a467cac99a590f1e1f6c9d05967ad96) (q (ReplayFast.packedGroup 6 0x689486896cb14ae6634c27889d01a6114c99696cb14ae6634c27982322c64d142c498253b094cb652a859b265a534cd409acd2f8e29540f993053a2275a2982d30514b54cb69968a56b44b5b2c52b998d309e2274d125227a44e4c2c81857c794a62954be396cb27ba294c0a796bf358d434686896cb14ae662c3a5931f1ea6458c52a9c7d14a6080490e92691ea6458cdd4998b1ea6458c52a96cb14ae4c7c90e9c7d14a6684c10093c3361e0b64dd98fcf14b2488407b9958b7536ea45285269a4d20aec42993012fba67e40488aa90f3a68ea868c89d21a25b2c52b902f0e964c7c7a9916314aa71f45299a1304023cd418a922f2cda7124cc8984b028e11bcb4f8161258a5a6c4ec9168b3234f74b655c4988da0c7ce24999113b226d2934cf5322c6295452882db1ea6458c52b931f040249a2c25ca571f6641b4c259075393971f67a996cb38fa593452c502f913a43448178a53370676327a9d3c31ea63ec484e91a514ad3d4e9e18f53384a1d048d69665113a5b2c15d89672786252cc609a0314ae4c7c96b96c9232252dc952946cb18346b4b6582bb14b2025c52b92d7318264427a9ca551ea6295cb269c40a8db09a411f52d7828e054496b9c250e82227486889672786252ca36964d14b27104b478319092e2714b34934ea5af709444e90d137064b5ca58964d14b15b26b649071243a4a9411f5c25ad964f0c529964d14b21614a589c253312630c52a54b1a962295ab32ca57029a599452a8267340a4d2c84e964d388168168d696cb0576162411f9a052cce295ab32d3c31ea6608cb3292bd38be295ab33c89d38be536c23494d2a34b5934e2054b7a45e41c4a5b99910a124692e20c89d21a25b2c15d89672786252ca368a5938820c6404b85852962108c20f966714a61d04a4080353b1259c407e9191377e5e5add9d6cb05762274dd99b0f21a2762c01a99e6bb176c3c52c8097113a259c9e1894b28da434407e842338814c7eb65931f3b16643444e89672786252c35899e2b21b2274c8690d11e623cbc79680d32c9a48f404b8a58bb175b2c4b3889d3b16433cbdb9c40bb175934ec5531f85765b2a7f1c8991fc63fa498f9c8b181167a6529818b33d1679ecc58a59012e295ccf39d42b8530aece145907b20e5b2a81dc0d71e5240ea8d8c1ff23613e668d68f98b3b7676c52c593db27a5b2acfed9fd14a16006c119800b3232714cc85717a35a5c5a910d82324414a6ec11929abb2710acec95c5585767152c0ad823302952068d69480bb2f037cecb4f6fa35a3dbad1ad1ad3469762eec596caad7f0aecb5f5577aaee6722dd9c741376607cc52a5447a35a3324a2390a73a82323a809cc7b263d5a1eb439d58a35b46b4b65598ba35a5b2ad24da4914b56b36d668a5ab5ff55dcd7f5131a262296ac0ad81514b5608ec118a5aad435a8452d50c3aaee430ac2fd57730bd5db6abb976caf1b5e3452d5931aaee64c28e8d57723a17136e268a5aaefb5df452d502fa05e296abd3d7a714b56096c128a5a9f9f3f3c52d5c7db8fa296a96bd2d714b5497692e8a5abadb55dceb65d35ba6a296ae80d5773a016326abb98c8b7676ecc52d5b0fb61e296ad02da0514b56436c868a5ab0e361c452d53b3aaee4eca8c6d18d14b56a064c88a5aa1a3434452d597b93ce296a80aca0314b55dae5048a5ab7a31f2c52d58598f9a296ad09c7d114b5613e46f8a5aa13b261c52d5d639326296aeb4ca55243a75a298ec5850632485c98e4f99a0ee19347cc9716bb27112420090b8ae8b5d14ec95577ad9655dccc68a56aaef55dcc899830b27b046408d9c18b80b5b2c15d8f3aa9a3534479dd6cb0e9e1cdccf4540da81a294aabbc1ff0b7a55dc79d8a58abb3295438b95d8b3c7294442999e29fb346b4b655577913a55da8beca510c1e215ceb8917d0e3266d2abbca572aee2944b658fd9380a64f2abbc1ff08fa16f42c8957712da644cb6582bb03fe16f41dd83bd2d0e758c84e5c05b2267012e3adc75309e2952e3adc753046644c0cb9a132f6a107c210842330b26f42d09c19734260d4452b5a138b82037ce3a8a573882142446f9a132ed5616652b8509342562a6c54820130b2295480a87c914b616eccbd5015a02a19e45285015b1520804eac901514ad6166c2c9a810d2262a410082bb2cde43d4cc59b8314a6170484a90130d1e4f74974907b20de40a4e7b5a8194a21a14e3d58a9b1526a0452a58a9b1521674c118a5b0b760ed42399026a5d3170415d92e8a65b170480a932cb5031a1433c9a80abdb69443428d08b4a3294c63d931f0cf23022c09d81314b562a6c898a5b127a4d244c9899136016e0eb659b833152062cc8980df0b82295452d9a51304657b449e934913262644d8055edb7065b2cc898a5b2bda5ed449b893b11be23cc47a818b3ab207ec0fe94770b82037c52c961108a210cca739b472dde025cc898a5b2ba643d4a458ad327e24e14b1e94a907f260ac9159a06abdb6e0cb65818b3ab207ec0fe94773226296cc548a553046170406f9a512ba643d415d95ed29c64d149a49c7f0b125a244c989912ae2142c0a798873796131c26484ff093a65047ea95652ad66d9422498bf1f3e730401991f538aa6f8adc1dbcb37062944429869113aa411cdc18a51392a214c34893a933c63fd47ff5047913a5eb6528860f12da) (ReplayFast.packedGroup 6 0x294c0a482bb14ae5094cf99a75007e146c836956326d2022c7c4586d8e6e67a47988a5530da295cccf9cf529b66a04898858938bd73d64ea8f3114aa608c9a4986739ea6f44c2c8589259211a4c8d59e9b3d24a6cec287371fd260c4ec2999f2d96295494d8f3130da295cc218fdf086e608c8c691312c6e604c2c494db20ee4c34e839215383200ec92e9b4d1e9210949a95d07bb0a67a439b9d069fd33fa47f39a8125914c36b6584370576024498680352e2d6d36b6580d108a66d3494d8a55304658dca6d9843327a706484991cd23c600ec147909725ca42849c59c389fbf3f7ccf49d8513aa2274c58999f39393f7eb6599e93b0a295c21b8a5525363cc4c3682bb304641dc7ef985922624d242c494db113a610c8d09215327a3dc4b65858929b6295cc9e9399308641dc94d80d10576295447c90712e8e5c5c0a3809136465a34ec996a12ad661427b8cf711e4600d48388fb31ff25d127b8d6cb14aa4a6c798986d304661649a494db14ae610c83b82bb2e8e5c5c7b88ff912a65c62838d6cb08a641dc52b843725360aec52a8f23006a3ecc986907124ba653cb755d85bb0a67a4c18929abb0b5b2c52a8f3114a6053c06882bb14ae5094ec2851b007e10dce018589261a022cc339a4924795d1eb6580d108a6432cba38f29257167a6b65929b344a67a40cb987d3aee5df48d859e994aa4a6cc3f96cb14ae2954cf480d1057650ac7f69af7212a5734b398d912382369494d9a251a1246b46648c8f214e74fca8a8fc7330a61bcb43951b34a2568cbf09d3d31a25b4c6ef8fcb364250fc70f98212136486c7378e83336e4cccbed8dfd389a37d29ccd6cb088a4e62d7bc4fb2d96295494d8a5708d21424d7b831525c23ee4c3f99c0b5ef5b2c52a929b14ae67a406882bb28563fb423496872a366bdca348319304e5b2c7988a5530b26f44cda9ad712a61a84d809785244a25ac80a976b32f6467c9cd88b311621cdc3c5582794aa4a6cb438f3130465df49a45af794ae4a6cb43951b14aa67a47989823333e19fcd7b96cb14ae14248d6929b33d24b84ccf9827338239bc06896872a3619e4604867f1b2247046d29a251a12332464790a7209654547e3998519ba54acc3482bb285659bc17282d30b625eeca1c8e1f1fd25e34a9c8df5087658fc1ca961b3702541cce58ddf28863f8ca31979f33566a74913982136cd6bde8c69812a8574a6cb43942aa3834704b43977d25354706b43929b14ae67a47988a553046227439b91c135ee619c4e0901524025e12a15d77d23615a1eb658a5706a210dc2e096872856440cab1542bad966894a159d58ada75b4cb654fe394a631ecd128d09235a332452a8fe320263024ccf925d20dd5b4eb699c28b3d35b2c15d99e8b0fb6894c3e5b67b6ce4ccaba3d6cb2ac65d1c83657bbad9646b415d97bb24f23cdc9bf9d99211244bcbe95687ad96067c83a929b01a23cc415d8a5530465a1cdab962914ae51ecbb99d030c223cd4838907f2a3619fcc098737113a2754bea8201231a3fb4a6697ccb6af61fc52a5827b04e3cc452a9b571fce44c2b43d29b14aa3c8479291631e62608cb43982726895a1eb6596871e72067ce538a57086e3cd4e2a9070ad0f5b2cbb98a56a2c75b2c10091632d0d3c9eb658f271e5607ecb434f31b09e4a6ac4ac60931294e662c09398b44b1a14d124f359e6a3cc418a966cb44b6324d125d63b192758ad40d8c935013f96c648fe4b4936324d245131b19244c2c09d8c930256056c649814b0476324c1156a1b1925a82825d8c92096296a8f9d8c923e6296aa8dd8c92a36296abc6d8c92f194ccec649332afab6324bea8a5ab0636324c188a5ab89b6324e26577db1925df2c00d8c930014976c64925cba6b6324e9a5b57b1926d5ad7bd8c935ed61b6c64986cb29f6324ca78a5ab0ff6324c3f5867b192619ac38d8c930e14d16c649344a31b63248c65c9db1927272cbdd8c932f54056c649014aed76324bb55bd1b1926f428b1d8c922c56166c649858b09f6324c275827b192609a9a4d8c9269174fee9f944f2212301cc378c7ab1936324c899798b6436c84bd88a58a027404c529543fafc250fabccca572d960aecbcc94130b2215cc94d96cb08d607fcabb93b32f6a0ef4c269c03303a3cecc988a5101a23f64b2c804d26d6046c52a90c5239a1e741479b27345e42848664fd9b2623024b65979928263f642b9846b0b224ecc1de981d38065ed4e808ddf2536254c664919d2d9a5efc99390d91cde5034ed58d911bea57b4d84998f30d23a0cc2f59318ae607fcc98581db0c66072bccca572f326df4a068c7b1fb23324bcc81ff2d964a6c2359d97288e509ceb697b50ae674046ef8a5736fa76ac7378d091b2222746d2919d12a65efcc5191811bea294460490fd37fa74f47e39aff2bda3a0c861907d2ed95036b65929b08d655dcecb81ff1fb275b41de83bb2f6a16d42b99d01281a4c4c15d889d007e4f540a795790a36664c7b79b13299251a4d9181bb1ff243d47ca84c709925d24ba199db33fa1cdce8389532f0a419cd0d90b936fe4e544b594aeb5ff07fcd7f81953aed6df60ff9b7d1e423c9c8e8579983fe5e64eb652279b4a568c6fa9226a5375b2c52c8a57087e0c64b594fe5914660547f28fdf253575f6c219d7cb44b2274b658a57331a6894bd38a50b44b))) (q (ReplayFast.packedGroup 4 0x485c2c2809707ae450cd0d93aeaf4b19e4bd2566fb31a5b2cd1282bb012e68d444e81f32cde48b41889b85385a5acacc6d98d12a66c8c5288f3130464efccc68a5524ba6052cc6d6cb331a295ac11ca572d96608c52a9cc13646294494d90753001608e52a98231e6273049a28589235a610cebe96cb14aa608c7989cc12692758cd918a51350258349a2858905763e64c4a9812b9837304c218a56b983730479098632d962954de8985924660aeca688a56b0c72954de8985936462944d409c9d20ea41b4c31885721e673dc3f29bee9e435b2ce608a5537a26c8c79083b72076425c15d8a571e763fa4df75cc1ad9673047929b2314a2295442b9a25370662a4e3a8f2714a6432ceb895552752425c81d906d20f654b44ea9b2314a2183c4b68a5522fa5382e60d6cb3982037c7d2843714ad7306d1296cb0b823c94e609b7314ad3c96b6583671e4a295c21b977306fa59c2792ca551e423c948b196cb3646294452a885730466e0cc549c7514a6183c4ea917d2bb25eb2d91d29b14aa6c8cc2c986d1e6267a4c3f987137a2295ce2f858923e6619ae2fdc5f29b611a4e0292c8b64767a452a987f099a05347989823268a4d242c494db3646295ac38ca5530fe0534798982330e23f9452b934529b613342c49b22b0db67a4c3696cb235a) (q (ReplayFast.packedGroup 3 0x6894e3d8a51347e296444e98c92f4d68fed1f984f253568feb65998d344a4a6c2cd9a3f331a5b2c980929b0576025cd1a9459113a53d4a4d96cb331a227415d99c314ae25b4e9a94d128de7272a4dd49b245a41b49df998d2d9646b404b81f30576295cb388f4f26394efe44e8953277d68fe5289a3f01a202b416d969d1f3a3cfcd215301b31a5b2cd1281f3235a025c15d9301346a516444e9c7b392659bc52882dd29ea5c8452b5a43ad96613c44e9a4312a649ec20d89489f3b5b2ccc6929b309e0aec04b9a35113a51647ce906d0622485cc27889d12da5e9290bd2171e960f14e0a5217ad96663452891ad03e6) (ReplayFast.packedGroup 2 0x347e2964b659c7b30615b2eb65998d309e49ecd1280df03e60aece4e82ab084225b44b38a510b364ebc056990702b643bae4ed98d309e0b6c4b68a50b09f613cb659c7b113a0aec52b867f0d067274a68584fb47e2964c27889d12a6252ae3dd6cb331a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080090000000800020000000000000a0008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080090000000800020000000000000a0008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080090000000800020000000000000a0008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 103, 157, 175, 204, 207, 219, 230, 235, 250] 0x4000840080090000000800020000000000000a0008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
