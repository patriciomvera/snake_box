import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x10914b) (leaf 0xeadce252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x138840)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c244)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x140850)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c470881)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfadee25c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc2d7e23c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12c651278)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x110619430)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xdedb624c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x144e82502)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 42 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0xf61ac2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf25dd256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xb9d6c236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x124e42274)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e675282)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2444688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc9d8c240)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1b62744d893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c124e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149e8c516)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee5d53a8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1398c2)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x620bc1682b)) (.fork (leaf 0x1a228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x108e0a264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd55a3246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x5a034)) (.fork (leaf 0x19226444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc658523e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13065927a)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba372)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1448d8)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11d88a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd219422825) (leaf 0x128649276)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x117195) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10de14266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c4f6)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x102dfe3fa)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x136e6627e)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x118e2a26c)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c738c)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xda13425845) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11a804)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11ee36270)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xda19416825)) (.fork (leaf 0x1a224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123816)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13d84a)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1422644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11161b434)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb836e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x145e84506)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1021f43a83d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xbcd722e2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126645274)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ce12266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x101dfc260)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xcbd9031e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x134e6227c)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8c5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5250)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14be9051e)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 15 4 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf05d9256)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb7d68236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122e3e272)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x109e0c416)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x124818)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x15623445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13e8cc)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13e2744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114621440)) (leaf 0x3a43c86b0d41a630849052))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148e8a288)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x110a1f)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf85e925a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a64d276)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x134838)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda1341680d)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea15422815) (leaf 0x103e003fe)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e6827e)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1468dc)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63cc59873)) (.fork (leaf 0xee1cc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11de34270)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd259d338)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc357f2fc)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12d653278)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110e1a432)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145683504)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x112a23)) (.fork (leaf 0x104a07) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12c8a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbbd702de)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643484)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1338b6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd9dac248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10a16d) (leaf 0x13f677282)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xcad8e240)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13466127c)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba354668c5)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1288a0)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14b68f28a)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(conC h 8 (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b826)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x121e3c272)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd5da4346)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13be704de)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x6604c)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc758723e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13165b27a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b22844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2043e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x148689288)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043f879) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf75e725a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbfd782ee)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12964b276)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x16e2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10e615266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19222424809)) (.fork (leaf 0x11218d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13766727e)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1378be)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe7dc838e)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x14d693524)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e43a869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xb4d62234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11fe38270)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x132834)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd45a1246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x4f01e)) (.fork (leaf 0x19224444809) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11f80e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x111e1c436)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b9370)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x146685508)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3785f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf55e3258)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbdd742e6)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13b846)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14167b4f4)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1025fd3f8)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13f84e)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14c691520)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf15db256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb8d6a236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d418)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd7da8248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x610a212422843084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120810)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e22442)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc024e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14968b288)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc78881)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf95eb25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11e80c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e440879)) (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10fe18268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12681c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba1540e815)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd0d9a244)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x104169) (leaf 0x13866927e)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe9dcc252)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14f69728c)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc79873)) (.fork (leaf 0xee1cc33857) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213425845) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1388c0)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1408d0)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc357f23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12ce52278)) (leaf 0x1141dd)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdf5b724c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145683286)) (leaf 0x1101e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1101f7)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12c828)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba56d236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125643274)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xea1942a845)) (.fork (leaf 0x16a25449815) (leaf 0x152874))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133836)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd95ab248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13ee76282)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xca58d240)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x133e604be)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722dc5a8b3)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x128820)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xeedd63aa)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12163b272)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x5b036)) (.fork (leaf 0x1922a444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc6d8623e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x113e2026a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x147e88288)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f87d) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d8aa)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xea19422825) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b23542c855)) (.fork (leaf 0x13e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10de14426)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x15222414809)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x136e664ca)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13783e)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe7dc8250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xed5d3254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb4561234)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f637270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10760740c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x123896)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc4d82302)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13d8ca)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x111e1c268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xe05b924c)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x146685286)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf4de2258)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xbd5732e4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x126e46274)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12422)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xdb5af24a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14167b284)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd260)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c678c7)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe65c5388)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14c69128a)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12363f272)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13d673282)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2102202402803004)) (.fork (leaf 0x15623c45883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc8589310)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e2226a)) (leaf 0x1141d3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xe35bf24e)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a512)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x20220438841) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf8dea25a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc157b2f4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c440871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1348b8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b3364)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xde13c1780f)) (.fork (leaf 0x19e2444788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x131832)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122894)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x137e684ce)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc758e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x10915f) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xe95cb252)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14ee9628c)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 3 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xb355f2bc)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11e635270)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x16224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd2d9e33a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x109151) (leaf 0xfbdf025c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12de54278)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3345688d)) (.fork (leaf 0x13225c4a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdfdb824c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286)) (leaf 0x1f63bc758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf3de0258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xbc5712e0)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xda19431845) (leaf 0x125e44274)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10c611266)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x10c16d) (leaf 0x1428d4)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1308b0)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xcb58f240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1346614c0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe5dc4250)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14be9028a)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b8a6)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b806)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12263d272)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1622b41882d)) (.fork (leaf 0x1a625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x109e0c264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x141852)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x72064)) (.fork (leaf 0x13623445883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc758730c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e84c)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11462126a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689510)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10ea1b)) (.fork (leaf 0x2022043f861) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf7de825a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc05792f0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x129e4c276)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10e615428)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11518d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1376674cc)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x129822)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14685c)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee5d5254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb5563234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x139842)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xde19c17827)) (.fork (leaf 0x16228448889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1328b4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x5702e)) (.fork (leaf 0x15226444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11f88e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12fe5827a)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3545a895)) (.fork (leaf 0x1422644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1358ba)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe0dba24c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x144858)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3783f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf5de4258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11d80a)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13b8c6)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10d613424)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c284)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13666527e)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac668cb)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11862926c)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14ce9228a)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb956b236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13de744e6)) (leaf 0x1d239c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120890)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c288)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023f460881)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11e88c)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12be50278)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x12689c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x144e82286)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13a2540e815)) (.fork (leaf 0x19e27c4788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd159b244)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1386694d0)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14f69752c)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 45 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ce099884e8a7f1a7c35088648a7b13ec46a84f88a6f1a4c47686908a530d6c453835c8a17191430186748a07079c0f0833489ff0d3c268861f0d3113160f884c489ef03541aa44f186ca15342b9854682eb05d444d816e89cb0aac153833e825b04b442744d58bae177c43244d38d2a23ac34c44d18d461a741a744cf88da1a8c33c44cd89fe212a265c40507b5132637e8701069d131e281884a898b07ac19a44b1894a08da257c40707b512b61ed83f584ca098c19a425787ea168a129c25704a60cd211bc84b05ca019c0504231846208dc19f449799a2338221bc4371635124e21b8b18892310dc58b448f886e2c52246c43716250f061e08a2e89170f045164489878228aa243c3c1145112161e08a2687ff0ffc510448387fe287a23bc3ff143911d61ff8a1a88e70ffc50c440d881a280a234c40d1401116e20689fe88b310344fe4457881a27ea22ac00b13e5114e21389a288a3109c4d0444f884e267a226c4271339112e1fd8980881f103c4b84449881e25ba208c41112c510b62088960879f254c21683cf1289111e2168940888b2124315444390921582062c843018901ce423807280d3210c034426184c20cd2220c5290a56219221fc8570c161ebc3c5443d808e213a21dc60b0f5e190a21cc36309421b2424c4437961e000458844358b7a16fc2e085c3069e1aec35e8864825304a442744338eea1ddc19c442992f225ec209c4ad10a101c6262807110a510364fb836513f10ffe50a8a1701af035c42743d9940a222c50343c5946228cc1e1c0ff109d0f06511837d14490efe4f289e3137a221c4df400b8016274c4f0400b88660f0c21389a5084a265c2098987081e25dc20683c1078a0f641ff83bf0016337c66e89068017002c48a43bf877e248a1ffc3ff12590f661ec893a878b0f144a543c18782256a206c40d12d10f0e213842507f6103c20889b9137626a44d18993132a262c4c1897112c610a41e783c31286251449f8933033624c2214c9530852253a219c427084a0fec4e789d1137a26fc21789b5134626544c0897910fe25ea217c9bf137a269c44289a8885b10b44978353126110b61e1893288531424426442793320dec4cd442587f6104c4c243fb884a109c1fd83cf078625544ab894f1286251449f8933033224c2213c41112c9109620789728827104c208840d12cd104e207897488232574001895e881f25ac1b1896c881b0f041fd895887830f141e08948878b0f641e2893887b30ffc1ec892a87ff0ffc2068cdd19b62412206c00b12250ffe1df892087f70f041e7894687830f141e08936878b0f641e2892887b30f641fd8cdb19b2240a1fdc00b12210f661df891e879f0f041e1893487830f141e08926878b0f141e78cd919ae24021e7c00b121d0f161df891c87870f0449283c3078a335466988fc878b002c48543c3877e24621e0c3c10786335c66a88fe8787002c48643c192360efe42389168017210c48440098012230400543a1801222fc005439d801222f40054385801222ec0054381801222d400540078012227c0054005800a21d4003437d800a21cc003437b800a21c40034003800a21bc0034001800221b40014365800221ac0014363800221a400143538002219c001434f90922114430433f908e210c42f4339908a212442e43359086211c42d4303801621040044301801620fc00442ff801620f400442fb9076002a17cc82900150b9e413800a85b71ff400542d38ff6002a15bc7f700150ad63ac800a8563190400342938c7e001a137c63d000d09b631d800684b718e4003424f8c6e001a123c5fd000509162fa800a848715bc00342418ada001a11fc56b000d08f62b48006846b159c00342338aca001a10fc545000508762a180028437150400142198a7a000a10bc4d5000d0856269800684231344003420d899e001a104c4cd000d081626580068407132400341dd898e001a0edc49700050766249800683af124400341d5891e001a0e9c48d000d07462458006837f122400341a9890e001a0d2c485000d068e24180068343116c001419d88b2000a0cdc4570005066622a8002832b001c22980048327001c2288004831b001c2278004830f001c226800482c7001c225800482c3001c224800482bf000c2238000829f000c2228000826b000c22180008247000c2208000821f000c21f8000821b000c21e80008213002421d800a820f002421c800a820b002421b800a81cb002421a800a81c70024219800a81c310b400440df8852002206ec4270011036e207800881b3103400440d1878a0022066c3c3001103261818008818f0c0400440bb83ba001205cc1d7000902b60ea80048107069400040818346000203fc1a1000101f60ce800880f70664004407981ca001203bc0e3000901b6070800480c7037c002406181b6001202fc0d90009017605d800080b302e400040578106001202ac07d0009014e03d800480a301e4002404f80be0002026c05d0001012e02b800480930154002403f80a60012015c051000900a60268004804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x170c2df86a90c420d3c23e86950d4e1ac2256c859080612b22fac0010cae18942ff435f88060d7a1b2c0010dc502f61b2830d017e02f22b5c85907e217d21f2c859049a0fc42b5889b07c914e62b5885888c70d4c23145338f561eb429c85328f1f0d9407b80d301791e361b1856c82b305440ac443b800a10ea02bc05100ae0a6a3c5c16d112a05c21efc85907ca226c1ef45fb8bf621321f1c3e310b10f6e1ed88588f130f9442c45b98b72214a2dac5b510a5169e2d388508b4b169442845ab8b5621422dbc5b710a516ce2d988528f0f00042ff4385870a1ffa321c78910ad10ae002864287430e8421540a5814a212a27dc4fb109513e627c884a89fb13f442544d786f6135a221c0d7088501ce0388072834f00040d34495800612523adc3810eb515c61b280bc860b0e04182454786fa15c204fc09f109502a6054884a8143028442540a38146212a053c0a7109500b61a9802c825f04bc42741df800a077a19dc33b10ad0cde19b8856878f0e141e3412b8256213a02dc00300b5067e1b28546800f001c0cf415d82ba214a3c2c78b10ad1dde3c688568b471e3c42b4517900e216228ac5a310a1144e3c2885687bb0f7442c45118a26213224cc3630931143e28b884c8a1b1434426445b8a2a2132218c50f10990dce288884c80130024218436d86da0dcc431444f90ae1f9c344853a8823116c22789ed13de0efc42689d313ae270c2088635934e13ac4d4444f93a6113a0fccbcf0c6a2f420fac1f503f20cd2204c40901aa10323b8c74f0c8e1a62189c31306691dae386870f10c91d5e3ab8950889f113c4ed45518aa232a23afc551194d10a6214897c8e0f1c1c4c6475990a212a41dac8510b82169a1d4c3b50752218a11ccb8104722e0a2e2cab90b8a2aea37fc74d10991bee57a818f15e51b7e5638ac915722aec556889d154917c65c086a5170516c62d8885286bf07341af450581aa0d72240c481109913b612482d50511132e26886df069d04c6098884e8947128c24e884b05b2028222ec6ff0df6219222ac4cb10b111461d980ed0711112e2b985750671063e0c788530be22132217c17b02d9109e0bd816d084b055c0aa8334881b0ee435543ff86a611721fdc6490fb619f21ecc8510b5623742d343c190a615742df85b485531b24362833881270aa4152886280170f643ac83c107fe103c509840d08a2112c00583fb084a109c4f989f5085e11544d489a713ca278c4bc897b012613b442544559302265422a89a913ca262c282884c88ab268c4c889a1136e272c4e989dc8897112c4d88455077e271a228c455077e11444e589df001627d23acc3c514790f665278a4d0eb20f6451f4759881e283c241848b08d30f1451d440f88d21d6422789df081e11444e6475993e2113c4e989da889f103c4e489c7085e10461e789ac881f0f3c22589b2879f113c3ac875f081e10443ab83ce8ebf10a44bf47598e0e263a3abc84d129a12044a747559602001c58147499676001459e47439692199c5a54741909a301c3a98c088e5b31ec3f08c7c8aa315446528689194515462a888568e2b33041d08cc288a733240048cca88a3112c4db84530e0e10944c9444b88a21c54214844a8e2b1c1c4c8442992f225ec214806710951c2e59781cf1659056e0ad88528e13033c09b81308e0f2624038898a8e072dec5c78b9117022e0c5ba88ab16d91bde329873508ca19d2373c46f0e6a1532372c73508de193433a46e3838e07d40d346df8c1219f236dc5c10b7e1342358c6b110c91aa6348869b08fa1a9c1a786a910c91ab634d8695049e11f41a746a78d4e1ab236cc7ed0fae1f4a2d4c5a910a11ab6356834e8da31f743e9446389b6118c22e44d989b2136c19c46bb8c921ace3ed87d28d5f214440585a4846b316c1b88c5c8467214411a82330b49168642b878b11d21e32130c5a110a1097612e826087e70fcc344885687c30f8442c46ab839a0d52349c7670ed20ce2344c81310a11a0e42685110406198628d834e8a031404425436786ce0da419f4641810a021c19a4325864a0c8c19a463f87160e444314203909a1444101850c8a771e1c42b45398a7214ec43245338f621eb43d587af069e14cc29a88648c7b316c3d98c5c8c77235c394463981d205d21acc35f111e0d622b5c24d0ad518de32683388c6b1c2c383834e8c67134433c46318ee21dbc19c426784ce097c26e85f28c5f193c33a462b94d62a0230fc4b70b6d18664648516843308644294617861215ba2fec5fd109518564278133111e04b2309c53f0ced17f6283850909f917ee0ee820d0a2517e664783851921166639a85988bef22640b64541831615022fac30f07c917ce32387288bd32f3c1568bd08ba709341f0407180e221322e8cba5176d172e60a8381182d165e65785968b930c641ed45c7915e0f8a2ddc5bb10a516b6310834e8b33137432388f50e510e761ce8cb88b2f0e7465b458b8f5a1eac43245898ca219d22b7c3f107c9056642981590b0221420dec1bd0add16062df85ba8aff1a2434186768adf184442b456d89b212622b5c3f107bd15a62a9834e8acf0a1445182868acb23ec3e9456198b60dac62e455199460fe4652454d8cea23b433945458e1221921ceccb3073a32d22a1c84d0a1a2354287453d8a7a212a10cc21b043216ea2a0c15102d5)) (q (ReplayFast.packedGroup 6 0x21545f7885b09222482497c5bd125d231e463867a927b15543d88512919b214c2df88cc9277183c1fd493980ce12ac05040af93ca278c05780b3067d24de0e58358926b09042d4493383220edc00449318d261aea497c5c310c924b65e38bdc925703f40b5492983a2068c21849278b821692492c60b0cf1248e2a783389243217c6178917123f310448ecc5318c9246e31487f10d350b0e161833e923332141dd8c86922f1fec3a0839d0ffa11a42cb8452922b06fc0eb84309227188c30287670f0d24462e0834e921f170426b490d8322218a485c1f703e61092484ca971559239633b88e50cf1241e268834f0c160fea482c8cb0a01240e24e8498912714ec12085a282e305ac449817088c311841ff4901848608f42dc48ff8fb623f630788ed8cea074c33e48eb88d6146c28048e990ae1f6c3ae88d691c3213428c84b90a21237e1c78450897f12fc24c44fb90961cf4237884b0956177427d417982f206240ba42118a2a08442d448db9096146425284cc91af215c2fa88b4913f227c42948cf8aaa1efc28948cd8aba16e2460c1151112046a05bc1b7054e0a2205ac0b7016a218a3bcc46507fd186e300861b0f0d119e23383fe861b0c34185833486431de41908858917f0df427248bd840a0854288458190a615742c048bb869e1344310869a916b215c2d187770c1615541a748af8eee09b429d48a98e561ccc2c548a58aaa16923b1c7610ec60ce2451c6050f0d227e25b85c1113316ec46f85b686271d8418948958282051c27245f58f5e1ec41a744138826212a189c6070be90c461888312911f014c19f488d91162214032856681d706b40d3408980620224075802c8c2f072c0d3405d8c2e216202cc05d00b20f6a445c13702761392443c31f063a0cd2088c1111122044a442c13702760cfa43fc31710eb0fc41f346718cda19c429d43f98d120fe442b487380660404016487183f607f419a486f8c461e1a436c5e917b902a642580a910fa028a435c84b015e20e603280a4906f30e462848239872312a247cc2917fa123a3fccbd517cd1fde3698bc48feb2eac5e247e997562efa3f2cb8717391f662248b708faf2d745b8474396ba2dda37dc6fb0e851f0e55f8ad28f332afc56c4757890a2aa23aaca9315511d4e5498aae88e711cc54043c5878a29723a4ca4314b91cb61e28a568e2b290c52b47138e161fe45f4470b8e0e1fdc5eb47078da61fd45e046d38da61fa45d646d3891a1f945cf448d88ea1d545c4447588921d245b944498da6112423a848d16491b4e3858b5e889317e422487d915d517e62f387d715a9179e2b68799158115b6242875715551216242875315291216239872d150511ce22b848514d9115e1e2847314b10f1622b83c514890d8e369849d06c6166c25f856c8ac720e4411448390721f0a211c8390e250bf641c8562832f20dc2f340cb832e032a100c2fd040101ae211806a879f0f3c241442d879e275c216871513d5115e1e784570e0e27622a8c5f90aa11ffe2fc87fe8ff71fec3ff486998b231aa433cc5718d5218662c8c6890bf315c634485d9862311a42dcc31188921565f9849290932f345f04847979a2f7a422cbcb17bd210e5d28bb890832df45c9483f96fe2e4a41ecb7f172920ee2448b68886f2b7c21b483195c210da414cab71595209e55a8aca904b2adc566481395122a7a403ca8b1541002e0058a788917002c53b448393ae115a1e7c483079e26ba241c9ab1389114e65d845288d332ec65f440f881e2982223c40f14bd002e207800b14c510462238a46881f201c234848b090610442078a10900f111c5254803888e2922229ccbd08a50e76658839c8aa332842a847ff993e15423afcc9d0ebd1ff664d875e8bf331e42fc47fb98ee17e2371cc750dc51d0663986e28d6331bc3584493980a124a248cc030921172e60085cb0e82303a2e5c5cb18391fe65e987f7977a1fd65d487e997361f965c2875596de1d263858b5a89132cac24444879652121a23bcb2708ed1d0e59184748e1712343a1874916421c2c59847498e922cfa3a1c743169910de578843688b32bbc22c444d95da113237dcae9089112363ec848d0eaa2b9c37d8af68eab1d5458247d995a21f5e55e8799954e1d5e548875394fe1cb6534848594aa11ce1e28a4088af27a421643c58e2a0f1424284731412279c22b43c5878a28d238ac9d50e0f26ac4e04429927e10a224bc93d0851114e24b84530e2a331a229c453199d125e24b87070e2a3312383c453199917e62fc8c8d0e5a320a2fcc5f9192d1b8e3718c8b0e5a3202371c5f919291ac63588c890e5a31fa358c5f91925124e24987411825124e2e58c20892312443a08c108923172c60f448f891e1d04606448f8b96306a244c489091e1c2c59c448f8e922d1a244c74316a9121e24384890e162cda244c7491689121e3a18b5288ef11dc243870b1669121e3a48b4288ef1d0c5a8447588ea11dc3858b3288ef1d245a044758e862d3a21bc43708ea1bec57f44758eaa2c3222cc49308b21bec57e44598eaa2c2a226c491089a1bec57d444d8eaa2c22224c48f08921bec57c44498eaa2c1a223c447091210445068476888f0f1451c442d885a121c23a8459141510b61e28a36885311343838429089210b422387568ab3156442846a98ea621322ffc5bd0b82) (q (ReplayFast.packedGroup 6 0x138424e8591098103ce07880f3066928762ab87dd0a75238e47182609437214c55185c5155a2b0a50cc741123f277448f4a1798ca1d02384c709109d28563a7884c94270d54056835c942321442df842c941f1b34367833889831b3c2608498941b09640d681e112f5040e081800d03e200cc50346df95921b7c5518aac941705cc441816a9413212c2ee8a02940f0cd4320802c940b0dd44314a0390961cd423784fc8b9b2ae42e68aba940305ec08a42e185c2218a4ffc9dd18812286450828493fb0ec41aa49fb87620d720dbc1b710f927e639b872f0509156642b85590a2521f6144887d0505104e1c0886480cf019c20949f5872627d24fbc9ad00060cfa4fac03b022527ce069835493e3000c1a746278c4e1e1a0ddc1bb0c0e0a02024c7db103500a60248029025d27be39b872f0501030e061855910ad27b65c585f08b2b183c3ed867d11fe09bc1a744bf89ce12fa0a9c59502a6214a257c85902a212ba4f5c24901160bcc4d246618a321982030c11300c204524e6c84d06e6234422d49698496072c075494181760cfa490c9d3077d245e23f8466915b215c302844e84ff09fc456828090d3213c0678137025d125e434849712d121a642b849718aa21a44e689168e7f125c39f894117222e8c5c5892088232464529884f147e254c2088a5b14dd27a624b891690ab1cfc42a448f92821cfc24746b1892e1ac22e5c73f0b95200e48c88028df7250c37d44499232250c214844916ed11de4a184768bcf246421485e715b1121e4a184869077250c41d44479232111a4f3c91908210f1621489190789103e48c840e8da710a44a189190da62efa23ac919128610a423a47d9885224644a187d88eaf246421487568adb2464214856c8e0f10a44a189190e0d12362148919128612345ce472d8852246439645f9923210a42fc49e1885224642f38ad288e72464214847288af24642148456877f246421483be890b24642148485155d204e0058812900f002c40347f79232250c21487f68ff7125c3fd4551892e15423ffc4970ffd1b8e24b86e28e83125c3a0485d9282217242dc94110b5124639f849089271cfc5fa849293bf250461649dd928230ba4edc33504ba072c14c49d981ee03ec19a49d781aa05722e7c6df151a2a5a2e6c5cf0b9a0d3a1ddc5c107b107be31283ba83d307a40f7833493ab279429089e291b32e9c2f488d893a303f44e7c18b02e527366328c670c7a312462749cb8c1a0d3a4e4cc5b135a31724e3c4291232294c23949c588f2117c1ff49c3909e062c06a8130938308e45ba8b5716c116ce2d988e30b6126ee322864b067116562ca88509373170425b85b4936f0bcc124829892b713ac26e80a88917181c29d400b9232122c005895314a1002e223800a9283308c1908c249233281448c8a050186281a48cc8570ab2281a24bc919109d10a6214895b109611c424b473f97f22fdc4a0873f109526d627384bd093126ce07a83af071126c6425808702f600c405049af839a0ebc1aa4043808600bc016405d90b2100c02e49ad8f7e1ef41a749ab85be0ba4431495585de0b4205bc955016e0cfa14dc07109860a6a4d4c6a90e9a0a82467c8cf10ad269e3a7884c934b0b6416849a390ae1554302853a9343073417982a0933f21344cec4e709d20ce24cdc3390c62157c27841d5806200b20d4c1a903aa10c24ccc73705b21ca20cdc19b033214320d2c511034a143240dc857069e22d430582930cf9145e42c881b0a2d265e425851b08d623ac465c8cb09f9265628e851f10c923ae475884a930b261446588a48d0721341a7847d0d05264e4268519096e14424c8c02f008200b249fc2f30d52134449f88ba931f215c4288163031a155445a82430b5126361d883889317049c092835c931319ec33e84710fc2044a3c6c4bd0f19261e42585dd08de14f2452c8510b7e22924c2c8510b7e15542d447a98c521ea24c1c5d90bc214fa482c1b112f517f633b825b0ce9141e42585070a1224142fe498188e203cc016497f909e011c42783b901aa03ec094497d8bc603a40b7423f8a2a08fc2d3497b8392069a4bcc7db10ad25de42b81b30a761f6a4bac035005925ce0eb81d309f125c642684c30a8525be292852310c925b623e884c924b1344492834e92d70d541ae81c500ee0cfa490cba1176a2f1c490492b89a20d3c305867c918f231c33e4205880a0f9a0eec1dd040a10b210ac18b12550816102821508610a36146828b06b125a662a8869122e259e2b08c6483bb08340ee8430829729940a58a6692cb0484460496390a21704254842c87ef0fdc1d048d9975e187e5e18bd8885b21442d288d90b4d0f3e42984d10db6187a1dfc3cf077e10b2169c2d310c92586032888492bf00f423780a092bb126c2d2495b892e00f4214458794ca161c533403f814a028402b803f067d256662d87bf18b9255e052803f0141255603282ab0acd254e532813f14cd0ae65e782b917a1254619f8885006e23024a7cc3d189d25365478a968a93112c2a447758eea0eea453c8a706b5252e42b87651293183c3ed88928c07072c1aa43bb8c061e1a0fbc3bb109d07ce0fb81f30669251e23e8694928b05ec074816e92872c740de8b1e92832fdc1758bf891f7183c3c845498a92067a28bc8fb0a2d24fe35484d308fa2132490c84910da) (ReplayFast.packedGroup 6 0x1a5e34b88c90d352966408890482ef05dc0c481728ef311fc3bc49e98b221e32490c177031205ba169c6bf0e961ca215ac2b505a523de1fa83648ffb1ff42cb43ed91e21cc435f87d887d30fa41f688628fb313743a687288c6b296431a89bd109621344e989d50fb1225631a8920885323dc52c86350851122647b863514b2122224bc895092d1cfe47b88950e7d271e52c8635138d24fe44a89e88fcb23dc3f2444994b218d449f84488bcf18d452c85e6908723dc42145d191ee17421e2c63507891b4e47b863514b224fc3694a738c6a29643ec47578c6a29643ab456d8c6a29642b6470791ee296431a893f0e0d1cb631a872c8bf318d452c85f893c318d452c89e088e718d452c847288af18d422b43bf8c6a0efa315ca590c55121652c86350909204e52c8812801729640058a8915411fde47b8a590c6a24fc3fb439d912a0e722cbc8950b2d29b647b8ba094d729645434a6994b22a12531c8f71745298631088bb11921a5a488c6190a2123e623f86908c8721641f483fd0f1112362df891088eb296447b863508ea1f94455848c843f220c1bd89ac8437086c10f853a8ab3030c32188f90ab1297e3f0811488f3139414d446188f2118252ec7550f331e6422640bf807602fc1cdc39b02250bde3ee894280130bdc004406380ee018c08d48ab91562db244accab081632b2403ca59150e201a36fcab30dbd050e44a81430125131e26688c5098d24d6121893481df03bc4274a5994f6054c53e45cf90a62a9455885ce94af21641f8825507b922de42c88b707b52956025833e94a32f7432a465d93fe314a32bc6570cba0ce229cc859080e14e2501c8570f5e168a2edc9950bb6280a440c7c30df50a7e14f88810541293e4f289e30a6214be2978864949b0ce450787869497248431ac635109928d654c8aad1469174e20385d2943326145bc4655945a2862327c64f0caa0ce2524c8570fb6168a45bc8b707c11be626186f893e7178c1798a36928723c43e94919910e07344f9478f910e1e3a46cc44d15862b5a036c06d067d20a646c8a248b971cc42e5470b876a20a22e5c4ab0dd110a649f85cb1232250c214870b17d9113649f844c891324fc24446fb927e1bea22cc93f08b120c649f8830886f24fc21b4475927e11d23ecc93f0fb1123649f848c86230c441c68388948f073c34d4a458902011c4d38694948718f46324a41831605aa4b0c289050a06d44b04a3d87d60fbc42e405f839a0d7c02f8354829b00dc0a68a0094770fbc1d0421588360852027c84b006e02a2026c04d009e056a51cc55f01ae27f442740558542015414c4a3785aa0924168496d89a625b445d45998e9e16624a6cac70dbe17144a649d189a2132c23688e491070ddc1bc833e842b274444182148b1b29942c68a668d6b2e0435a8b82946b2b14546875493ef0de44fb4653933a0ce4329872894571cbc1764a2980ce1692510c005069d27de1bb89f6941b06140c7817285db1d2c2f942e185da0b824efc19f01ae157c42783b906a927764178858927f2b940c28ae2881f103c5298a5a91ef2e641288b96917f144c47b853a8177149c296834e817302ec05c8286838307040d344f7880a13da44ec8570c86239c3bb485d827a04e4431485b947e1d245378a7112a6294438a45f78bee05ba414c23f069d20962e085bf127d151638285448a3b21342f5851d0a1d118e09184628293318437141438286052427244638896118a344c829104a2ae455d8ab1154a2274551461190ae202429d42e78a760b9c3c241d783ae06fc22d443f91ae215c2fa868911ba20443c2843f0c220d3c45f82888927124c42e44778926216a226c44d08ed111e2238a72881f103c53a485d93ba2172389c9dd1885123e2e58bd517d912262478943085224643894487890e250c2448b6a9373121c5b34985890e2d922e5c5cb13bd12465f884908bc7023c51544df89be2132275c4eb1099061642885e3030a212a4bec16314511b0e00a86c292f3053c51044e38e7a138a4bbc9b910a507be32281ee920b261442848a7824a049c453898a86170c2c48249138baa25f23bac64f0ee906ce0d681b3036225e433e4873836225da3b9c64f12251db60f888728adf1db442c875d0ee615bc42b4505880a14124cdc15f1335281618e8a0c863707ac18d8968897f1b3c25f480198b6317411a8a04896b164424d84b509310c4e362831287e7107c1f9880107c101a603380688e93200c3a44a33831e17b40ba48399072212a4d0c249134113062c884c08cc7162c29985d9099916ce2d98852874f199433183388197032c1d34a318fbe17f2517c60f0fb619d2271c4ab09c518ee235867a89c7183c40886e8811b1ca431d816f09c602344254a2d97de1242514ca2910ad202e023802c8d87221c4bd451790b21b0c40585930a2d0c361868905066928ae0488334945317d42aa864291c7153c0cf487f90b210741f0420582a2081218bc99b0671029e0538883013d0c5618a8317066921d643a887f062a0cd228ac85111c6145250eca1d10ad130625084c0933704d4087858f1335215642a885a944f2f64512c9df17d6172a511c7b718b90a5614a8bba9187212c26688c30a01288634986070f0d22ae5c088ab17051fe63fc848e8c6f194c31b43e390b20f7445883e290f3046c43c8118943f)))) (q (q (ReplayFast.packedGroup 6 0x5ec42780e90f16251442681210e9e128404481cf039614dc213847f0062259408a88570fc2183c3498b048113089c20e807b1096022c427894502f61e2c42880e902ae048406c8127105e100c20e825f07be09cc15082c90112280a06cc3210612221c42b80310fb6183c4088af880f721340f7822704b601ec42884ab0c92214c0fb89e90676054c0aa8157109e03640e7834303961a5c2f183350db60d4c07083cd0eea1abc491833681c30d4c429885103ee192434b86db0d3a1a8c074873d0956107412f840307be0fe438585a5030a244c0618a33024e04842848a7502361f8401884710a161d3c19c85370a0e086206cc8510806089c0f7807b0676213c07483b7075610741ac80d902aa097c2f182cf034d0366490882f04be0f7c06c80e104be08cc15083ef0ca503861f2885680f721442558853080607dc1908347067a0c2418e831f10ae178c3ed860f10221aec11984e3149214ec07782b105f2153c2aa884d00f6054c1eb842506a615dc2bc82fd0846120c2b184430f820bfc181882112ee1c4203dc25f08060a8417780e1109a1074428817102da01ec0c7818502fa099423e884f0e160eac2c9886307d621fa19dc41d0806097c41783da84cb0a8414d86a90a85096e1dc884e846722cc2714227844e054442780e90316107c505884b157e2132113cbe303de312451f89e7081e201c5358a8d15361a24567843710a231b44298aa30b8a2ac45638adb08b2121c397823310ae30d42b0884f082203a45348a9714362b5c22689b9083e089c55f884c844f212c44a8ad9109a1d544178a8b0f86326421786fb044d08ce328872f10a621443ed860f1022213c0748233157e2132119c84b02f62b5442684a10e9e29f420f808d09d204843498af8842f27944f18ae1015d07be0f782170692107412f882f095d085e0f78151042e107c119826504c603cc57f4233869207bc20f882f095d085e4268abf109507be19d841d10a60d441a28349080621440fb884d03de0ee442741ef8c92213c1d583b701d207bc045817b15e625140bc8a3302a605540ab8121113e1cbc3a7873f10ae0cdc4b283e900620bbc4ed80710a6507be12f840311122134428884b0956214c4f4873d03de19243ae881109c6096c45982a105361aa44128217109a214c4288593103208cc2da421787ca1c9c10b488990ae0fc419b473f8fb6183c3ae8b068ca70bbc4314509883a097c20183db02aa055c57481e912ea280a19dc50910990cde42b833b11120cda284c85310a207dc250873f02f620b441588f10a120ee442745098e9e17fc42780e90e5e07bc5458a7d0ca628cc2c7855f0b7616e428487a50d211cfe55f884a8b3b215c40888e48a6716044b642fb91a20f0210bc8570fb6085a113cb63044e1c0c5bd8a63107a210a113cbbb16c62dec2f8873f16ea1d0c5b6822716ad085e425873d132e12ac2ce821705f6131c2f0853292cb03a40b289648a67212c255873d10ae183c40884e30b461eac29984c70a021764235876b15411676425873d132e12ac42b8aa11022167444f4b0d8b8a2a9210bc8571542085c2714b0b8fb62c263ae894295f72bec37d4b0795aa2c164608af91022215a002c00501752be6460811b018614ea116ca0b02ea021c2124227844e08b44ba8af884b7188434b826f04b61ba2581c0f302d92c0642c8151083a22da57fc17b02e6062c4274afd8e26314a54fc2f303c62a7a57dc75f0f852be60ab8155084a0c5457c4abf8e622afa57cc3f515712bde23e89cc95b328fc4278a5312a62b621cdc17b07352bd6320842e93db29b44f64af3811610ba578cb7515c92af65b685f115790e6e01d839a8493092404982a0849f0a4c1274aef86fa0cfa576cadb08b12bae62d888318b9186634186610c3129be5378a6895d3023c2f1861783d2185a573c5030d85128625089b48d870fd4361833495cb2e2c5364ae380762802570c37d01752b7e22085f495b31c543154ad5807a00ec33a49b58b2226d2461c73d11852b4e2ae87b10aaa16fc2a34ad18c562a623afc62b0ea9143e25b850e8b2f1d7c2cb4acd96c62dd2565c75511012b265c58a6d175d2b063078a48957f137453e4abd96ea1cfa55dcad708992506150805512811d5e4de884b109a274c4ea87569573071c0d345f98bf21bea48ec85f13fe247449f4ab78eba1aea461c4d111852ad62358676955f0c84555c6bb10ad2aa61d8884e954f316c10f8c5c8edf2ec45e185e917b107be3b781ee94eb169c2d2818514e92a2630787db15112a8642b881111d123de47b8334953f097c16e808b05a12a5642b8a938c1e1f6c408853a952329cc23a87e504722d5a547c54f0c9d2a2e04584eb14f923964728856951315543c84a878fae1f92542c58f0b220ce203dc16b00f605b2541c84d0ea2130c2884a81831e282a53fc5570a2929f632d8a7b8e9e1ca2501c8590806185c475c42507b5239647f88e890df181c43748c98e7a183c33a478d8e7a134449d468393261a0a24fc49f0f19183642b860d1405093e12786968a1f064c0c686610a1e23244c9459d90ae1d743ed860f11d614ec46b859d11b5230e472846b099513661bd834e8227230c2808471022508ce2af823309b20ce43308a7988fe2732530ca61069d29de53987e484cf1d3c1334a75818604624b6c4d112d9) (q (ReplayFast.packedGroup 6 0x1b2c363805d10ad19ae498847f0d2a19ac1ff46b180ba215a28bc0e10d8e213c1d886cb015e2c2c02e885681c3214c42783b110a201ec0708857105e1e3a03dc8590a2e1b1c03d463585e2217224bc01b003200744a84383971e18621a1c757034322042e28850815f02bc429885103421b1c20f885883430e0c20f851700f502be3cc872317c62b3c4278953147e292c3a48a6f15461e6436486c515b228d455d86b116c60ee45b68b750d7e1b1c42989e7081e2a74558894d15da26e4381800b0d12121c5bd883d0c3221442e28a8d14a632645dd88f30d96201c63685f115ca179c5e3884910da28b42498825015e1b1c365805c815f30cc4ff8497187a28943b787e50c6a0ee42f88bbb16da2dd45728be3186632645678953147e292c3a48a6f13ce103c54e8ab1129a2bb456c8a35157626e438185e7178e21b40058689090e2dec41e8619109228b424989ff092e30f4512876f0fca183c3ed88110cb6216420185c514a603a40bd884d13a61d3c0d08c49157a316c62e8959067a0d0c1bc83770f7a1e240578a7304e626fc14d84dd0cc2116c3e6847d160e04ec55341a18fb61d742298a4903421e74348482580ba215a410c08b12891e663cc8857105e1e3a403c3b1109d20165ab85f116c22e3c30c8abc8ceb183c33a467f8c1e19fa3f1cb6d0be22a1a3e5c60f0e7a1f6c3e9867508ca1a4a359c3210f95086e0a988b707c20f6c42b83f90642183c3ed821b0d651f5e45b8aaf07b51f2e1848aaa8f872a5c50d47c18c92230a359c64f0d651e6607089dc8f1f2164184840307c91ac655186b110a51d8e25b85ba8e4b1cc41ce44438f322c3422146ef839e1bbc150471f89a222ec23e84d28e2324bc2d4449197b2124237ec5e30a811bee3f187ab0b451ba63b784908d7b29e419c4611924614522fbc9b916f115965ed849089bf060c51d44c1864a23da22ec8d30b75115625387010dd10d8e275836288a70ce43b184118a9e14ea1cec4dd14f50d8e50a872881c32aa407042618ea607ba11fc39d08a50816482868281c320cc070416f94362aea078c9e50176278a070c7db03ee01ec20f816f10a60384102808b02f61944078420582de214c20f807b01c221340a884050fb607dc425873d10a220442718255047e0954408884b0e7a183c3e5820507e2108c3938555082108160a884050fb6081443f830906c62a3c308423f847e06140788091011e137c4438875132e0f6c4a584c8847f212c25588110e7a183c29e846b0992155411f8261100a090c580851281e303c42fb4411932e1322078c15101de03c43e985650e220c8422a40e182a207dc42683ed01c2212a0b7c07b083e05bc20886bd109a130c428815302f6022c30787db0e4e1c7c38d872509822b5422e884d09862144408860f09c62414264846b03ae19fa22ec0a90dfa019c37d8675109e03a44a281211466117458346fd909a130c42888110c1e1ba445286fd099202ec0eb89cd034619fa35ec41102de107c57980ef0fb607dc32885650fa60c842e6445d83361a4a208c16f00f6107c20843dd91720f72208c84b0e7a1f6c41787270e4a20ac41686bd109a212c39e860f0fb6214440884e30956265c26485550a2a176422e87b51512144c1908a5682df183c3ed81f700f6107c478872f0f1e2b540bd88511022213420884a109d613a4349894301de05bc57c8121109d03863ed841109d613a4273842f0d2603823c7c84b07da213235ec84b0c1e054c428881109c612ac48284c908d619fc35e89730bb211722b1c7670ac51de61df87148eeb2de439fcb8f0bc91c46134826b0bc62c0a2e6c25f0b99165e61f8c4f18ce1d042a8839d0b2e114a385c0e9139d1bee01d82dd01411b0642680bb091a11f421846b5891a16922e6c40307b5089e57282270d6a1f5c2e688808d63214454685c51595165e2cb86b118c2318c2b08c33104519ce5ab86728d5f2f245ee467b839e0d62339c7430be22b92333cbc914a103ce07981748cc7316c4fb8c5c8a8f15542a3464b85ca2582009c013001e2462287c50f109918ae0aa80130f1d136e32584db0ef1040e008800f0205121e4188486886f10dc243461f906220ea234c43710750e761ce84688c33298c42145e794c62ed22f2ca631765111e2238a6a881f103c535445995ba11622e9ca7114d1044e089884a8af31864426457783c627ca133c73504cd158e360886e8ab3174c42c4463821a118a2a1c18d12f9048e09189788a670c1c076838f131907fe33381fe8a1706142f244a18d921282284c49d13d1141e2ac8856898f131c42540c581860312181c3030df500164f289e3000a02ba241c9e10df511360ad805302b91116561879883df07bc51a44438bce1132211c8570fb6183c29d44118e5e0fa63a68264879b19ec477867286a3214c2af858f0b690d163a5891a8677068419c43378c561d4a181ca8d13c10bfe331884a85fb1d344ce826485df148c2c542b183c22ae2132c8f10e51096e30f8490822f046443b81168467216c5344227971a29b203dc83300f5086620e8a9e817f05ec07880be83df2c3456140e181de250a06cc1cf088902264278a5312a611d203dc07b105e216203dc22700f6022420e8151063a0c7c2f181710316213a044c41d04be20bc257407b844e107442881f710a6096c03d884b0116) (ReplayFast.packedGroup 6 0xd261a4834c86030c04291854c89f713ec42c44af90b2100c1cc41c790b212bc458839881d7071c075450b8c921c7a10dc1ad0435127e364849e80db11f437d405390a60354015850b02b6014c0364553807204ec08a42938526154a44bc897109d0bb639a82ec917b06fc34d48b38326061c4744897877204a244ac0670b551f8642c8405073118de19c86370fc11d1e426851f0e8e14422d1c5a311ba1e121c6c38d1319051e0a3886290f7213c09d86c08ccb119451743ff8cca0ffa024c04910ad02de1f880b690ef019445e486f867e221401b8a008f87239c33b467b8d32134c33d406f80de214a35cc877022918c64558ae486cf0d9c4418a488b93149c2968924875f0ebc18c835e835f0c5419a83f5035e2ae227dc4030b9113e642584fb0bba12ac46a84f889b31ae454085b280ef01dc52a43cf913e23341e78a608267021c01986b28263213c098887b02651066225863112850f9e2c384d902890ea621283e6820f106429b4105820e04141d485368c4705444288a8d0f850e860bf83a083f30ce43118a4c81bf03a457140db83f2000c161407d80fa036c06f886280db01b4067833e90931ccc395892e8fc3283c3134799891a21423c8c8531546171452e476f8fda1fcc49741fb83f621623b0c393098a03b2228c1f508a11bee35184d283fb0fe444e41fb8632106c0fd81fd084a16e22b3c6a3128d14ee3ed803d06f6019429d82870aaa159a33ac72f0ce9196642b85570fba22ba23dc84b02f6029222fc45f08f60ffa2d8cbaf1792212442a885f116624fa2b4c84d031e062c2b4850c869b0d340944563944a17a45ec43e18cb2158a1eec85907ba0f82140c0d701aa16c204ec097013a0a022eac481134e1a422a9c8c30cf903060608137022d12ce24d84b3093103b6076898c8a93064c0c680f11099119e2a987bf0f2105b60c285d502d9111e2238a65081e279c51f889714cd0e8e3f083a2848323b412044438c6e119a12ec44310a1086e12e821a88e7231c4c44135826a15220f7c47303dd1ace008886e8ca711cc44a462b8ec21e62313c7610c4d13f611e876e89bf0c6435941e583ca13f2174c2e909bd173637d88568b8f24f442b45b98b9a21621b1c08b06c50e6642c85c707b5060e0c1839888bb214c22e85b88647098c191400f801e18aa161c2c3179d092632982489233007400c81449207008400f8144899b213c07489c282271b5c4814083899a061408940818102020c1aa490d91b623a2480c37d03f123de0d2834e80db04c4015806c886706c442b83f910e6153c428430d88661d941a9830d10ad125635184948677087419d48f3837a0a02161cbd105720b0a25cc84d0cc20d3c25c845a91df06b414048e590a2202448243b5876a2142469c0bb08611b06022812c8c6716fc3604567837a18ca29dc2850ace0a1c1fc8857037a1f6c29d45498ab61522462c4d10c922ad448341ab83560702461c8c50cf122462408970876b12941da402b826200ac09447038e0604ae448812a917b0aac14248bb87262b8a459cc6518a627fc51685e917b9228612581ad050d189e30286269133212c39a8996912b07bc55d48898f22073c1b5835890ff255c27248779116192a08cc0c30aae046235cc8530bda16ca108c211126a0d3a2c4c7db0b1102d605a89cc87330ba41cc46b78c8e274204fc27704fa027a21ac8590806221c1ef43658d721adc21a432386460d92079c64102e2055c079463982f618e243ac3350a0621be4ec880a8eeb213c074877485072284141485b952e173c559894c81e705ec079484390a2177453f42f787860bda1f4c4dd07d1119e19c899d08cd20ee3f087df023120c617981cd00a92096560885683df292c4018a5b14de2a6424281ef10a1201e23787e70b05115639e8454900b04ec4b547e5827600dc57c4373909a17d42a6847d06e5090629d85a30482132a06ccb6d1372036231dc6a30c75110e2b6844289072a9424147e397762af23e5cb570fc51e76190830908451e6631288a282970c644fe414594ca299c427814b02890fde272887c87330e641fb478f8c9e048c19c46b9925e1ae421a44f990961cf423784f88c2719243094703831e1c0a037c06f02b51e1e2e888448eeb2174098476f84861174480460d831224322b4c4c310a5108642b85f50eee18342b442db85b626521c4c0fd08420e220a2c145067d1d5e1ba837110c505060a088628087010c19f471d839e1e1a07cc10101f11c0e06b812880bf100c02f46c7845e191c352867c8d63288c62d466b834a22f44d6462d938a0ce230bc403135d15363d587ad15bd14de20080088a2f120428644539022114a0adc853080a03540ad450b90a610144eb44fd87261142009c403002503e607c833484c32a3454b826110a10cbe56184588437185c19a4197930a1dd206ccb7901b10386425846b0a3613f206ccbbb100902be44c885280f707dc419807b083e02ba03dc85310a2213c1d8807a815f214c428884f07720ec4057865b00f6038436586c70d7e1b1436488f30806145c06c80e1015e213c1d883b90cb61b2c36386b10e3a1c84364884d0cd50366359821b0fae1e241fc87030f9624ec47f89310fb6183c390871d10561a741a9854d084a066442689370a6e273419788cf01b224ac31684a9076a148c0cb850a8e07))) (q (ReplayFast.packedGroup 6 0x17c40cb46478e5e1ada21fc74f10ae1f9c323806d087d25865b0852292a306f4260493f82de2a3454b42e987220ba206cc5f116da2d5c51f89e70016191434484691082326442c83db151a08cc42d8aed01b1102642c824d0ad50cd600988530812062c0a8831d12fe01bc19a458d826606ba2c3c5870b1a24fa059c9e513c6152429680b3087d21b65dd886c929b033c031835a83c70bcc0f18a3690db21b42f38bc68fb32eec2f488448bcf1d243ec85e691e7294c479494b96da17c453b464b96da17dc32549478ebe2204446494594be2be2446cb6316ea27b235cc5f114ed162e01d86b8813b12342c54099911a09fc04e80991181192e39f85f08be717cc325493f9442051242ec4a106260ce23f1c3f7036a0512162cc9918921f8c02e8c32850b217451e888500ca0b1414245fb8bf6169249ecc5b18ba1ac44e489318f7625ba3b1c5c10ec524be516891d99322472492c3190ec11fae502868a8fab294c3bc43858fd61f541c2492395a60d3a41fc83f155923be3d687ab12dd06fe50788ee834706fc0d14921935a22d2488c3210eca0e62480c89d115e0842113c96f0a2101664408226806b281401a400f80b2003a47dc23316c123e624080d7025d23ce3bc8afa91df12d419c48ed866e230a43aca5b10e923ae0b1818d11ad20fe4a98ad088b31bec41f895308b1239e25e80ae8e0b11642e2832e88b32b4422c41e7869e1c140f348d595ca179a229c8570c1e114a364c5a307f223ca22ccaa5155a1b2422c45e58bee1792455cb611155051e5e78bd1015a0b1c15f8146825703541dc812a919b100c184878891571cec45546c9951a1d7a2d8cba70b61104642b88110d920aa43498410900f155c403428990b2100c18c8788837306e41f88288917b213c074888b0c2922e64198ace90e31cd43ed88c48c2f22f461e45e58e7e27042f245ed8a4202cc425405b8276011402d43eb87fa0fac1ef45b787f2202435a453390e214ca0d1c1a30cf104160c785ed02d504060f8810102090ea61f883a886b70d5c45c835a85ab1cdc16a872884a70fe430b41c1866a094c0e0458b8b6e162c2da48cb98b61eec62e48ab8e7e17943ecc8ab16e91a2e09983348cfb1cd43ec45d38d161a1433e4535878604ba195c5350ba6294c195412b8256213a461ca8d11862142463c0c3041e0442461c8d90cbe1714552875e8da322dc1ed885706421b4245eca2501b62f62451c84d13a62754396487592a629ba437c9530ebd0ace3f388fa855f221415782b310b9195e086865711f11bfe37f8516907f19142e7483d86561d7a401c60f0e5e19f23d0c85109562044421477d9376228a3aac46f0e6a19da1cfc39f0ba6294c3bc47538f422b42259c813096510de00586450d12092c21b40218b8200821e2c6fb078917965c885e48bcf2e442f34619972218623a4cb8f0bcd09864dc82608e7726e45bd46cd930a098222ccac508b1197e5628aba888f111c54d440f881e2a6a322c40f1539002e207800a8c03271c3a945d5938e1d522a6c9c7153114d65258748877f292c401439f877e1d221c6c6010671086e3be854c802b005410d430781d221ba082c3070719038e071810484bb011c2ea41f98cae07e20d7c503035d07be0f7825c83cf1cec29a405380a6214a0afc7f1161104d6273839e8267079c09940e782be04d205ec0e70179029e053884a8953244442643d5897612a2171c3d5109505f6171817c8c57191431544fd89fa214a326c5571525189e32686cd0c4d12ce34484b2886f2bb421b44b3896610da231c65f08c51bee1df880288c711fc23140ed863203b2125c8531546171437d40eb849603aa3d2c11d0a510bee17d83ce8adb1c2c42940bd81a602f20d0c56d03411c0e5b68b7513d914c64f2853113c514d634f85350eb50bae42582eb0149162e427818f01ae1c0a241c46d0ced06860d08482836f0a9c0db43018602162a029c84f0316054407e8052848708f412185ba87ef09341fb46ab88061aaa380c8eb10b11a4645e8690895312a42e0870109ad1e864a9884e8dab191c36a862a8e2b0b9447746f990960f540d1845a806b0cd401a88748daf1d7436846b3903e1be21c2c7ab07091a6e3f389248c5f1e843d2869a8c2f20241ee45f385820aec42e45058e9e17ca280c3190c2d0f56465850080a7213c42983b100a50a0e1ea83cb050504ae095812889ef190419a81f500621aca259c85b15d912b63ed86050c5d105e4ec8a40873f1b5c2594331802e004442c831d095902b648082c280a7213c28284f7015a014a0bec17d082e0e7c51d4261907a20fc4558b788467274c1df823315b20982195ca4b0e2900862df86db0041045e1958331022d0af603282bd05be0a1a3e1c4d100432ad4495401d804200741fb47af90ae182c3d785a28c7718ec351846b0f85188e5678623157522fe52d8a6e8f23188c22c45a38b46215a130c851151a09840a887909163024c43e479d82a21c2a3a1c8bf10ad18762378a3080270ee400943e590b2100c18483e4844f1d0c11346018c3a180452642d38e620b4a3bfc79d0a9e0aa237dcab1158d1ad642c8403049a0f7a318c859049a10d22a6c8510c161dfc35a452396da17c457842278c62089a02ec859049a01721f3c85902a21f82152c4eb0d7e28aa14fc2f1054a0a7a1a6c58d07cd) (q (ReplayFast.packedGroup 6 0x213421282210ae6112c4ce84bd136a00b425a8287055627dc14689a51266008c01381430946059430a423d9392204a110c42506a6226c02e88570aae1f742db87770cb2033412684030f1222b4045865102a2214c426817b146608663a787dd0aae054442981530e4e1c6c0938219047a1344241834e84330544429815311c60ce425e81a51071049e2e085fa81a303a444d805d10ae0334126840304321c0449b80d10f9a21343b98769133a054442984c30116194416c87dd049a054c2748693143e00b405c847b02f628cc4ab895f095221ac57785c881a30934201889b04321c040e580e900ba215c2db8789019a155c43981a703f6049c2ba80d0843320cc04580e902f2093444d84030f120fbc02e88570b6e033416c87dd0aae0d4c10c835310ae0544429884d09861d3c32881530d26287c4a742198eee049c0fd82d112aa0bd414b875706b107a6395876e824f215c3b9815110a6213426185b705b21f742ab824d02a6100c2278777037a03442b9844b133a06fc016828705560a444fb835881a3215c2ab87dd0eee19640a88853109a130c3a7808b0ca2054c3e987270e3605ec519850d09fa15fc341803d0e4e20cc0a88853109a130c0458a3309521dcc0a984bf130a149c05440cd85b2022c44d805d049a055c0aa81e905ba033419083cb063a221c43b89d9006626445038221024e049414587231066226c02e8857101e20340ab8155019a0c740f489d9110e00cc5038481049a0b641e5887701162644575817904320c643ee832114a631b45d38151151a274c37d840f0496214c2e28aa30d122b3c5768487057e174416e82f512aa21343a78b6d186617a4624836d049a0f2c43b83190642196c42b87dd0aae0544429889b109a1dcc14b828f10fa0a0c0de81b50426019c3c2833f07421ff43ab80cf089603441ad436d977621141108127024a047c53288bf0c46192c496847710be180411f80f90e82319432e849117862ebc44688810ebe05f44d784ed039e0d6c3ab836d0b460cfc0de836f116113b632d87c704b90a2e42b87dd0aae28743bb81bd110613b4145835a935f1f74529865b13a61f4c36c87f30e4e293c4e6872d132a26fa110c83311362082068c1f70fa5033641981551136055c045824d05ba0bd416c81e912aa017442b87dd0aae100c4b4878907d61c042db89d907de00cc0bc8a0710c626bc066875701a2088428949af93162082110c1bd0441269e27d84990c9b31b43a0462d86420c2432688568b670e9c316455f93360e9c225862c89b3214c2ae83c102a613620fec85309d62674519855f0b65052661e88370efa319c0a441b984b206b40dc81fd10f926362f585ef10c9122e42b876709151b8e371849891bf07d446f44f589ba1cd428884f50b11253e273802d133226c22cfc15110a6130c0a9815908ba1384278834f0b3e1ff41c6491d9866253a483c857186a158448e483982a6056427089068293052424c459195461f543af44e989d2245a221c5910b1e2a14225847f08850bb626e82ec8933126441c4989950a24024c2c4c30ea2022c3938175146615a40d283390d26039c1a749678fe21d7417b841f141520061fc8a2881632bac05888008e8f00cc11b85148a63274c298872d137e13743a349618c66028a050c0a1015613742908a82897f128c25f45698ea213a423f85688ffb1b3c4da462d933a18b216ec2dd0ff924be06b81f706b91ff60f482d081ef03dc0aa8a0a8e931d242f84565870617c2160cc490aca19744338601047e03e43a08c6518ce316c62e8959189e0de416041c198922bac19f82c310be0704248860117c6197411f86170ff9248623b849112390b0661e80db091d0aee15d82c110c5233642f88228c2f31246328c6718b631744ac8c4f06f2185a2a8cc350aa121865d786678cce03e20a3c953117d05060a380030281201e3008806907303e411f43c592a60f1227fc48109fd154661e8550904f21144968855125d208e300881398ca201e3fe823e8fff285c07c47fd8e8203e232ac92d0caa03e22a8cc3510ae1b244b3874101f208fc2a885610ec50b1e61e86c8857f2db442085f082832f3c5e882c3058e0afc0a0442997b210a2247cbd9091d1fee4118c628e271c4c430477d8e2631523b1c9ff10c11b264ff8c548017002c41346899026209a32bc00b0d11180664c87fa893332643ff40f999321ff2016c06709310046008800d01f21fc4522802c8a07140c41c45e58b421b222cdc92110ad003e0078858802f053c3be4015802e005219ac335109d13863b1885287d709341f544858bba201a095c8cd10b1044e2708112821f04ac42740e5821e195a071c0e501c51056195848485d3105417441e18656180209ac59b026903ae0f080ea82670034099454d8bca192a195c32b0a9921ae43584a8838307a40e043c5878a29ba449c893103517ce2e88846850b0a1451e85f291f72d5c4b045b1894a0f62291cc9910b231242d884af11f6148a4beca8d0e0d1f0e39a87c288271ac44658413100125e65078773067125d62a785a48d931b243bb40bd82aa02f24b9c05d10ad20e6075868a84ef09f413b872f0c1e25ca02bc057107125ce56a80a08c8f1f7c323462f855627da0c0c13903022be2310c53f0c5d10ee310869d08751ade35888cb088224f20cbcb5716da) (ReplayFast.packedGroup 6 0x214c0a984030d2611fc10c85c10b4a08344e64057899e13a4349805707720d7c3de89ad091a257202bc84d02a2214c42b865b09d21a4c25e877b0fba1b9c267874f0b6e155c0a9840302d2126c0ed89ad126e253c2124055909a054442984bd021a1d3c2db855702aa054c2018055141e076c12b85a51086177c2e185c10f3211f402b8641024e273449b85ef0f6e110202bc2e50b6e155c1268403051e072c02b893680ab21340a88853097a0b940aa8153080600b425a80550c8224dc31788a080ab21340a88853097a16dc2ab824d02a6100c14781cb126e06b41bc805482d3169450885c10db61f1435640d1909a1d3c32d88331136017442b80cd0ece1da44ce824d08061e241f785b70fba155c619815110a605540a98c490a2606f40bd80d1109a054442981531136017442b85b7019a155c3ee851302aa055c3f58027034d0346274860b0d2607a41dc81cd06be017c0b48a0f03b6086c0018941044a2ae432080d083d320ac3a7865b0fba155c0a8885302a6089c0ed85a504361b6c236856703d219da113c15110a612f430581bd0e9e196c3b38769133a09342f48ba70b8a2a340a98acf1332142401684b50f9e26fc1438c6d077e0aac1538a53081e085c1258aed032e274c1134169877221340a88853097a09340a98999005a0b44143816702d2139408380450487050c30a42278e5a0a0a0d3c74f0cb61d9c3b4899d0cda13a413286930f8a076c2b3821a80ab0b4425a86a90e9a01544fb40cd9066226c02e88570b6e155c3ee87770cb20fac12684030f1205444298153109a1d3c0d3884d0e9e226c02e88570b6e28742ab87dd0eee196412684030f120544429815502a603341238227078615cc225899f097a076c05c82570b4a19042ef85c30f3224dc23e81a50f6e0a5a113c89b00ba215c2db8a1d019a091c426840302a60544429824d0aae19643ee87770cb61d3c0aa8789048613ac320831b126e1f4c36c87bb03ee1fcc415860301ae238c146833903b6095c2d284d5044e1e62121c84d0806054c0a88853049a226c02e88570aae16dc3bb874f05ca05ec12184e7097a1b3c0ed828f0b4a210c0e589370b82015a121c2471136017442b85570b6e1ddc0bd815502ae1fac426874f0b6e155c0a9866909d20ce40cf80d7048607dc1d886ba8487054442981530806180c1aa8425039e00cc34c847d046d069e41588ad034e0f0c2b9844b133a12f40bd8127031e17ac2f78a33045a24dc3db87bb10ca0b7439581db0c2615f412b41a790ae155c456882b109a1d3c32d85b7143a06f43ee87770cb20fbc0a8885302aa054c201817b09d2069c2758641039624dc3db87bb05ba090c2ab815110a6054c201819f01ae28e41644243867212f40ed85a50f3219ac23e8296834f213432d84e910561d3c1f785b70fba155c126815110a6054c12180d7019e238c4ce833905a2076c12b85a50bae170c3cc882d0e2e069a121c8330b6e155c126815110a6054c20182c901fa27ec0bc817506e2064430689ab01260af414389f700ce249a093c853024e090c47b42dd8cb60d8c416872b09aa1c42168c4bd13321424016887f050d0b2632d88330b6e1f740a8885302ae226c0a984030fa607dc3f986030a520b244ec822d06e20e0430642c98fba155c3e986d903ee1dbc29485a90f76135214bc9cd0bde110202bc05713ed0a3e0a8885302ae054c426842513b200cc51981a5046d033644d805d004e0934201878907d60332146c47f043225bc4e64237842212342ee82370b49089e23e852b139908661a9845f0e0226b449b40cd82aa055c3f5884d0e9e196c42b85570fba16dc3bb8a1d07de054c20188ad0ce219a413284e7133a20b4225819f02f6035c066814b0f92291a066c84d073a0d8c3a785b70aae054442981571136100c3e986d903ee180c294842513b20dc43dd8747011a18341c084d4804f1c8c44d8157004e0c8402e88570fba221c1a9831d13b2022c06686510aae0544429884d051608640a888530fba022c32882d90aae054c22586050c36133c246817b044e1c6c25642198432215c4068157110e0d4c18e89d906420c64426874f1056022c328815110a6054c26f86d9105a1c9c38d828d0fba0544429815301ce05ec51981f312561344241428d851a12f4284894e851b0ce400b86050d020fea10cca1d0cb21ddc0bd860514660862145c1510e9e214c0a984bd0a12253a141ca8d02a22a8c3448acf16ae11a42f88b6d10821744423889b0cc6161c45f86230ebe23ec4408baf0f961abc3fa8920844f15f444a895e8443180461e823f189e03e4633874083e712dc11340278e46009a0d3c46d0c2503460ab842513b20d4c34980b98aae05444298153109a12f40ed817b0b4a28cc0d28798807f07cc4f540279136017404580cd05b2093420180e901a2009c01f884d1136017442b815110a61d3c328815306a61a4c25e8509129d00fe38081cb126e1f3442688570ece1da44ce874f0ca209340a8885302a6100c2748693097a142401684b5017205ec519895f007e06941be869a804f0344419808b01d205e4126889b08061e241f7805d10ae16dc1f587dd0aae113c3bb81bd004e072c49b81a706e20b244998248804f093444d84030f12017442b8557089e06f43ee85b70eee22b407483ef05b2022c0a8885302a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9342f485730aea0f0c2ab885302a624b45dd84c3141e040422581f9071a06ec3c0806702f616944218a3312c100ae516865d10ce180411f80f90e82319462d866315d60d0419e83770b820104015853502ca01dc25880a90bba16aa017c197108e2154017826d0f021814225899d01720a2a017c65b02aa0c74320831918da0c246198157110e0f5c52987dd1136312406884cf0dce05ec43a862311f62ebc3578a2d0cba219c300823f01f21d046328c5b13922a9c1a0833d06ee0dec01780410a6a01dc05441018986287c4a740e3849a0b9443b891912061f8a00ec0cd07ae009c5f1831918da0c2461983cb049a17a45d3805714a615cc2ba87dd0aae20cc0a88a8d01a2103c12588530b8a2a8c3448acf15da121c0ab81551136054c624884d18ba168c0de801d10fa0aac0a288bf0c4609842e880e30fd62d5c30288ab0896267442384bd10aa217c300823f01f21d04632865d145a24b45dd8a0f05fa039e01689ee81c73174619864b108e215442f8601047e03e43a08c650cba28b449686af17762ebc50788fb05ca179403389b512f1033641780cc80af054442981551136054c201884d00ae0404250881112c6038c19087670eca1da434985b306a626b41fa81a681c70404316815302a2214c080881112c6213425080570fba155c20180e3077207341af89df06d626b424585b281c7054c0a88853020220444b1884d09421f74201865b01ce20cc2ab805702020544429884d094220440bd874f0cb6054c4b187dd0806049c201836b0f06038c0868358824f122c09387bf0f6e1eec4d6847d0b66067c06b8159039e0d540a58168824f055c0aa889b02a6100c49b8641084a2764116835313160ce43b6819f1286035c09340e78c8e183c274846701ce0d64154817e834f24dc380417f839e1e3a0b4c1f7128505663ee85570d221a643f981d90d4e074c26a8582824f07dc294410d8d8a1c72080c10106421d9402a4101905e1f7402a8319113604040aa8157063a1a2c328882d1056015c4a182b713b219041e5802717c60174126855702a2214c0a9884d0e9e1a3c342875502f628cc08681bd04da1e0400e887d069a077410b82ab0cc62e9c4198151151a0344207824b10a617145518689159e2bb42438b570d9a1744636889b00ba30cc2f48c490d0a294c3aa88bf137e188c4558b61108e215442f8601047e03e43a08c650cba28b43578baf00b2049c3af410d8d0a1a3c3a782e70ba619e439b87190e5600f4051852f13990406419815700aa0c744ec81550c8205e402b87dd0632250c15b81f718da226c02e8c33110e0f2c0138be3049a17a45d38151151a0344207824b10a617145518689159e2bb42438c49109a0afc3a787f30ba220ac529810d0fba015418c882b12861fcc426874f0cb6015c15b8157063a055432088870796009c5f1824d0aae0544429815305ca00cc0bd8101037a09b43c0887d04fe08dc156806702c6058423e85a50b861dbc22086a70eb61c644e641019066226c02e8c330bd22e9c5678151151a0344207824b15da214c2e28aa30d12121c15f85d10632294c0ab831d13b221d4311864b108e215442681550c8228cc12683cb05ca21dc44380330e9e2db44a182b703ee0d4c636855702a631241738a4f0202316c42f8601047e03e43a08c650cba28b44968bbb09fa028403387fd03f2067c06b835b052221f40ac820b030e064c27f8a0682b3274c02e8c33049a17a45d38c49159e316c42f8601047e03e43a08c650cba28b449686af17762ebc0fc888d033e220406b835b038a0a441a6887d0ebe082c3968a07112226fa086c197108e21540bd822d1466064443a862311f62ebc3578a2d0cba219c300823f01f21d046328c5b046a232c1ba89ab10ee04040178aea82030d044fb888303e601044ad804b025d015e02b881102a2214c42684a10aae0acc349865b09d1038e184889b02a6100c49b842506a6040419c8943125e067a02bc82f049a1f742ab815110a6055c0aa889b109a017402a832106320f2c18e88870b46250c32089d9037a07dc43e8057008e1814305810d113605fc0b280e3048504365198169097a0564097824d111621f202bc24d00aa0f2c419889b00ba0c842d181bd003a21f41558145063231b40138be3186617a45d38c5d02a22a34068840f0496214c2e28aa30d122b3c5768487189204345d3883302a22a3402a83190642226c02e88570fba294c223824b10a617145518689159e2bb424382bf0ba2250c3f687f3109a2db412683cb0b4606f400e887d055605142ab8777101e203462e8157063a27640aa864118da009c5f18c330bd2054c62482e50bca019c0bd8a3313a61bec45f86230a9a211c42a885f0c0208fc07c874118ca1974516892d0d5e2eec5d784c3111a22043af85310ede015a086c2bf032e17445298847117e2154311885f11f604320acc15102a6213406b80cf02b213844f883f682d3093443e835302a60ce40cf80d7111604ba093c9d30e5904363008baf0cce08fa068c9d30df5015e26a83d880ab03343e6865b019a226c02e88570b6e1f742ab815110a6054c42680d10ef6015c068865b109a226c02e8857019a1d9c3b4899d049a100c3c4815702aa1fac0bd810d00aa1f14127410d909a1d3c32d889b00ba215c3b38769133a16dc2ab824d02a2) (q (ReplayFast.packedGroup 6 0x1060de860b091a00ae458880100ad00763bc89468023196c20f88330022062c0a88a0b01f603dc1fa80ff042a101c00e882f0fe21b42008c011105e0f92008c01d10a6004442688570eba155c40887dd091616843d587ad0942157c21084b7062e112c4cd899d0e9e00ac23f819b139a20ac292898c8067214c261881f09b100b617d88528057266c18b899d005500464178833049a00440a88215080e062c00e815112ce215c0a8841f116d0046417801080130ef4004401180220c640664011906600743f880cd064200b442b80fd083e0044505818f109a0102008c0cd06320074016885700220334190884d008200743f880cd064203f40ab83cb031e00ca020c8570fba1ebc0af85750fe220ac2ab874f10a620b44cd81230202123420c899d097a0692019c631008e0d22016c3090199009e429889f10ae12342fa83d900ce1792008c833003a043442b865b083e1fc4066832101fa21343a788530fba1ebc036848d024e2e9c2f88b6d1066034442985c51546002c567810d083e009c429801d021a215c3ee80cd06421ebc32d884d0e9e01b424688330fe203f409382e5003a1fc40868857019a0c8407e865b0fba155c126884d02ae0f2c0168387064a040c0438033002209740208669087e1e143cb80b8805b03340ab802d010e221a016c5e9174e20cc0688a8d081e092c42985c51546002c5678aed090e0afc2e880cd0796038c190810d10ae1f7452988bf0c46192c4238c33109a0074126865b0e9e01b41728153005a2f8c42a815f18da02cc3d7848d0fe203f431e8b6d01462eec4968a2d0ec6180411f80f90e8231943648c3d144e274c5e18baf111a22043af872d137e05ec2bd84dd14662b4c341402796ae11a442085d1019a17a4546840f04962bb40cb8847063203341e5815310ae196c426874f003a01b420f83210fba30cc4cd824d18da057c2ba802705b2215c3ee815f0aea1c8c016862b1509009e5f181431776130c4bc8a0f0c521acc15680268287294c31e85e9174e20cc068892d08ee28b43b18601047e03e43a08c650d9230f45138bc310ea2ebc31188fa824f282c0c783190247215c4158853105a1f742ab87f11336057c2ba81010886239c20c41018e9e215c3128605002e04043c240a382a6214c261817b146602ba016c8570fba057c2ba85570fe21c8c39380a30c5617d420c802d0bc9043618480cc82031c8408640cd905e03340a8841f038d0336417841f095e017442b87dd0aae00743ae884d10a60334416899b049a054c0aa81570806140c01f83df07f222b42278651105622744ce81bd0f561eb409180fd024e021c26086d7089612f40a185f508da0404057842d0bd626340ed88a90e8a1ca20a1c5c1093610b2093c82b0ca21f74429882d01ce17d4236855f020212f4069c85301a602ba091c82b0ca21f7442987ef0f261e544bb85f508da157c25e85b5020316f41b288a90ced00b625e802c81fb03f417b40cd883e00743f88853049a20cc426874f0cb6017442b875d0aae01b406684eb010e048c42988570fba1d742ab824d02a61094000840307be0fe43bb88eb0f561eb4080412387c60f6c09188ad0816063c22183ce819b20cc0938853003a017442b87dd0eba1ebc32d884d0e9e01b42468557049a054c20183df07f222b4474817b01ce03f4066412782f61e2a091c96701fa282a086c7ad0f5607cc1b941018cb61d3c3f8899b105620b42ff85a50b521354080849b041a1af2080c6a70d59039e429889f01a705ec51940cd8fba1d743f8885302be0bdc2258a3311cd02e60a982e510ae214c126884d0b82227c4bb8a33030a0f6403387150bca10943cd825d0205028e32d87270e4618ac25a83170896245a03bc1430d821392004c1910011012e48f89a6803b20cc00e841f00960c7c18e864102f61e2a02bc09313560a1a02ac65d0ec631944d3404b905e00741268403083e0f6a017c93706ba034c320402b88fe0ffa014c15702aa163200ec82f003a215c44d805c803b0544429884d00ae15d400e83210eca1a4c2508054803b015c2b985750fba155c0a888530806213400e84a110220aa422583a70916181c09183091111009e273814f141e0bf401689f8803b0554066831d0c820f5c01383cb0612093402b8573078605444298153109a1d3c03b8ba71066054454680d1081e092c42985c515461a245678aed090e05540ab802b0fd62d5c36685d10ca203344438047039a0ee400e805707860c74320817907ae009c5f1831918da0c2461985e914a615d43ee884d0f02133c373817b146605d40c888750c4622ac4238855005e0dd41a08371043e26ac01485350096028a03bca1d0cb206f4302844b133a12f405c80e714f900be44d8c4918b60d6c42f80d70c02167c11f8bbb0ca900ae00e80cd07ae009c5f1883302aa0c7432083091866055c44385e9174e015c2b983c302a22a34068840f0496214c2e28aa30d122b3c5768487109a0afc32d874f0ba200bc5d38833159e054454680d1081e092c57688530b8a2a8c3448487057e174400e80cd07ae009c5f18155063a190418c8c6d061230cc0ab8887079609342f4805714a60f0c2ab889b02a63124172803310ee038c45f86230c96211c42a802b10662b3c0a88a8d01a2103c1258aed14a622fc311864b00660b94426874f0cb6) (ReplayFast.packedGroup 6 0x21543af88810ce62ebc3578a2d0cba219c00281f5098221ec3a781ab037a0cfc1bd80190346075c4e681d10cf100663e7859a800b2f8c5ab88530b8a2a8c62485e9174e2db43e585f10fea289c61e8c4f18ce1b8c63087fb12b21fe4002897d0fd226fc5dd82ed10e21bcc4bb4017802220cc074824d0806003c00c831d15ea0f2c0ab80f3031206445d38acf01a228fc4e9839f0c8a05ec3ce824b15da10dc5468a9702de09842e883e51866215c42985c5154631242f48953109a008c5ab8b611156211c00b816302c2061c078802b007e2f8c42a80c48057005c001818702c6004441980e9049a100c0078019063a1904213803101e6063c0bd879d10a621343a780df08fa1a8c2b380a90d3207dc29681cf129a11e42184017974e20cc56780d1002228fc4e9839f0c8a05ec3ce824b15da10dc2018a8d152e05bc13085d10bd209340078019063a03cc0c8818901d22bd41e5802316ae22ac4238b610c82109c018815702a6063c63683e51866215c42985c5154631244a9884d005600fc5f18855006e214c0c68193096e1384190874f01be02a405d843109521a3434784e709be1c8419d821d002d00de4e4885f0c0208fc07c874118ca197451686af175e19cc44087d50ebd00ae5d38833159e03440088a3f13a60e7c322817b0f3a092c576843708062a3454b816f04c217442f4824d001e006418e80f3032206240748af50796008c5ab88ab108e063c63683e51866215c42985c5154631244a988fb0be22ebc3578477005621345d38833159e03440088a3f13a60e7c322817b0f3a092c5768437151a2a5c0b782610ba217a45ab88ab108e0f9461988fb175e1abc23b8b6d10ae214c2e28aa31892254c0c681930a92037c4df845710de22043e587f514a61244383865d0582123c4338bbb0912165a015c9c910be180411f80f90e82319432e809b0921008e126817b01d205f42c58213072e22c200cc833095e055c0a983e510ae16dc5d38acf01a2004451f89d3073e19140bd879d04962bb421b8403151a2a5c0b782610ba230cc126800f10a617145518c490bd203a44a9884d003200fc1dc840d0fd62f8c02f835f16ae2d84455884710aa008c0b18161000a0312011cc3317c617a44238855073e2a5c0b78b5716c2035c1dc88570fb631b442985c5154631245d389530046063c43d8a53154e1de442f875f0c02220411f867310c1008e27089c90b3626b441387690ece2eec261845d0502123437a86f30de2207430582fd08561ccc1b2401998da2e9c4198acf01a2004451f89d3073e19140bd879d04962bb421b8a8d152e05bc13085d107ca30cc42b88530b8a2a8c62485e912a621345b6864b0be2211c0208b5711f62ebc35784770032058c0b0818710e203c44df8a530e0e1fdc1608491091e2eec32e8489016100665d38833159e03440088a3f13a60e7c322817b0f3a092c576843708062a3454b816f04c217442f4864b108e0f94619804111f62ebc357847716ae2134636874f095e054c35a83ef10ae0fac429824d01d2254c00c818f032206240b380e3096e138401b8833095e00445d38acf01a228fc4e9839f0c8a05ec3ce824b15da10dc2018a8d152e05bc13085d10c96010400c8167031206440c788fb175e21343a781530d6a0fbc1f583e51866215c5518853049a17a40748953096e170427080d70056211c357847718da17146248ba713a605ec51f8023009e217c300823f01f21d04632865d01361242015c4270002072c03f808107560484015854f023226741d1850d074a11fc10081bf049207fa01bc0d7006e064c0c6803103aa120407b8202806f109c501860304ea0eac306895517c6148c5538037009d038e1cf8a8d152e05bc47d8baf18da214c2e28c491392217c300823f01f21d04632865d09221fd43e585911101037e3a784dd0d05032e429837b0b82138425880d70b4a030c43c8121100903165ab8c6d14a61de43af88810ce62ebc3578a2d0cba219c300823f01f21d046338c4f187a289c3fa808910e226fa058c8670b2d026e3fa88f30f95013e25b819306f6063455380b1009e256c2bc401996ae1ad41f78c6d07ca30cc42b8403049a003c0bd80e9045a208449b8be30a46317411a8aa706ee0de400c813b006e0c1c08d83a301960312020cba710662b3c0688011147e274c1cf864502f61e741258aed086e100c5468a9702de09842e885e90c96211c5b685f7109a31b43a783e51866214c2e28aa3049a03a44a9803b0082058c0b08187000611f435180f10cf61a645298063039e1de4272829b0ebe22045b18703175e1abc23b80df174e2ebc27282e50be22db4257815708062a341f28c3310ae0934007817b0f3a2a8c42989d301d2254c567818f146608b44108087035a22845f180650136198c4df82c514ee1fd40e040df81ee0692020c4af02a620cc35a83ef07ca215c2db83eb08060934007801102f61e7442980e900820b9401d88570806093449b81ad12d2018c10785530222087c27280c30a0e06e414380670435010621280f30c8206440c480e303aa2644453811f043e037c43c8507072e030c02040f7886202ec4ad40e383220b94201824d02f603a4107820b0aa62b8c08e8121050a0af44b540cd83fa069205cc06d005a1c7a059c853103212dc09a85c106a20ce2051c8f51331))) (q (ReplayFast.packedGroup 6 0x3a40bc86390f1606440ab83cb0046006c1268183000e0c544588031064e0ca4088401b90ae1f6c3d788330022000c0bd878b000a1e7431c819101d205e41e5802302ae21344298a3302a6227c1e8874f003621343a7800502f6214c0748a33113e000c126834b110e00c44058225053201c42c080af0f8618cc054401b90a600cc313881f098603341a740178006107c00b8087010a221a00bcba716da17c44198acf01a2004451f89d3073e18e40c5843710821744322824b15da21340028853105a06440c780e902f21d3c03687f100060c8412685e902f61e2c0a982330796227c1e7864b004625b440f8815108e06541be8bbb0612215c61988e90fb617d42aa8ad3101e168c0de83f7029a0dfc636814317c60b6401382450c41001e24b824d075a0e5409e80c10056230405b83f7078e00f439b81bd0d4a0f32001c41f105e00bc2018009002205ec1dc81cd000600fc42b85b7000a1d7412680e9109a0f6c35a83eb02ce0fbc00d887b09ca26a40178005106600441dc81cd000600fc42b85b70eba03a43ed817b049a100c00483eb010a003c1ed81670d6a0fbc00d879d10a6021c38084eb09ca001c00288570eba0ee407480d70f3e04c409487750b4604f424082f105be06f405a801f0d85001e00b8139021207342728615090208a411580b503560a8c4478006802f093401781cd002205ec20180e90772000c01f8857000a1d742db800907d602141ed81670d6a0fbc00d87db11d630cc0458be3010e22cc426824d039a20cc008817b0f3a100c2728ba7159e034451f89d3073e19141258aed086e24fc13085d10bd2003c00b8b571156211c42a8b6107b6054c546870107d61ad400480050eba254c529804f18da11440fa84c10c7e06ac13a827905e20cfc151837b00a214ec43880a6809f2d5c42985c501e22a8c31e87790ebe01645d786af145a1d8c300823f01f21d0463286c9187a289c3fa8bc308ea2eec4df881f12ee21c2020c18f0a2d007e11183048037006c00f8137019e0d84031836706de01e404b8095037a001c02b403f880605ec074849707e202f401b864103620fda001c41f0806093400183ef105e1e22001c833005e05ec3c580050c72062c0a9803f109a063c44f88570b6e23a4001819101d205e40e683b90806093402089a909ca024c067836f06c10106419802f02f61e2c00286390316054c0aa803f109a063c44f88570b6e23a400180e90fb6214c416824d080615bc00b819102f207341dc804109ca0a6c06981a9125224541c288490ced01060018857003e033c1b087b306ce0dbc44e86050126153c14d899d034900fe41783e4806f033c1b48360805f107c002884d106600bc045874f00da021c008817b0f3a214c01b84eb0e9e021c201824d01d20fc41f281b70752028c0d88098806f215c619875d0b6e1f6c3d788eb11ae123401b88190b261b544bb80b30f4e1e8c0724037909a20cc008817b0f3a214c25b837b01e200143ae863d174e2db42f88acf01a228fc4e9839f086e21042e8864504962bb42e28aa317c6100c12685e912a61c0449f8a8d0c96211c42a8a530ef21d7c4408b630e062ebc3578a2d0ec600dc0e5817b01d200ec1728969035a083c103855300c2044418384e50186077c1bb81b8806f2d5c3e587f5144e30f43be8c650dc6318441b87f912fa1fa44df8bbb05da198425286eb09ad00be20f88330c72062c0c7800502f621343c58153113e1d3c036802f10a60f9440c87f1017100be42b875d0b6e1f6c46b4005883e0012015c497022e0fda002c65b000900663208426802f03a428180eb026602142134005905e20cc0bd879d10a6100c126884d07ca003c42b801705d20ec418c84fb05120fac2db815302ae24943ed8019000a11440e6800909ee10340fa83af06460e2c06b874f037a09d4138827909c20a6c01584eb034a1f3c2cd402b82f603a40bc863909ea218c09280a505e203241174005803220cc1f28857002e0934201800f09f6055c49287db02a60c641d8817b0f3a214c426874f000a09344198403001e05ec3ce885301d221340c6837b032612dc27080df01ae180c50987010c82221401880a911f2234a002c00518b631744ac89c90cc61ef43e184d108fa0aac0328771039e052c14d80d70a1a16ec49484eb0c6600aa002cba710662b3c0688011147e274c1cf864502f61e741258aed086e100c5468a9702de09842e885e9049a003c27d8157124a2d5c455884707ca30cc47d8baf0d5e11dc0a983190762215c42985c5154631240748953109a217c017808b02ce19045f18a530e12180c516877901ae19743af8881000900be5d38833159e03440088a3f13a60e7c322817b0f3a092c576843708062a3454b816f04c217442f4824d001e13ec0ab892516ae22ac42383e5186623ec5d786af08ee312442f831907d6214c2e280e912a605e431c8191005e0ec40fd82d90712255431f402f97c628b432e8c650dc631846278c3d144e1fd43e58591110100ae175867680332e9c4198acf01a2004451f89d3073e19140bd879d04962bb421b8403151a2a5c0b782610ba217a400b824d001e13ec0ab892516ae22ac4238b6107ca215c07487db02a60c642db83b11866214c2e28aa31892254c426818f11a228cc11688210e12294c04384eb005e180c5f1877901ae) (q (ReplayFast.packedGroup 6 0x1d7442584ab102220942718aa10e1a0bfa052c4f9147d027e4258851013e107c2dc833106420c7c2f1816d11b6206c45a890513461ee43da8a85132a119417140a3803e269a028c46b00a10286546885a813f0c2420e85b881372eec2f4825a81331cf442b88110c1e1f6c47f806d08aa224a04bc5e10ed5025650688da81271664425408d869e129429e408b910e1f82043c84b08de261c256849d0895021603d8a2d18920f7442f83f11866012a041c18f00ed02061a0804480ff1fd42b1407b8bd21aba03cc5e9108d0116022884e80db1cf43b387690672193c33240658a1e1e32022c13b008a04ba031c84b109a27544e989bd152e0f144274061909a1d34470401b987e1c4c00d405f98b6317446586b112b21ef44c6857880b700bc43740598e7a19243e084d1107611cc09f86090cde0d3c028c51b00a1015e28d8af680a311f424a404f90a603540c58405089900fe32887df0ea900f642584dd0bb6219201cc03900b500ee36985e9091d00ce20786568063212c39e84a70a32020a011c9bd109621344e98022805f26f4451884a805730f43be8019002e1804624823f0c7a1ffa014cc670dc5009e4468bae8047275423a401f98ca18f430b401d96da1ae200cc76310ce18f462440118a32131a001c003105e2162006c5f70ac9001e41788588007196c003883302f603a4001818b02ea021c04288868007107c00188330022001c006801d10ae1f6c39788fd06422044307817b01d21f94412821f152a030c56a811b11260dec442801f109a008c04380188047039c0a9842e803f0c7c18e81c50c8218e4090811d06b5007618480068033001c00c8085110d0066003883301d20c74213400d883e001c18f8011003e20cc0748003003a215c408803b000e0c840bd831d003208b4006811f140e231c211401f802203a4001801d10ae204401d8007064205ec4a2860e803b0c24003c41f0cb6001a00dc6010efa204a003c82f049a001c419801102f61e74429800301d2213400d801f10ae204430787db003a021c250872f09d619d456a8027105a16743ae874306f6209457c80c3110a04440e1802b0036007c0018833000e007439780270b3a004442b881102f603a430787db15aa1d743a180c3022206042e38675010e1e74429884d081610041fe802310ae20443ae88250f5a183c2e6885309421f6c0a98425113e25dc000879508a60674585863f105600a2011c02307c500ae3c480090e02037400082af08a626a40cc89cd105623ba014c3811319009e4268833000e006c00f801d0006215c30787db0e5e2b540428087102205ec3ce88530806073421a8359119e008e42b872f11fe1f6c401867509d6183c3a783630d0e132c20889cd0a4e119404f401d90ae1f6c001860f102220cc008817b0f3a214c074884d0c7210bc51981530e5e23fc56a801d10ae100c0e6840d06b2035c08e84e1023626b4283401f87e204aa00dc007106600440bd879d10a6000c51f89d3073e213400d808b010e0a945f1872f0e9e13ac1b1882b105a0f9442b88110c1e1f6c49d84110d3e11fc4e6801f0eba0c04412401f90ae23fc49e893b0d421f6c3078c33159e312420180d90e0231b449b87cf048224c4412401b87ca2134419817b0f3a214c0748a33085e054c42b800310221cbc003893b0d3a006c3ed840304ee1e2200ec89f0b39006e3a784dd0409005e4238a2710aa30f44338c4f18ce201a003c003106600440bd80e9109a1cbc00e80070e9e31b445d80170d96097c1318363011a109c08f8102802f20cc008817b01d200740038c6d13ea030c001879d002e0fe400d8087010a1f3c21180bf0666131403d8310803b09344198133000600440bd879d10a6213407484a10076008c0428027003a215c408860f0fb61d743a18b050186044410982b1045a1904212801e804f213400880e9000613ac0428133007605ec0098403086a073457381af07f20d640de821310ae154c08880c30a0e2a5410f86930f9a1182011c8330266004401d800302f603a431c842f084e00a41588857037a084c40887db15c60444090811d01861d0c355401f823a15c200ec0bf035d001e2f88833159e03440088a3f13a60e7c322817b0f3a092c5768437057e2db442985c51546000c4a9884d0bd209341f58a8d0e5e1d3c54b816f0bee0e0c35a83f907e2215c619860f0fb6001c04582a509d60d8c5f18bbb082220ac416847f139a1adc00e806d0eba134c55088250d3e0bba00ecb6d159e31244138a53003a1d22003c3f110ae09f413980e90e9e0b940be803b02f61e74429817904ee18e42178a330156028426e852103220f24288800700e2031c14e401b87f22134419801101d21d3c01d817b0f3a214c00181790c7210bc519819102a6006c3f8806d113e1c7c55085bf0c860e6c46080c3027a169417089388037004441980e9085e0f240ab815502a605ec426879d10a628cc31c83f90e9e000c250803b0196006c42b860f0fb6007c349835308fe109c49b88cf09a21f1434a401f90ae1f6c001860f002200ec0bd80e9160a108c090811f023a030c3018111041e281a00dc03b02f603a41cd88c112ca0cb43d2401788061e22001c65b0005001e51e8863072e0452002cc6d1045000e417841f000600140438085110d0016419801102f6005c0018321000a) (ReplayFast.packedGroup 6 0x19743648c49187a207c1e0802300fd007e00c8601047e03e43a08c65003e256401187f480030004417805c80032144426884b09ba226401b800b016605444298a1f12160954427882f02ae215c3ed83b90002242c12a884f01d20544429815502ae059c04882cb0bc6215c3ed884d0e9a137450f86510e6a130c42783b9110e25ec0e481ab10f61c240de81b3067e1b1c37b837b09021bfc34988930a3a27342f785a3101e203415a400180861094443800112f606f437b8693067210cc21a40438fb6214442584dd1132214c50f86510e6a002c0a98353008e26042c482e3095a17f433b8339013a1984246881d102e24142ad880f0f020b6c2a3403780ee31b45d38acf16ae0efc00580b3151a00cc234885102a2103c1258aed0d9a17444278a53028e188c4558b6110a6171455180ab110219cc01b802b17c62144426884b09ba226401b83e505e6213c0748037174e2d5c059800b077e294c0a3862316c221440a888530b8a2b3c5518a8d109a09340198469081e092c57686cd0ba222ac03c873b02ae01dc63681531096215c61987db08060ee40e68933134220c44db82ad00e201cc0468075139201ac0228069189215bc3d788e90bea0d3c46e85e506fa160416b8082805702d403c8ba7175e026c2498bbb178617a4414802b07ca30ca015c02b0aa100de059884d10a2212c26e8899109e03a40058093039a0ee432d83d707a609340a8885302aa055c0a9890b134220c44db82ad054e01c4089830d011a02040448037084a178c021408190ae1f6c40488e50101008e426885116ae212c01180b7147e177400840b78fb62312024c8570fb621440058153131e0122059c82f10b1022612c830a80ef02cc005815502ae226c03b830f11be213a03bc0b300ee0c64425800b02ae055442b87db016e21440a88853143e196c349884d1096002c0ab8155016e21440a88853143e215c0a984dd1132130c05c881f0c6e1ebc04440b990a6130c42b85010b6e035c4828081094a170428c89770de2135a04ec85310a2002c0a9884b09ba2264261809c811312341a84077816601dc005815702aa226c18788df109d01de05980b90016226c42783b3011220bc07a8857049a212c39a815502ae07d40a8885310a2054c18c8403039a26cc1f585b7109a0e44459890509ba226400b8661069e123417184a5076a227c23885a5030a063c061870900ee046c31a82a08173214400580b302a20efc546840f0496213c52981470f222d5c5d388330c4622ac05a8c330bd22eec019861f0d9a1744422847716c22b3c4a983b3105e03d442b88530b8a2a8c44d81531096312418c85b7109a02ac48284dd1132005c4408a3f0ce6008c5d787f50dd21fa432e848f10ce30f46278c670dc602c463040b786a6254437b40b5977617a449640b3905e2162058c84d18b631744ac8aa70f7a037c0c7887a815f26f4425884d13a627542ea40ab94a6016c42740a58ac22472051c9531079027e3f386050dc9002e005882f10b1005e42584dd11321cd4328801680af015c4264095839a0ee41ab40118022212a024c8570fb6236c0708049069e193c2a788ae811b129428c890e801720cc417800a80231294008408190ae22d41a7860b0525002e20f8081001502260c8853681030c642574017909611bc2ee861d0119002e005841f061212ba005c84f10a2107c42b884b0e6a213426e824d04a6226400b80e900160254474400b951a018c56780a3159e212c4288649109a13741268a8d00c6005c04f82d3174e03a44a988990be21714529802f066e230c044841f095e30cc5f18b57077e2a340198469081e018c36f8aed0d9a17444a98a53005e0cdc46188ab00f221545b0885710a22a8c005805b16da22041dc8673175e021462d8081154d028e4298aa501122ab432f8a5300b5025604a8060811330cc04f8be3109621443248acf16ae0efc20f8735109a13741268a8d006611a420780630dbe2bb4366801705a62e9c2e888ab00f2215442b825311321d4438580a3030a23ec46d8baf13920212022c84b109a27544e98bbb16ae26f4529805b110219cc436847710be180411f80f90e82319432e809b0dd22ebc04480a5174d005e4288017083e1fc4425884d09ba1cd44cb82670e9e0f7420183f9116e1f5c47480ef11b606140b9818f132615b44274017909e2b3c5ab83bf083e100c42588510c92213413388b7151a00cc234840f00c61b7c57686cd0e6a137404f850501522e9c2e88be30bd230cc42b84af1892265c5dd8c6d12a603a400b870b030a236c52989c9005e209c47688aa802f2e9c619885717762d5c0b788ab002e209c47d8c5b154e0ee41a080448153215c3ed8735145e183c2328410813f107c201884b0c92213413388b710ae1f6c26e84af063e0f741fc83310e6a20b441585e3109e21444cb841f01d2290404f88528147107c3f0830910ae1f6c4268321080a214442580e903161c2c06a8541030a236c087897f00921204045898f009a16bc4b8400b98662f8c55183bf10a617140058469081e092c57686cd0ba2286439f807910aa018c0b78b6116ea2b945d7807b145a028c543888114a6016a051cc3310ae1fd403f8c3d0efa006405140998d7e026200bc92d145a30cc4228855174e215c5d78829178630f43be80170032312452189a6814f)))) (q (q (ReplayFast.packedGroup 6 0x316c62e87bd12b22134261875100ae079c02f4019909e0ee443480410e11005e1e2884e801b2db4006400b951a17e2000c83300021924428800b00460544429801702c600640a9801b103e1fc4016884c8037002c011882f113625cc00d8be3105e00cc0108c328067312400b895916ae00045b68acf10a2002c0118151077e2a34207824b15da28644278a53028e188c47d8b610bce212c0a9885314b22e9c5d7807b0be200cc2348841070601e4516849310be24141fc889b0cba319424c874118da0c6435a401b803620bc1f240218016008c44d805c8037005c00c800b004605444298857006200042f88b6d159e2d5c1df800b00462a340198469108221440a8840f04962bb450c8383109e294c0a3862311f62d842f380191096215c03c8c3302a6214c00b8a59174e2ebc03d8477120a256441785c51546226c624885f0036002c01181511096215c0a98853002e24141fc8255105e226c144401b98da180411f80f90e82319432e8a1f004228fc00d88810f961fd42f484908063157440f87b10fe21d743d44021901a203c01f809f089620b424285850a7d005e00b882f07c9005e42b80190016008c0a8885310a2054c42586490fb6005c40888c90f820ed427983d4802f00c46368001159e0efc0058023151a21440a8840f04962bb45d3819710a61714551884d13a6018c055884f14a605bc440895311f61f2c5d787f500f600042f88b6d159e2d5c4de83bf0016008c546803308d221044288151081e092c5768a19070600644258857174e065c03c8c3308ee214c26189d5105e19242e28aa31136054c4388017004220b40468a3f0bb217842a287070d420d141604037894a0eea018c85710a2212c00581530002008c0a88853004217842ec8019109e21c425d81930c921cd431d874b109a1374416808d0972151424086a10fda1a5c37683b1013900863ed86490e6a21c401085b080532bf42b088cc8037213c52980a2803300044178bbb0be22db45678b57137a0efc0058023151a00cc234884110a20544207824b15da28641c188530b8a2a8c44d8153109621344e9806313aa05bc5b088fb0fb221b40148c6d003213e401b8a3f186a02bc23b88810f962ec43748bc30aa2213c4a9803a803300a4000801916ae2db456788510016008c0a883bf151a103c1258aed1432018c0b78b6111f621b42f8803308d221041c187d913a621344178bbb11362e9c2f48baf1786026c427849312a600c4425873518da00043f889d5105e2eec428800b0046054442985c515462a3444d8acf0be22db45ab89bd0c7a2adc0438a3f14a61224214801a8063017442b402980022144005802302a2214c42680291096054c01b885700321fc4324882d109e20ac3a785ff006100ee529803a8063212c26e802304ce0e3c42884ab0e7a03d4417800b02aa055c44d8153051214cc1fc85050b4a169c3e880c3030a136c01880590a960aa2014c00b004620bc44d802900ba215a014c0190eba1f6c31e88510016008c417889b063201742db88eb16ae00045b68acf10a2002c0118151137a0efc546840f04962bb450c806302de2d8447d886d174e2ebc04d85f1006611a442083830fb2124c619876317762f0c2f4884b109a27544e9882f10a61714551889b109e005c5298953147e122401d814880332d5c0008b6d159e2144005802302a20efc546840f04962bb450c806302de2d8447d886d0be200cc234884107061f64426882f1776214c2e28aa31136054c4258c49003231b401484f9147e02bc44087cb0dd2124c01b8906805300646368c4916ae00045b68acf10a2002c0118151077e2a34207824b15da2864031816f16c223ec43685f1006611a442083830fb220bc44d8ba700ba17a45d788571866026c23b865d10ce1804014823f12b21ffa01bc811006d00660058023109a006418c8403109620bc44d826707be0fe4021800b02a6008c0a888531096213424f84dd0e7a20bc44d885100da24143c6893b00ca10244128049096e02342f782f91305010e2b58856806f1cf44268649120a28bc3c6893b03261d6425b808d0e1a1a842f084ef0af21c3c4c6401980460c642018c4916ae00045b68acf10a2002c0a883bf151a103c1258aed1432018c0b78b6111f621b42f8803308d221041c187d9105e214c44d815310962e9c20485e90d6a2ebc42b8c3307f2026c48284770cba0064014cbbb00022144005802302a22b3c546806302de23ec5d78bc3109621344ea89d3105e214c2e28aa3113617c45b68b57137a005c51f884f14a6254c2448429187e20dc3fd8028804720bc42c401f896e0232000c0010016054441788588003000441783e480032144429884b000212ac39e800b02a6215c408860f0fb627744528023003e214a011c5890ca21bdc054824d09c60ab42ca87590b82082427785a508721ca42a786a90f1e100c377401f9096214400089dd10ae1c8c00f84e3055a100c4d0401f8ca2287c04c40018002002c44d882f10b1000641980370002212c42680770e6a002c059815110a62e9c6368acf151a294c55180ab16ae213c1df81470c462d8442885c5110219cc5d7882f12a62f8c26e840f04962bb4455807b145a00cc23486cd0ba201e4249805d10a2214c2e28aa310ae30cc00f8c3310ae214c42684c310a21714551800b02a6) (q (ReplayFast.packedGroup 6 0x1ec516849300ba0f94619400980420934010805b07ba0fc4619803317c626f41df884b109a27544e980170c8a28fc01f865708ae2144427895314a610543828487151a07bc1308001001a13741dc8005098603a43a6801900720fb45d3823904a620cc56781a100921cfc2f988550b8a05f462484030012244402f885f008e08fc07c804b0cba28b43578ac900b22a8c44c87db0e1603540c280950022166a030c3e510ad017603d8a2d001a213c1dc80e9000a21343a68001004205f4261805b189219744338047047e03e4025810700bd00ce0108001001a016c4278013940a004c2bb400580b60174619884b000200340318021140a213c009857717c617a45dd88570f422e9c54689bd077e21344ea89d3002e19144288833159e12cc0508aed0b8a00a446c82610f0e21541dc80610472312403280e9154602ac44080490e7e02d43a78a2d000900b642884a5005a054c019400580ae1974058800480c7016c0108a8d137a0efc425884d13aa274c00b8645000200344288833159e12cc2e28a3f007e078419788d904c2018c5f1805d1866215c03085e9177608e4624884f14a60ee44a980e903420124022885500ca2a8c02c88d5016a28b432e8867008e08fc07c804b113202c2032c403109e00241dc81cd049a05442ac84cd053e28f2031c021049a100c000800d140a016c0f1857701220c7c3804061909a1374425400590ce001202ac0490e7e24b45168493159a2b245e18a2715fa219c0238055047d017e42783b91096213426e8c5b18ba25643de86610a22116c0c785ef0bd6120443d812d154e04e437c8739082500e6427884d01b60b0c0b1887b0072063c2f6851080b7107c0104039857202b4118803880ab03e402580a500a9003602d8021001a0c64257815702aa008418c80010ec2213a02dc0210836003202cc1ef03422d8c224405598ce1932025cc650c9901265b1873a808f31b4300404587062112021c6191089010630c8846807f0cac36f403d95ca2ec200eca91003900ee0458858806f005c22c402d806e2142015c05b109d0036417800c8053005c529872d0ea600ec42740158bc6221c00a401b890e0afa006c00d07ca215a006c84b109a13743a780570036054c0108c6d113605445518b6d137a0efc4e989d5002e1914529872d0ea61b7c3c88aad10a21714546884f00b611142fb8657090e0afc006802900562e9c3258833159e22044468baf00f601e44a9884b109a13743a78057105a00b44198acf00562e9c4288a1f0b8a2a3432d8c6d13aa274c62489bd0bd20f94619847710be180411f80f90e82319432e84910fea007451f84630fba17742ab8693105625e450489010ae6147c40686d9007900b6428884d0d6227244c9801f006e17ac2f085448057214435f881114b213242e5801f139500a64de89d3109621344ea801714a61cb43a98aad10a21714546884f00b611145b68bbb106617a41f28845159e30cc4408b63111a21b44a9847716da26f44e9884b109a275400b8a530e5a1d4c55688510b8a2a34427805b088a20cc5678881111a17a45dd84dd0e9e015c624802910a21714546884b109a13743a7805713aa274c62489bd0e621e8451f894b0dd219744338601047e03e43a08c650d6227244c988db003e17ac2f7809680532e9c5d7809b0052197451f88670bba180401b823c803700841268021007e0f741f8885104a6213c01580e900822134416884b09ba1d3c02b865b0002100c488801b147e118c3ee8843105617742ab8a1d0cb21ddc03384a5037a0d3c49a87b50f72163c4ca8a0f139a2a0c16a8481031e22f4143401b8bd2008401f83dd07e230cc4de83bf13a6212c42689d5002e1914529872d0ea61b7c32b884f12a6214454683370e0a121c15f802b01d201045d385d10b8a20cc56788d90c9601e426e8b6d034222345d7807b08ee006c5b689bd13a6212c42689d5002e294c3968753066e2b3c46c81a1111a2ebc42780210806003c19884dd0e9e015c62486fd0bc62a8c082801d00c21fd44e4802c80372f8c415808500350106426884b09ba196c01082d310660f84255881104aa0f7413d8041059e023c04888871405010650f816b02da15a4308403f883e0082015c5e9137a0efc4e9884b109a275400b864514a61cb43a986df10a2213c4198acf15da31b432d84dd0e9e171401f8041174e00842018a8d049a003c129891106620f741f2805712a603a419b88d90c9602d40158a3f08c61f742ee85570cb21ddc1088a85115900ae4de83bf13a6212c42689d5002e1914529872d0ea61b7c4278833159e2bb45d3833711b2192c5dd8657090e0afc2e8884516da008462481a1111a2ebc015802917c61bf4551404180422a344de83bf13a6212c42689d5002e1914529872d0ea61b7c32b884f10662b3c5768487057e0f9461985e9049a2eec2e284dd0e9e015c5b68c490e621e8451f895301d206843298b63111a17dc006874910da211423b804116da26f45298acf13a6212c42689d50ca60684446884f0042100c00783311892178c37e816d1546236c00e89c90dd20152020cbe30e4a209c36e801f139100fe20f80208077254c19b402994a62eec4198bc3159e124400e84930fd2123c57e802910ce30cc110403384a61452016c85f0922012a011c46b0cfd008641788588037) (ReplayFast.packedGroup 5 0x16b2005c82f07ca26f41df89d3109621344ea80170c8a195c0028019109e13743a78057105e02845678aed0036254c074865b16da17a45dd882d0b8a215c619863d10561c6c39180270a822a34551890911b217dc0178a3f015e2204566800d008602d423b8a53003a002c5e1809b0ec6011c00980f900960b1c24787e9174e029a017c84b0a1200143ae87f10bba1b5c22588db0af6186c491402b800a212c2558313102221745428974804f213c41780150001009600f834e802b0244047824d0806003c00a4023800a212c5698051069d0086002884b0e7a1b7400f843b09a2008c1a74019905e214c0038151106a00641f885588033213442584dd109e001c429882f106a1e740c2815100320fe42ac401990961cd400288991219004e41a823e80132db401340058042002418c800500a5004620e82cd0122023c44383da801b23542f8400b807a17c2004c00510a6008441781510022213401080050016213c4288833066a26f41df884b13aa274c00b86450cae173c529802f006e006c4298151031601bc567882f154a002406a84051892003420f84af0662221c20b89d906a60094094833d151a316c2f8802b0cbe2db42fb841f095e0c246198be30cb62eec12685e907e6011442a885f008e08fc07c804b0cba28b405a864b174e1c943bf401190ae0c2429c400d883a0032005c021083e00840028853109e20bc00588330019002e419882f000a214c426884b07da0f9c5d38be3137a0efc4ea89d3002e191432b85cf109e294c01780370016006c5b6802102a2062c0ad80d5080a05740278aa5001231240008acf151a00ac32f817d01d2254c0b881770e16192c026803b004a04a430a834707560edc19e8885021605042f881b5057628fc2f981df060608ec02a807d052a0f72006c151001a09ac13482cd082d00360c58151080a0f6c007831d0bc605c2005c021000a0cd2004c017107d001641780050002016c00680210632079442740058022213442580050016213c004800d01d2214450f800100422814009815302ae0554212803506a610f40b38693112e035c27883a7141e19f2009c00b109a016c002884b0042004c1f883dd04a20fa439a40138042093402d884d0012212c26e885104a60f742ab87dd0bba00842018911113222b4231898880230f9442b400b909e003402d800100260082004c061137a0efc425884d13aa274c00b8645147e00fc32b845710a2213c4a98a53082a1c142438a8d03de0984000800d09ba0ee400284c301d21d3400c80390b8a00cc1f68ba717c608e4010800902a2055c0aa8aa3006a002c45c81670092016439f80411592))) (q (ReplayFast.packedGroup 4 0x21444198005105e0f92002c0190012212c0028857000e2134478874d09ba015c018800510ae1d74425867d0fb61bac3d78024800f23c441a80090032215c4178001000e1c6c391800b105e21343a68005000e212c26e8001109e246c314805700621acc137834f0d06236c0c7801512250026004882f10b1002641a8009105e0f92004c857000a00242ab875d0fba212c2ee884d00320934016815f0f5e15ec011400b880628140f1857702aa0042004ca3f049a26f41df89d3109621344ea80170c8a20bc0508657159e2bb424380190012215c427895314a6194c130865b000a1d7431e8c33000208e42f48bbb0b8a01945028403001e2a8c2bb8343151a2f8c0248059008a235442a80b5145a1d8c023801301f2012c1638a2717862b245d388110e4a1f6c4a480208013002441783e48013001442b800b1096213400c874f0cb61fc44278b6d049a26f41df89d313aa005c3228657105a17145678953105e0284576801b105617fc5298a8d005223642fb8009147e177436b85570af62b4c016850a8013212c42689d513a626f45678653000a215c3ae863d18662f8c26e80190e9e015c32d87f116da17a45dd8a8d03422b340068043016a21545168763008e004c07c804b058e289c5e18009174e2044392802b0dba1b84072801f0a86) (q (ReplayFast.packedGroup 1 0x213a000c001105e2162000c403000a001c1c380050836000400381eb03e210941cc8001000a07b4425884d0b31001e427800500020e4c20d80ec800b) (ReplayFast.packedGroup 0 0x42880010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000800a00000004000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000800a00000004000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000800a00000004000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 205, 207, 219, 235, 251] 0x80008000800a00000004000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
