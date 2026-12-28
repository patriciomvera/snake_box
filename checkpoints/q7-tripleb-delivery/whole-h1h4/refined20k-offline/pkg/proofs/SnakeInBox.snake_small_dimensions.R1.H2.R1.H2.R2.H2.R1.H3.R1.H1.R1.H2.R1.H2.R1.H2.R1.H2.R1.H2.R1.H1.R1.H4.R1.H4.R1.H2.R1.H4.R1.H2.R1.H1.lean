import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x87)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x15224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x107607262))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xba16c2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1622bc568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de33c5788f)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc53837) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5789f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec5583b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x15629c51883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1aa33462845) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c631461883) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x20220438841) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1131a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5789f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2cc51833) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346288d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x18620c21803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c4f897)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3783f) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2cc53837) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0x104177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1be35c678c7)) (.fork (leaf 0x10f1c5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45688d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c634c61883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x14624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d45689d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc59833) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba3544e895)) (.fork (leaf 0x2023045c8a1) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x1722a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca35462845) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a632c61883) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x14622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb1d5c2b6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x6b056)) (.fork (leaf 0x1822e45b899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x13623445883) (leaf 0x124818))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc33837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce38c63867)) (.fork (leaf 0x14e29451883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354648c5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14227c4e89b)) (.fork (leaf 0x19631461883) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f871) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f478881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22e454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x111197) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744d895) (leaf 0x130830))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ea2d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1942a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2c45682d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b23544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62d459893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1de39c578a7)) (.fork (leaf 0x19a324628c3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x18628c41803) (leaf 0x123816))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x85)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a804)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104159) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x19224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8af) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c61853)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2d44e895)) (.fork (leaf 0x2023045c8b1) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc59897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x1622a452889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7506a)) (.fork (leaf 0x1722dc54839) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f1b3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c63867)) (.fork (leaf 0x16629c51883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca33462845) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45588d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c631c61883) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x131832))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb155b2b4)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x18e31461883) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1422744a81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a2644a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x110197) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c457891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021e43b869) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d44a835) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1de39c678c7)) (.fork (leaf 0x19e324638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1d42a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2cc51833) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x18624c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xb355f2bc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd219c32863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21dc33837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c71867)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da39452865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3545a895)) (.fork (leaf 0x202304588a1) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea19431845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3746d85b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea1941a825)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3883906a0c818a30842044) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 98 [97, 100, 106, 114, 66, 34] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1d432855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1da394568a5)) (.fork (leaf 0x1c632c61883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xba16c2684b)) (.fork (leaf 0x1822f45689d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x72064)) (.fork (leaf 0x1822e45b839) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f81f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ca354668c5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc5588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1a631461883) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438861) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121df)) (.fork (leaf 0x1422744681d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f460881)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc738e3)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13225c4a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc48831) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d2394628a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c69897)) (.fork (leaf 0x13625c49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ce324638c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa324628c3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x13224444809) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10416f) (leaf 0xb4561234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a030c0611609085e583824f042d0be61a58351043a2c5217bc80b05eb1f0441d42a382e60b5c3f08868805b2c3c1be8385005a0ebc0b8429b85460a6a179c4a70d1e1932178c19b0d72177c2ec42ef82420e72176ca7d14bd0bae35086a5054d0ba65838223030e084a173c6010cf90b964768bdd11d50b8e5868aa511122392170cac914ea285c56f42df8e360b5a16dc86517b621a216cc987131205b216bc87510de05ca16acaa516290b1e58484a710ea20fa162c3570577113420942b988a22c12153c8f5054d0ace49b893116410ab616582cd02d50aae09488cd054f23e40b9429b853605aa152cb05089a017c0eb429f8c0226242ec42998d0e2ef43404297819e03440b84295951e29f420c4293954a2c32148c887111605b2147cb0503c22d640ee428d80be2c12094c8c902522332144c2c3057e05aa143c2c9058e05aa142cfd51fc907560ea8e1085070754707427d83aa383213dc1d51c1509e60ea8e08835706ac69442778356349a135c1ab1a4909a60d58d2284cf06ac69041c18382346a132c1c11a31098e0e08d1684c3070468a425f8382344a0e2c1c519f909760e28cfa84ab071467c4253838a33da128c1c519e9092e0058cec848b074c64b423f83a6325211ec1d3192508de0e98c90846701a463a41cd839a3192117c1cd18c5073e0e78c5683e3073c62a41c3988e07c40e18c38845b07c461a422b96021462113caff0511089613c87d5161d08765888aa50fda275a10dc8891619080e3438ba10d0908062fd868483ff1a2c2f2864a83f716e42dd8b2083ef1f2c4f4880883eb031c58141d59c0a000470341d1809601020e5cc6d18de13f20e4c51316190716678819b19e507066878d11024718245828123162106ee67f8b551a0106e669586271a5906ae68e819f1a3d026e2a4809b160d02d666e8cdb169a32c2035ccc5016a331a005c00b19ae331466380b90016071c0e98cd700d6321c64b8ca90016074c0348cd700d6336465e8cbf1962329464a81f5190902e664d8b4b193901ae6638cc518fa2cfc63f400b83ee01ac0e98c99038e322c0e88c7b039a31ac05c81b9037607040e281ab00163f8c7f08bfa8017002c60441ab8356305a0e2c1c9184107060e28c2e8377070461f41b98372313a05cc1cb18b901ae0e981c700d207340e78cad195e326c64e8c97190e322463e8c7f18ee319462b80b9038606ec61b8c391866309c0358c248173311c6208c43017207520fbc1d3038e01a46608cc3196207cc6548c97191207d663a8c6d167231ba0f9ccb119362d1c64e41f183e2308c0c48c2483e306ec61341d58b262c0a0e9cc8d033a323a0e3c06903a231e2034c1d303aa071c0e181bb1892312c6218c37187230cc6138069184907560e78c5883a7073463341d183a2073c0e58c5a83a3073463441cf98a2000c62941cd98be066463041cb8372071c62641b9838206e461e41c1838a070461641c58392071460f41c98392072c7f08fdf17f1072e0058c06839306ac60a41c78372070c61d41b9838206e461541c1838a070460e41c5838a071c7ef8fdd17ed071e0058c04838b06ac60941c3837206ec61441b9838206e460d41c18382070c7ee8fdb17e9070e0058c02838306ac60841bb837230640dd81c11fb23f5c5f841c180162ffa0ddc1ab181906e60dc81bb1fb63f645f941bb801630020dccc0f03572bfc605400b95f62ff2004c009172a002a0d4c0091726002a0d3c0091722002a0d2c009171e002a0d0c009170a002a003c00916e2002a002c0051662001a0cfc005165e001a0cec005165a001a001c0051656001a000c0011652000a0cdc001164e000a0ccc001164a000a0c4c0011646000a0b9cb0115fa2c720b8caff15f62c6a0b6cafd16022c620b5cafb15fe2c5a0b4c00b15ee00220b3c00b15ea00220b2c00b15e600220b1c00b15e200220b0c00b15da00220afc00b15d200220aecae50015056e571800a82b32b6400541579582002a0aacabb0015054e517800a82a328ac005413392e2002a098c807000d04be4028006825b200c003412b9002001a094c7ff000d049e3fd8006824b1fe400341178fee001a08ac7f5000d044e3db800282231ed4001410f8c36001a086c619000d040e30b800681f7184c00340f98c22001a07ac60d000d03ce305800681e3174c00140eb8b9e000a072c5cd0005038e298800681bf14bc00340dd8a56001a06cc529000d03062938006817f149400340bd8a42001a05dc51f000d02de2728002815f138400140ab89be000a053c4db0005023e26c800281171354003408789a6001a03bc4d1000d01d6267800680e7132c00340718992001a037c4c5000d01b6261800680d7123400140698916000a033c00709120012032c007090e0012031c007090a001202bc0070906001202ac00709020012028c00708fe0012023c00308fa0002021c00308f6000201fc00308f2000201ec00308ee000201dc00308ea000201cc00308e6000201bc469001100d614a800480630a3c002402f84ce0002016c12d000900ae0938004804b03d4000402381e60002010c0f10001007e0028023000d00760028021000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x26c64e40838a5608f46638cc5017208f4662852b0106073c65b8c9f046e13940e5822f03e214441168c31166630ca05cccb1196a02e40e740839936020c64e455f82f21576124821888bf3b1c22f8ec88a932c1c3ab8bc50eb5025e04b809302d50f0625483c08a6b35743498d5e86070c0c5874497869e05aa064c0c9160506260c4880f097a125a100c68b040114c64868913164114be1e98b128a231444622423d847a333a216c42d1f5114b62168fa68a5708f466841cb839631c2272c4e5190114a614e8b128a4f20f458441b383662d5c0db45258f9e234215ace75056a39da270c19905861382291cb1307ba0fd41a183d28a433b1c47d8ec882ef1a7c0bb8173000a05c228fcdeb038a37a228ccdbd1b42366228ace7510ee39da289c7910ea90fd651283f51621136609083a4878f0ab420e43a190d20b6c1d187ef16190aee16b84d902e5093653a8a6f1641092e5bb8314847f23dc4798b208467222444681f385762c520e9cb070282088410a41c7894220ea0e2c795160e093458241c1878e2c520ddc141041d06ae1d08b108167062424b406b961e0eb418d40699126223c0b6400b8376144c0d581c1039a34340e2823f0466002c03481c703a633b466d8cef193607cc0358c9d19ba1574637406b98ea32240358c9d1936337466d8c7d18fe02cc2c68b0280d7325c6428c95195632f40358cd2846708cc652824b016a32e211fc24b016a08fc65e8cd5001633ba289c1b91a6d06ee6a48d470a2606ec69c4513839a3424132827704bb06e469a41cd84ba144c11e8cd5039a08fc65f451399d608f46678cc5198e33a466e8b4f19b508f60e68cbb197207cc0e7c1c3194107360e18233194d070e11e85130a2a07340e78511038514560e58c728a27139464145119882130462140079bee001c6fc450f9c620014719450b8a160a8471f450b9612204471f43e987d22c0c78083351e050fa678083e91e05119e2338b0f1ef228547bd44679ef20f7c7bd442d88ce3e942168fa288cf119c58a45099f8a06a47e342459f9a00247e7423f846632ac12284e5038e321a119c23f0a12072c119450989ca3212282cb0d1c461fbc71241d783ae2c12280cb0f068600b2272cc7d00c231fa271ccdb19ba171c2e0817289c3013402044df833a05c226ec4a30c99136e2fd868289b31f2442144d5928a24fc59044d390f221f40b944d1912e13c427344cf824601840eb44cd960612b429a853702d9132e34084c3011605ca264c8c717ca233a263cb0f136a2f5c4db44c5857a1c7419444c38cfa03d434042bd8e3e1c8c16b42b7857a0adc0b844b1962a29745f28a6483c30784582442d885a12be2188b0e882f105c58a443194f610c458a44ad9606168423f84998b5a05ca24ac17b02fa05aa249ca7712f6299a248c7ed11dd0836583818f029a0924106448f823e075a246c17d0081122e0408b0289132c3c1ee834d06f9121e1d783b102e10226042808902d512161b2836302d5120e1f48b02890323345eb88ce88ff2c0c2d080bd0b3911f6214834b08390c5e4d88b0e83bb2c34477831711c900ae0eb81dd005611ee0f4817088f3170c2e28b2088ef27ac4f389e513d205cc2de85bf164111d67ac89ed1eb506c60d88b3703690f7e1ef8b12820b041418d44738b92172c590447189e21602237c6a70d4a2c82236c81302d911a64f88b2088bb2c1c3b7845c88cf3e8c7d28a7e88c71dbc3ab445f921624140b9445d960e188c29c87910681116e4f789f5164111664748b0c87c3257c1f044579ac635e2227cdad03da36ba225c963161911264778ba911d1032e0658b02888f2c1c311875e85ff0d2c17f44438fda288c182420f841e2c1a21dc9db17b6277a21ac6290bc217621f0c79f07c110ce5888aa505b2276a213cf8d034a3e3a211cb69041d0336581824901990c5e05f831688433d647ad89fb13fa05ca1c9cb0d0fda2a941c944119606095c066440f819a2c0a206c1730f922342203c345161d031e5818b3d018d07265308bd114cd018603081c91605101674c8eac88073c3c0d08f1087f73ebc1fd440186ae104a1ffcb8308310ff61a5841486bf0d7c7dc43fb86be3eda1fcc9e713ca2c821f4c96716190f8e310860105e10f865678ae687af0d141bc43c788362d9c20943c593ba2c421dfc3bf0b450f0e584812b025e20e2108cb0704222d9417d43c18ede14e42c143bf973a16921decad1153e1e5c573439f8c8e03ec3224399962227645f789dc86d32a941b4439792d612fc19e43958a6a139a1c9c32d11c90e4635885d886f710bc20b4379962a113417f43778d16176c32643758c461e0c346868486e71a343488b2086db3d641d98f5a86d721ac5d0886886d31fb44724367961220ec5ef883886bf3ecc0d38fb4867b0cf4581433b960612fc19d43478d9e1b340b6432d914a0cb21a0c75917a21d7a19fcb0910e6283441e433d8b3a2eb42cf433b96061e4429c859c867315042c04337960e064c17d432d914205b2194c87110e62c8217bc2f716110c9e58483250bbe17940b6817310261ef441d43258c8a2f043214321952e2a84590431d8fce218218dc38116ea0e0a17fcb1502fe0bfa18bc13102e50c164318bdf10c10c0e3e78a7713610c061088b0685ff10ac20c42fd96220b6410e42fb841a2c1a085c10b0bda) (ReplayFast.packedGroup 6 0x100c287863d1e49100e2018f348a1f143c13d863b1df1143e28786391dc5143e28786351d9d143e28286331d711416282861f1d451416130861d1d250986117851f1cf908be003850f1ccd001e282822f04c2001c70d45058a0a394a117c511045e186c6f045118a1218646e545098a12185c6da450984ce18546cf426784ce184c6c4426784be14446bd425f83a2099c6b241d182ee097c6a841b98332004414381d082ef09440dc8d3e810b12444b64041833202140258191008105d634c817502ed0e46316897f033618042f18390872b229427781990d7a14341ca443583362614366843488cf1dec0d48945142e2a2c56f446195721472216cad70a350a0623082808387070c33441f18386332c0f8850919c509460e1825108ce3332213c4270859195632a842c8cc7109c33146e18caa198a36bcf571ed11b2e7aa8f688d933d5c7b346c79eaa3d9a362cf2b1e811b0e7958f3e8d833bb414146bf9d863b6a35dcec51db11abe7618ed88d5b3a6475746ab9ce23a1a354ce731d0d1a4e7398e888d1309ac72e41d59baa075233bcdd703a919d66d48dbe8ce736ac6e0466d9b02364a005c00b1ae119ae0058d6e8cd3332c12841c38cd2070c6514669993e32da122cfbd048909de7dd824484cb3ef47e0425d9f763f02041c0831ab108b60418d568017020c0058d5a839b08b46a040838cd2097413b8265010607346854669845a3512332c22d1a8509167df824486bf3ec41af442d9f4210b2331cf9f085914b67ce852c8cb73e6c29644279eee109a32acf75084d13967b984e48c873dc4272435d9ede0d72320cf6d06b918fe79884038c7a3c82141ceff050509f677e827c87d33bec20183e91e11100e2018f168c7b18ec31e8ef507d23c1231ec4031e2518ee76f86399d9618d675a86339d3e187e747861d9cf2147e731850f8a0a393a135ce2104d509a670f826884c73874131450b9c320982282c0070a16143c70b85051c4d143e2878e348a17142c72041d59bce0752129cde504a508de6f1823684f3377c11740078c3609e40038ddd0a3e37b2003c0071bf5186e6e386199b62185e6cd86159b0a184e6bb85119ac2099e6a6825f837234ea128cce103e106e628481b904ce097c6818cdf04a106e60dc8d2e8a133324233cc9f1965072e61981ca850b30c40e54245850a09142848fca848b09147e94285850a119c2848fc888cf09147e84427884e3e2c2338f80884f109c7ca44e589ca3e242338f7e89cb109c7c9435d86ba3e1c2338f7c86bb109c7c8428385060fa4786428388063c6a13ec27d07d23c2a13ec4031e3109ee13d83e91e0d09ee2018f1484d709ac13d85051c5d09ee2878e3c84d7142c724426984d209ac2828e2c84d7143c71d42698a16391a131c26304d2141471542698a1e38e2131c50b1c89098613082630a0a38a2131c50f1c6d09862858e4283ab0754130851f1be909860038e0284a70a0c129851f1be5094e0038e00846f09f411b851f1be108de0038dfe845f09ec117851f1bdd08be0038dfc845b08b413580831a0e098a116c1b91a6507c60f8826904c2094c68241f1837234c20e5c23709ca072c11781f1045a14421a8c35d16220d444c08b0e8c233e0c1fa8f8489db26142f186b90b7112464b28b0c88a311342288491162100ae0158b04891b066402f848c81ef066c0a3811b01ed06d611081090369139e0cc84ed09cd136e34584da890706640248040866b184419a84828c23245c18a460f83360d2407f80f689bb1a3c26e460d833201ec02f804089a3066426844938132063c124814d043111e60cc848c820b2c3c1d8810488ef124c58a447193ca279c23c847687c306844868978828b066c0a2811d01ed0ef629f8470801300241f042ef954a2c4455582ef16090be61a182f8872f0e5c58141f780120ef2002c00503ed0a7e0cd829e858b0b1458a460b8b062e942c44213960e083c5ae82128a6713e40ce8723122614ca304c79f0012289c4b48ae68833106458a40c7818e032a18dc31b161d0f8e4c483e286830d045834079833a01e2303c4191629104e2098b148837106c58a439d873a2c42302c0010f7506960d28a308c0726cc58745ff93b22c422fec9e1162117e64ed8b10834f069c56345f5800a20222f8c9d7162117be4ef8b1088cb06a423245ed8eae2c1a2ecc8ed1619175e4738b0c8bab23bc586422b80c208aa28bc0611602145a26bc00309ad174e0d089788ba3210c58445cf90822c221bec37d161d17360cd80f68b97067c30f45bb833201021c2c385161d0e061c08b0e86ff0dfc587438387062c3a1d3c3a716210e961d28b1087470e8c58843d387a62c4a2dcc19b0bb1076e0ed8b0483b3076458241df83be2c122d3c9b7161d16964dc8b0e8b4720ec58445a183522b7a2cfc83f161116764758b0c8b2b2394586458d94c22c522bdca65162915e60048ae68aef297458a45758eba2c1a2b9c9af161d15c65338b148adf298c58a456d94be2c52062c0c51605030e0618b02882b105458a456b84262c1a10ac215160d159e2d18b0285cb0b9458645638332139a2b0c5a7160514ae2ce8b0288d7169458143b98ebe2c1a1dac5a1160509563ac8b06847b1d5458341cf801211aa05cc3b507722c7a041c2550106339405a8cdb19ba339c2d98b03198e332c65a81cf1936))) (q (ReplayFast.packedGroup 6 0x143e401861103961e7c255850e8d83200c360427b8c22200c13d4641850a1902201c4ab0c22200c0e5879f08063d3a1f4c80307d11996255866484f31e7c13c42638f3e098a134c79f04d11a263cf8688845b12ac11641cd89560732041c4ab010514160e5879f0956141475b422f89561e7c0e5822e800f072c255879f000d099e25581cb04cd09860e584ab0f3e09847484177839612ac0bb45118956072c2884509839612ac2848dc884bf12ac0e5825e83a312ac0e581d084a312ac0e58250816b12ac0e580b48cdb002c33646e1850a1b82213c285084d198e142866289cb0a142724643850a190a362c6110d891b0e30886c284fb200c13e428390063bbc141484f8c223c9a425c6111e51096e29f854302d9073e22983ef0666096c0e74849823e1732289c513160d211e14e8b1290870d0c588484182da20d43e088c8907f05340a7816a907b113c6dd47259606015c25984ac8e431c94390817290771fa43d5483991962f4c4664835912a225c0b647db94ee1f6a419c64d176e191a418c4bf14462182109cb070446084a2d9ccdd0b66336a414cc9b0a7a327221dc4ff12f610ea343c7910d0d209e4bd84ff0b4d20965838149048e0852411cf631eca11d47a28f4c90371de432247ff9eb21ffc7ad4813960e092403f856a9013072c25581d10a6a115a3dac955125d06de3da8b0c809f013c0f481b6856b0ad47348e4b1ca9201e1428f530f7e1b5c3318643100b0d7c32d83fb10010fe6588843b0fda0fe450f85f08cd7202c407816c835710f458a82c102fe0ff2005c4ab0cd620146a5816f0356002a402c22d001505be0b78d388c232c4c78e83511e3d12ae67f810b1a010a163088b128397072c255828490073bcc4a58ef090033f0c12241ab839a020a01bcb11073a06ac01b875a8fff282450381728aa3219c26182d6824f049c2f7454d8a9a15440b6471d8b5a129438e8ba30b051ff62d785b116411fee25285868ff3089427d88c88fef2e9446847f5960605cc25a84ac8fe71fb44f147f1960e052412782108fbf284c1ef4325942217ac19243df87be2c3a3eec68b0bf619fa093c1270be116de20f841c8b6b16dc2da8b208efb2c2416b877d02e51e7658482d70f391f6e4bd858c8f371e6c2e847d987ea21923ddcaa50f751e8658488750f411f5e226841c8083017c02041ff8d1617940ff8b9b0c991f561ea8b1e8f172c1c123878a8fa70a7458447878d1605ca05fc5950f0e175405f81728fa31a3434047cb9ea61b5c3ae87bf9ec63d941b68f431e9910de3df860483e33d347af41c3886e119205ac1c3016a07c23e3ce551cd11ef67ac8a091eb505be6ae816f1abd1eee58682a708920b943f2850702e51ee6286816c8eeb1dd411f444988922c323dbc4bf161a258c26587b591f2141c2ce47b39e6e3d3213fc22515f609fa3d8c25d04ed1a7e6ae869f1abd1ebe215841c81c7209c46440d981c6036446647ad82120e0a06ec8d101ba23223d5c7c10c091ea60c7819102d51e9e0c1818502d51e964328bd910cd1e8e25a88648f432c242538a190e9d1e7e70982251c291d6e1d6875a8bb7175405f85948b73176c2dc479d82e60aec3e4879b9736173a3ccc4bf16051e5e2dc816c8f2b3afc76a478f833205aa3c6cb07049e1e2e0a482fa8f0f2c343f085d5025a21aa19bc249066d1e0616b81730fc221aa3bec7cb0b3d1dee50882c68eef2ed4323475f9ea23d8a3aec6e10c860d7c32d825d07f609da3adc3ab163d1d661248b028eaf1884312816c8eab362c6d0474f8a4e2f4c2cf474789e6158a3a1c4bf08851d0627c88d28e7312840b64737961a0a9c0b987e10ba91cbe27785628e5b023418f83148b4b0c5c08185a48e4f2c1c17d8b5b0ad51c8e2b08ba907691c7e2d180750ba1103615582a709f2103238ec4a50b5a161a38cc2a702e61f244674717960616ac28385668e2b10bc20a47138f9e2a344644709961212a450885a28477251c25484fb0ef2160210fcb07043e08ec2b544af8ede1c22220c441095d1c46440887f16411bd658784ff0de91c3e3b484468e1b05b438080b28e17065c0ca86988e13188c3b0415582aa2c82383c3f507e22182382c18d03161a62381c49f01651c06317862d02d91bfe09e816a8dfb28743488680887710ec58846fb848e0862265c86110ca045c26546298c5618a40b646f9894202ca37bc17305ae1f8c43546f5961e16942d387cb0bd205ca379c5a702560c5a378c97d12fe05b2377c7c30c090aee15d8b088ddb05243b48627077110c621884290add1bae111808d02f2086227fc9e913d605ca24bc4ff09cd118e0a4862708c50d361a6849684b3090412c8b1e8dd32c54217818d082d1b9e20986e5832e06540b5411b8236173223cc429083910fe0248478886310c421f8b0e8dc7152c2b14699855e0ac40b54669930626140b6463f930618f63f38604844b08943e88b0885c32c1c31187690ae906a649d81a90ef60b8231dcf331e9d18e67998f4884f73c8c77b827a8c6b3b3477046339d423af230fcea11d6d187673d8e90800f001c732461b9ca23992285ce511cd509e613c850a8c3336cc6e446179b66373a133c2671b3918566c38d9c8c27361c6d1425f84be35e228fcd3d1aa905de0bb8d4e8a3b34f46a7451b8a1e3d7431f8f468a1f100c31f8f4a8807) (q (ReplayFast.packedGroup 6 0x1164115842d0da61b442a1818916111eb658783dd0f59273e18f8081062927260c087f714b60b3c20a40b7816e02bc22c49c7821206b24e1cb110fca2c324ddcb89082d094612880b50b66331a4dcc93511a117be1e28bdd0bdd26de0a3814b055926d60a1813d055926ce5838221160e061c0dd402d961e05c4139802c93632c1c35a8548856f39d415b8e76935f08dc6db8dcc90b739d442d8e76935b239479b49ab89f626aa307c11f0c1d08de425823684f3212c13c42539096094a33bc84b0ced075642581d4845f212c11740079096001a130c84b04c126ae53e88c8935329ac3fe47d98a7624f449743f187e21f623aecf4316220fa47a8875d0dae3cdc4288f2f08ea3d8a4d3cb07048e0bea4d2c947095216024d1cb1514fa22242c642ed962a224417641af821208843d3804d035d268658a8ad5113615da4cfcb0f020e0ec41c1499b8a423aca4cccb0905ae0aec253874e86a30d445894997897225aa483c4b7120d265615c844d0bfd264e2fd86950d092646583882516861e2a4c7c4bf0f22130a441ce75110639da4c6c44f1b6d02ee58688f9017617623efc819097a21821f2c3e50fbe2c224c5cb110be22fac2ff400f802a003c15649819ebe3d8423a8f2f0c7125e6326864b9736192a4bbc05700ca1c620dbc1b70e6d25d63b287711641252625b868f0d01236e46d857f0aae25224b9c50d0a5525263bf856a917322e415544e791ea25220edc50309cd046658281e70232076a35ec7630f0615d235cc6b90d7a05b21f0c5bf07c125c62de85c30841212e6ed877f1bb1020e425808312da354a041c0831ad525b66ae8d5f16c2352a4b5c5430e05259e58785eb0f9e25962b98beb062d1ade11080990282157a1adc17b06b621220d6c053046206bc5b181ac8c072c242cf8b990ba1100635a86b7160a2c5422682c1080106e603d81b88b4f2c3c3018bd50b4d0bfe17f8b148a97152c2a7816c8baf13c42b14595961a16545f085d692bf052410c495b960e023411483008847071412487990d010c06583842306010cde19b8b0692a32c1c11087a7041d1bee0bc86fa81132c1c1118089041d253e34585e70c951fbe3f78b0c929b1fb458648a7914e2c324a4c7cd0fed24de5838223011a083a1acc35906b6244a3f8cb0701321fc2499cb07041e2d2410a46738ce636946cc46c5890a104a361cb0f14f20c5a2c1c935112224ba060c583018216020adc193102505560ad8154828b04040a246c18d821b12141c2830d89098e14186c2846f08dc131422d845a35aa425c0831ad91b1642586c487d3212c79e426b87d23b34773426984d21e7c1358e5e926309a472d484f84d239621f4c3e9109d09f6775827c92270274489453d813614f4581445588aa2c122abc09b0aae2c0a2aac09b0aaa2c0a486c055121910ee21d8b10904f209c5874025844602340a486fa804700941e7802290a72c1c3c888528e4b0154392483b901620ea387c70f160d18fe450863e8dc71acc27986e292570a7458944d99622113426c41b9801a06e242dc87b056e220c42d418989420622454c3cb11511d3e3a78b088a3f199428f4571954a15c2492c49112c6255458180990629248e53e856e923f2c542428414923b12942e749198f9e2c223edcb1511122a943ed491785362c4a48acee904f919f625f867c921b24345874913813e05aa488c8891629243627f85e90c0517e658889e90fca17e2483c68f0d05240e0e2872691ff17cc2dc435383261f5a04ac35306aa05aa048c091012a05aa384c7cf0e1123f658180c9166a032a477c6c10d8523b67268e5491d711d458848e9961a1482473ced111cb213c77283e891bf28047ad48db8b0a2e5c2c347878d1e1e1a411ccdd19b6036c2d98b0290032c3c7968f371ea61b5c370835f10020fec32d88230c85235e1b684211621205628a8b088c6b39d45bf8e7684f718d413d446d902a11b2465cf2f1e6d2316581895d0a55204649c892e85432c0c12480c8827f04ec09f816a81df0a844088b0881d31d6c07480ef090d23066d08db6903712a440d48bf813a1a6223dc1e708f52276160842f0839226658785e7062d1406583808d0425106658a844d02fe106206ac899113a05b2069cb0f087a09cc28040b981a6035405c82968fab0f643ea43bf877e2c0a23bcaa508ed1c8625e8625093a02ca0c4c625031101f66d687211b5d01ee03d807d02d522a61d983c9162205c44fd88a8917b212c79d48bb8eda283c2d048b989ee05ca45bcb1107e60e922adc55b0ab205b2062c0c316820312459c0610b2922c64aa8594915f2c442fe8bbd0bf122b63b584fb0b0122ae2e6838d070522a600181728fd71fac30241df92aa110a0edcb0503be2cf40ed488f81fa220611881ae90ff04041be4879960e1ad43b4854890ef288c10e486592f62a9453447d19cc239fc74085151c9a186a38fc5d10e3e04b40b947898f121f4224cc5ab0931217e25f83b48dd3034c06a8b1e87fb2c5421483fc850f2c5414383650dd21212143cb15085e181c20d818b050d1ba614386e890bb10ac3eb462b8a9e18ac25d86f890b7067c0b9402380460e7242cca7d0ff1215e112866b0c091fde3fb88ca8f972c1c2a38ad50a911d763ae82850f951d7658782851ea61b5c411875c90a714e41dc4851850a1d7232ac2850ca9) (ReplayFast.packedGroup 6 0x190c32086d08cff064c39346198fca1f342fa40e39056038a299c5330651175e7408a088a5b05ac3d4884888cb33740708cda87f7109c320835f0a5a09941fd8244884b2c3c1c28b5306fd0c8e2208429119104d61f38425064608e4232411b826a046a2c3c5d702d9137e53e8b1480df12942c3807700de19fa1e5c61904f10f267ac8f5b08420f2c1e484de85bf04d416f498d84ae030a454c98d1609220e1f48f508c3329ec30c475d9cea39dc441875c80e701cc2c047d193fa22a231aca090c6a1f4254ece6915212a66013816a81db03b40744a959ba2094a549cd6713e904ee09d860e82eb05d46af4a919cfe2822547c1fb09fd2a160c5818d02d52a0e7528eba8577251c15d4a5d94ba3d6a53fc4571b1919f63c8867c94f7115c30a4a678a5a0fea532c8e51caa3b447348ebb14c739fc5048ea490f729dc43d43c589fe0f12402c8bd1f322012530cebb11cd08de6e6823694bf115c6c68da0900b3d447b1875f8c862012288c51104f10d7636388bd0ebe0d7252ec3c9079605c215dc2d70575295e153878102e60b5c5ec8a4f8f9217d2526c7cf14ee0372524c68b0bce1922520c54b02da12ec05942df832a046a15ec2bd05bd157e03f82230abd21fe587842b10fd28fe5458a85164128de2a58a36947705b4371c50d0dc528de3c88513179209523fac7f5161d28d619184649467186c30e4a318f821faa517c8f91071146e28d8b0e818b031458141ab962a0b040d545798f2615e22e6c1010b9928b6124809905f51c4673a87111ced049e0938b0e836f2c344b181b688931f942244a2b8bca1932514c4990c15289654d8b209433026419b4a138d1e128c32349fb858a2c422c2cd4b13f501ce039858493f705dc4fd463d8f8a18f22fec4fb0bf9283e583817910491b46213852d0da127ee29a8456930307940f0487b8f9e2322273c4e71171214607e835a90971f1431f426196061e4413041f99b5a07e46d7472589321c94259856197521582404c06f00ee1a0238acb1505821c5215dc74f094a0aea28dc1090a35036609480d902e516de4a38840888b11142db4007800e1872403c06f0afd200e4f989f9164120062a2849f0b011ec64338b9f10d51c0e25d87028f3f27ec0b9475d90f605ca368c35f07f61ec232dcb111e863d344c046118cb60fea20fc41f084a2c7a2c4c441151a0df228dc44114ee0df2287c6d10eb912ae368880087fb1b44403409b87fa026c404435d8da22142142c3fd01361624425850e839716241fe809b10960a14255861110061e7c0e5851b06b9100e2c483fd0136212c201461d8b121872356c5890d5910162c484048a0b162404d83fd10961412003c09b07fa001a133c09b07fa099a0bbc09b02ed144604d83fd0a21142604d83fd0a11097e04d83fd04bd074604d81d0816b026c05a445787fa115a336c3fd0cd9002e1fe800b1b0236521afc6d106bd0fee36883fa9413162474a4a0187fa35fa4fac3fd1af927c62c48e9693df1104215856c8bfb251c38944c58fda17f216fc4c505be0ca220dcb1508362dac20a49ed956616524f4c5390932162a2f7cb110bf627ac2f749e181fe17323fac10908560df2130cb030a72258c38b87f4845f0ff42c4809b045e187441e8260900b1b4433188048d87178c36149df897e11fc26546178c2e08da4eec7cf137126ee58a8891124520f631a8e608da32c343688b111f562acc7d646d19f5611547d645899d162c344468e8c8a33369c28c41fd8b0a2e642c441f983fa07e40b8411b81fe046a302c7c90da50ff66b981811ae90e065828d991b4a20f213acb1508520b0420a418183022c12078cb1505820ff205bc11501e22c5405b813104ea0b3c3fb427580ca2c4402b8b0d0fca22bc27f8b0f01e22c545828181085610541a58b12843b2c544dd841281e303c44448b0c824f0e145ab838081e3045409887f7016f2c4c5888b0d0fca22bc08a80b7162a09d409340b7822a045c05b8b0d16221f9458880ef0da2288c10e80f102da0cb430249db83120d1a05bc131016e2c424ecc8bd1ea1275e40b881902d909d6032805709fe27ec58783db04e90ace15988d08dff050c37f40b7961a1f9405b49d58c3209e24e8c54510321c824e4c4bd10cd04be3f18866822f045c09788ae84eb10a413a834b07091c9e583824901321c9a4e1c249028208a403f8218809f042402748c7869610ac3d64131824a04c4457404f8462013a451cb11161a1f944578131089121b60b680d50c0903de08080f68f172c1c04c878a9053026c5818cc50b660742128c2510137326c64e882901362c0a095cd8d1b42263208ac115025622ba093c127162510b625f896310d9049e09389c3115e04c4582842d0da62c2244fc84f1cd91b4e4a384fb118d1b461548a2301de12f43d2442d80ca2c4402b88af09fe2c3c0978131161210b44578b0d00ca2c4402b84ff161e1b4452d889f03551b464578131161a25542ea442d858206ac52d86b5089217545838b030922026418a894b01de1e6a115c793164106ae214834b07fa2dac20d4127938622bc5888b05162606ac0788a23024d06ae032805709fe2c3c215834b161204c44e480b7030206ac586822b016e2c3c5868181085a296c45183fc885b19ac302422b910e1fda0d5c16d0456019402b84ff161e296c0d5422b8892)))) (q (q (ReplayFast.packedGroup 6 0x18f248ec87512392cae48787fc84f3366413c480390063d62478c9630a0e23c24c6cb0300be2632594c0490b452c9e4a383bc964b2c3c1a184870f59051658981450d312a3e1a68a8e96332c4c1a183f307a527b67258af493cb13dc1bf49758a06158a325c3730c4627944ba864a93cb188c1b98b248b3301842cc80c293432c5455289a084272c1c0c2821287cf2c343f689ec83870f9c0e1424d849a2792409cb07044605e440944ab9e8a12ac5884b018aaa02341a04aab907e157a4b3c4a710650ec64b38b0e86ff251c254857e820f041c1d8837e91032c5453b8b0087b3203455542658f2212ba11ac3d9046a09922d1c1091101044e58489470952168c3e081128b4714fc3b7862904b603ac32241138226168a580c6690ad92a0658a82d9163106c608081b092ff2c4426c844d06de181a497c76f16011dc64bd8b10851b0a340eb45e1880a1aba2d0c95513ae24ba18bcb0f0bc225fc18b44818ee2168205dc0bb11f21202263cb0f0bce27ac263406980d203724eec885150223dc4ee47c592fa1f1248cc7870c8d19263478648913329f4206471f96121f3c53b89190e3e12843348898964b25d4326428b91ee0a2a591ca85154d1c2658489470e122c22224cb0d054e11240b94967951a259a514c5390ede0e7c51449ad9da226b40f84a298ede28a258eca110bd60c0a176cb150d6a2b541764967961e28444b34b1b962a1ad453e856e96332a9425840f782f603da547c16b092a03da1b3c94709520d9a491c76f124526065878a110bc2261418148b79622048445b492384b617b2120c241130116864a285a0851723cc15384a705151986330864684ff2c5435a8922838f071c13f4477962a222423b45a1959629cc2d04a3b8ede14e41a04741910a1d020f8cb111e8a0db40f849e5834e2c823afc40d054e1d7a46fc29114751a9e0a586a68f371e6c58448c182160e0a449c6a3047d11be7b58642851711bc323428191be3d620c6c18d0905071e140828a80d32c245f1889300d211b40e345f793ca279c54745cd9b16230411b44d585b21faa08ec147031604742e641e783ce13522dcc5f70b7127ce4f98f58953f2c0c0a5814702d6025c54f46a7828e05aa26ac1070361022e353846f00ee022c11f84d4962f261c41d456f8ade2fbc2b64b0b8bda2ec42ba4b018a8e17b257fcdb704a52af64278abc893f150c24f4af784a22bda4afc7a712bd26ee58a8ad513750fd61fa8b128da72f843694afd9d061ab257dc5151c992be63e787f495ef147c54949199232168a422c7cf10892bd6730851514650c6618c832f062928d651a88b88d3b0a9c34e823e946b1f243fb451b94ee146a044c7a70111231658382210f4e24ca3ccc799118926ae4a389aa8e631cc423f443995961db42ba4265887228d2122c265048911662ce8bd908b12b7616b8adc95e706543074af1888229f420d4adf82fe0ac456f869895df3e6420d842b0f9922760bf889c8e87258c3a14aed951a13e2575c7ed12c620c2574c4bf08fd2b9e3c8862d0e02152c4b94a2f897a25aa468c7ed161913e627c8a2e81bb037438f88d08e4b0154392427d9da209f24adcb070282256a572c9311cd92b8e06f83be95c305fc1b2848515bf0ab4554460d832e183256ec4b710cd1d0647c874095b70b5c3c084b70f492b661c8816c8f2f1c043cb437b954a0ae41bd461389ee184a56bccdd08e6336a4d9c4ff02e603ec2d34851827a214210acb07028226cc5a482148f8b1f143f54acf853a2c22563c44114ee1052262cb11154a131212ec25d04ed2b162fd85fe915b13c44644809901205ca34ac6950d2e2c8224fc947093e22b2561c715171a0dea560cb8d0829214e3b58852957f02d428e4abd9cda2aee7418a0095730ab40f9437b85820dea55ac4d315692ade7608ed489ab13542e943fb9ebe0fea20cc34508561062152c19705492ad62e285d28ebf2e9c46745d991f21762015c01d00ba00aa152cb0504ae0a9236bc061067505d60ba8d5c89570fa42558f5106da3d8c36b875e8e0717a42e541af802600340d741b98022004c0dc4537901e14dc3814677960e061c49b41458692060c0a242698cee09a20eac1d504d11a2633b868893e30754344426586be099212ec35f04b91ab64f886ac956327c47554a0193e23aa2116c22d1401020e0418a0084a7374c12949f59ad227d215dc2bb161128de51b8b068d8b1b1458a463d910e18f24e1c193138525de0338976932f18bc4cb490d85522c4a0adc15b160d108e031890c81a7091c211401b803a006c06948578086011c42b402582f2009216fc35505bd231e4638b0e87c325041f048ff8c4223fa315c80f0c55089e3f78226825704ac5824aaf8582273a555c9350f69264e3c1899293ef27dc0d34aa980921832401c8031eb5187630d861d1d4d2a9e215841495473b547588ebe953f017c061404d809a123252eca5d1ec5143e15384508a133e6428742798a1209e252eca5d1eb127ce4f98f5a8af32ab42bc4a099b6e185a095cd99025501d603a860a8a1f3b0476a89150506143c4728ed11d623aea30cc2a709fe18640b947259606015c39240958856025420a4215960e08840c382148ac305e439344ad960612642b084ac8f9b3d0c5888b0f1e5a11d41ae461391f2233a22bc4570c2519fe33f8b068da3) (q (ReplayFast.packedGroup 6 0x2c5404c8b03162602dc1a88b65161e15541328b0906b22c442198a7114d6045439a80ec88672c543d582c90ae214dc366832c84cb0a74589411596222c0c4b181f70e2e17dc50d87fd0cf61c8a076c265160502de05b8b1106b22c4a05bcb13016e2c541b18365122502de05b873f0ea22c4c1ac835116ca2c3c2aa8aa515962b4404f809d013212145818433022a17ec07681c9097e1a5a08acb1306b20d4443b40ed96062a9419684b90e4612b40768471022e04c408a4433816e026439f8b030ea225a205bcb1306b20d445b28b0f0aaa02dc01d803f0c02027c04e8099090a2c0c58a8791154a08e436685f90bba0b242bb8499133a159c21940b791c22c24589835906a22d945878555013e027404c848516062c543c88aa50e8a2c0c3c88725162a2a9458788a1114a0cb438084b90e460a6434b85ab0af602dc4d947458ae215dc3a284bf0d2d238614e8b128d2f1c945528b030e460a642d584ff115e1f940b985ef0d2e28844d448dd8bd6193a076cb030fca03b230bc267089e185a391c7231605159e47088dd0acd17de5888b0312c617dc2624b65813a2d9404f834d16250e165888ac50bf62d141c24b6596ca2c2414e8b1285eb251c17a4b6596d602645818b650e862c325b5c2a91625215e4c387e910ad2da627a81fc96cf0fd41e9481b942217ac40d4b6596262c441058209117e263c5824b6385b2089a0f7c1ef00f12d86254864496bf22244468aa691270bac4494a2996121dbc2548b27128e0d9c17b87c90c5228a24c7c10110910eee5088572876f1da419240b981720edc1dd86e89013263c4044b5d96061e442a987988dcf115455286e7162903ee07d810d0dbd2d6e0b6866b145d0ed623f83b5010e05ca577c5eb15dd2d661a1852e82a321840a8886887472c441f583ab074527ee51189fb16252d5e58981410a452d5614e8b128d0705cc3c380710d0511e6160847881430234050823a86cf0d9c5844b5384761de427d8bad06fd2d462548324969f110421588910add2d0e259868f05312b164fe8ac496832c5422a860703262c12436c16d0fce21b2591c1810d6a07ca22cc45916191f664ae880d0fb12c5e1f283f507a51bbe3f386ee8fd703543f542738a722c0c35b8b04820b04141394b0b87ba2c624f0c16b069a27823d1c8750f452b061548b129033258c1b547ab8ea21d14164449d8cd61eaa059c4bd10321514312849d0165269e4d38b04844f2a942b88bcb0aed071e25e8442805f00bc0e38226882f2c54560841684e72c3c0b8848704e52be64b8880295df18a43224ab388aa0bfc5824a1f844a2be24b4c4bf14460b9a0fbca1f03ed1be64ae86f883ef25a40fb4a15961228542e84107961e267c5b98106954f2a9c58a445588aa2c445598b0c8457188c1008993045525fe29c84f7128e16ac2c5c4a90ede162a0dac42b030e06d2386c16d09721c323acc4c1097e1d64061491980c22d04586422d845a357404181cd1a722d7c6af471f8e3e2c3a40fc97f1629207640e87c9103e2462045c6a5011528d65778b1484ab023412a454d88da15324a6c947146921761988491129a0c12235c17f10b9097e1ab846a8257097c0954ae784be2d0a56ecb231629248e4918b06812b025458a4ac380aa2b7226ac04309a92aa65738b02941f1dbc507442592aa109251dc34b16251fae4be87ea923b24745844107820e2c3a120c241160928c629c8264925f24bc58343d9910a0f621b0ca3b160d04761b0811c945f18bc517485390a62c1a2bccac3162910e621c8b068adb0abc58944ab944215e2209c88714610ffe58a83ff08250b2658a857b17ce15b211ec23d160d07260e48b14853f0b2425542398c5a0a7a0e1c239038516660e285988903285c24040f7869e03da4bacb0b160d225644a8b16929705f4554441988322c52371c88b0dc50cd64a583348ae315c458a45239446148c58846bd8d7a2c1a274c4e912e91bd6587897b14f21bd215ccb1114462d141cc82b90d891dc615c844d0ee229a2525c1810572292c20949a994e226a24afc787040515be2b78b1485270a4c2ea47978efe1dbc2b540ed893203b2244c5f30bba1e5a137cb0f087a2c3c1378488874f0ecc4af43a396220e9c5ac83a2941f1dfc507448b90ea135a212c49112c6122c18a427384e61092235c44d113903b646e88e108d503a6581849902e6141c23540e781d203b40738486969b177c40d4b4b961e0d0c3ad831a942b2e642cf495f82160c6a12ac22312bd08f612a8bc904791bce58785eb14f21bca465c6b514f21632255c04b0c1911de5868955154a1fb444d85da87fb3e5c25583e908ee232c1fe4125824a04b443143df942a0f7a08ac1150be92d2612b8b04968f0fac1f786e88fd71f0c3f5471d927a1c72216ca2308592d165888a2313150a7e366829e85c32c1c35a82e0968704ac11b4b4192aa0da2459c8b3081d0c764aa831c967f3b4c4724b3d83da069a59dc4c110c12ce653c8b388bc71ad40b686690bc61e5a59cc89b10c92cde3c18793047d0ace11f82b289132c3c08484888df320342c1432b95aa106a0e1c32b038515360b6854d0df104ae12886651aa62a4c0954b35855e2c4a04bc09700992cce31181fe966312a4508864e8ac71acc2b14b2f90a21a623c2c785068117de58184ff0bee12d41da4b2d8cd6) (ReplayFast.packedGroup 6 0x20c6c842518106002a04dc09b0c2905a6128851e82c3094433240b5816a147a095c12b0c2d057e0b0815f02d22c24194880d0f350be61a882f883e707cc58a413f827e1c5a2b8cb631629011e02385708ecb275c436449d808e1272386c54b0e191d8631187830eca1d82209c413161920464c488108c7b18f458947678ece2c223d5c7ab162504de09b8b0685eb0bd458448bb82f6263a443ca89117521de5628b1089ab21dc588446b868a11aa0edc0511585024e44581da809b024c026403b807a1352018c985007500be018802e8f8b221c3e248d5901e28ba404c47f1011233e311878711b91ed640687b4919b14e4663436986d22c32465c76915dd0fbe33983ee8d2708a434941d5952a07521f7c3ef03a922d65828d99089e19d2459c0b50cc922c635b8d3884132c146cc844f041122a622a8294852f0a5c058488f961a1fb4149487f888210ac0e4485f91122c3241dc62d0f2225a2403c9ed16110136161804c891b2c0c12b8032882723e405e845885f30d0c20982f8817f188c05f441381f2131205fcb130a7e150c158829d1612201c0778b0d0a722c0c05f848d02da0b64209448d8336025c58240bf96260a7458480bf0a7e150c158880714a60b6429c8b03161a155444a894702da1234408c60110ed123615782b1033605ac14e8b0906ae2c14235848d161e13f443d4807855a066c413424b86522c8450d886a817f288c05f85430a7e2c4c14e8b09107622540b6819b05b2204458688890e0a0ac415682af02d60d1c1878a6d14e603bc5848947161a1fb45d785470aaa12a42dc833f00e225844a9824b164201842dd84fd06fe16f42e1879c80db01b4403485b8e161f5a41dc2a9162510d6300843483cf05fc0f34403855e1a9a05fc0bf08062c2444a825a88070a7458940bf83362c4c201869880e301c405f45f19446252410081728a9f014c217854e83eb07d424888b28a9f062c447435586aa21fa201c0ef059a100c2a78b030aaa01242468b0488072c3444481990806066416c82cd161a2044589834b053a2c24209816d0fda288c30085f108d62c12201cb0f0f8a05b4589829d13022c22125cb0d0aaa124419a824b1612116447c88b505ae1e6a142c403050a3d8237fc6ff13c1209e44a816c90232a9458647fd806a0df23f5c17f0f5d1fa6583870110a51be63e78ace8aa7154c56a86f889ab011c19684d48fcb1e1c311876903fe05cc25382f30deb191c08583e506f905960b28b148aeb15d45d983b88c7b0f7409c852e88472c3c53c897b0dea05cc5ea8422822325f431e8111107501c603888608fbf203456d40c18952030231ac635152103762d280dc8f9b05b40cc86988f570fcc5ac46318c6214ba3bfc8a71629155e2ab854705f5186e3b584fb13d1107621783570839175e54885d7107a186a3b3c94712391d2e55288ca8e8b2c24508877c8def110421481c885b70b5c16d8a23096e1bda04bc2af012e1a62176cb1505da2fbc4dd473585b22c5238bc7a90c1e05aa377c0ef05522baa372c77f0ed215aa1ffc455154a0ffa36bc29d16251b0e66e8cdb1046170442d41ed83da2c12322cb15111209fa2b3c2cf1112105228dcf6b16262c540bf8f99058a1f341a58a3482cb0d5c0b244c987ba1912138c27102e1123e582844d091d00a60688029016112ce25984d684ab12fc2b3424f849e0952146c4550519085e26488cd044a146a09bc137042d1aa65368b208d2f0a74584469382820c0233dcd4b0a6a0fe21f7c3811529031647c88f080672c0c0198b3b018907ce37281f287d70fac1f78b1e8c8b0d2c50f41319a7204c22c2c5850c2917e63b38773164117de3618b0e8bbb1fb451187de8b532c343f688b08b131a4c354883d1cd915ee42f8b02885b1fb4216457192ba1fa44eb88608a3b094428e44b98972233a2b3c9630b5114de112837c897308942c444ad855e0ac4542403380660cc4062448982fe2c1221dc8a9046d10ce442881087f3354c549403b807600fc02386cd09110d8e02585ba86b32c0c05c88fc861f2a944448a6885731adc582426592ca2c3a113c839159d082e50c8b06841336946dd420593fe280c59041e19cc2145454e4167816e2c32098cd83089e144207ec49902cd02de0f08b09016e155404c80fc800b2c443f28131022e001207ecb030f221c9407e826112c612fc03280ef0545078614e8b1283af089c58a41678ed62da2038c07110d503f61548b1281e7042c07e8644816f2c1407980b716ca2c3c0eb8167053a2c4a0b3cb09013a02645818963067614340f040b796ca2c3c05b844116221fb44f585fb1446059c1cc8b4081e703cc0eb8b65013a026458189630676143410281e1161d0816584829d162503ce05b8b65161e082c1048b1113d61fb40798b15013e027458985fb061e0ae20f0cb1301de1a644cb819b02da19a419686ee83af2c5422680b70412081404f8099022a2c0c08f89630dae075a079cb0f162227ac0318055154a25ec21d84c501e62c4c58b882682cf2c442fd8b4482cb2c5422683fe822b2ae458a40b7962602dc1b18365122503b60b6846d0fd502de04c8b13016e0d445b28b0f041208142aa8b1501da1d2c39f8acb15a20d6458a8b11154a2c0c4b181150e2e059c0b289e714d617dc1fc858d024619ec2958b0500c2235459e81e081db))) (q (ReplayFast.packedGroup 6 0x2c3a45dc0391195058e5168b0682bf279c583404782c6057a021c043008d1276021849c8aeb15d4583435586aa2c3a0cac195160920464088b1086930d2445d484f909e172a4b5c709161e2c0c5828b1301ee013434c48fd8e122c445878419160912b65898709161e03c458a84ad162501061618040814b017c052860c88232c0c20888fd10bb130442e47098e122c4a4acc4050d7519e65848e4b0cf1234e3d187808f0b1d8c3c248b58e1611e244bc9630609222e4db8b188193258c43440a58922258c21280a50191221e4388320864b12a4192480f872a1fa224dcb09101e0a8c16b849a8e1303bc14e8708902b39543e0c1e11d491c6e581895912e50a96582812105490f9e17583e68b8b20445ad459f998e007c36143ed95f216fc2e243d587aa0fb41e9449b8936167a25dcb0912fe0aea140c00b116907ee140881503f612ea268ce4b1612398428a8abc81532c4444a8b030d6a13ec12d89470b16035c47e806109a218a416c866b015225aa376ca0113a919e672a81e089d72b3427540fd8a72018c07e466f8e2e225c3cd45c799ba171c66d43239612251c1918072825f0b5c09781728c0f39844d88515000d172e7308ae50b95174672b8e690c6907b657d8006803f36bc0f68dac803b007c00e82b68b2f014402a875c8033005c00c82b68b27164c2cb86ec8b9f0a9c1a945cb95762bec45645b596260fcc1a1863c8ac7174458444eb9276221a267c50309d6158a25dcf591eb60a043ff8a050b690d7648a8f9906b90f9e38d85ca86a713cc445883886471d9c3e0825a82230ab423540c3868a0d4a054c0a90a7e150c5888323099e02a429f8b1101862c3c586811115390c8e58a86b505b22c34123cb15154a268a061cb05162602a458880bf0186066c1a582af05620ab456e40c3899e02a42608b1116260d2c07784a9017e06ac49585390aaa2c3458182570a86251c27d825b05221f0446483230b9e2bc442683090e16030c53c8606815302a4582421d94fa222446940a981522c3458a86b5099e2c4444a84c10fda222455289a3131212ec58182571606251c27d823b0b16020406b81f4815312fc2678b110762133c58884c10152060435a823b160602044a384fb0b16035c0638411092201841f38309043902a626084cf128e2c4c58686790dda2c0c588823b01021dac27d87ed158a2c0c12b84c111122a940fa80a9048e19bc1dc4ac58b16035c0638411092201841f382fe958703dc04b474b962a25ec196874a957312a43a2445788ae2122558c5d71d4905be6a9816e85bf0b7c34c40fd80ca03f2323ca0d0c8d091e0c98246929f1ad458a44cf92562c22228cd99129e2c12172cb0d05ca11442674a9d897a2b62123c247016e0862512ca7f11f1045658a8357022905760ae8a249527013454746d3928e089436987f886a70b04214835295132a443cd4527928621c42934a858a8e2a1244cc88911312a1656a89ec94f301841f3484f95ca213a456ce55115912ee25d88de935b3aec4d64a71853a2c224a7ca7f129d29ae53f8456915b19944564a1f88ca05da320ca671ed61902211c05500c6019c211402b960a005c015463f901618fa4f6c89b143d26c67268535045d25b6587848712d9267e6a588e102ee27b21e2c34b06ae0f1458743cb960a366422783ca92e326c458345c592e2235c2e2880292cf2afc3c88cc6909f2aec15a884e8b9b113c2e6494f9b42212622789ae888f2214206440b9422253c3c3896702e500b64cf802c88132c54542857887770eec58743c796ca155422343718b8213d42bf4023961a0a74584880b0c7e28845888371160a0b04166840908162c441ab802286e311ac582436f8e160dbc1b88849078d29a63df86d080472c4434c88bb02020f34011802f06f928d63b48b32945f0f9458c46c38a3a29ec4ea8e6114661b0c1174a21912a24ac5844a1f927a1ed2285ce570a15275e4eb8b0c8feb0f743fa49c9960e1ad438747c39446272231fc7c30c7d202658184bf101215ea50dc94710f51a5634a8b06902b3d645028f5a856f0adc40a4a1995fa225c3564a0390fe2ca2500c53514f522b655d884f112f20f473443fd9da223941fe446d912e22b217acb0908da0bd40b649ed8a6a29fa0d3c23f034d27a634c8b1293cf00fc02186cf124525b65878343024d1e7e58885ff10ee1e7a0b4c169152627d44b6851c8c3b187475d49e1853a2c4a4ebc95500e126c605f89b09377115c4d782371367113c48e4137839a22cc0b08d39198a32c4118813693532c0c66285b302ed05be549816f0169267619681d6835b10f40d645d9961a141c2ec469d816a117466346958ede111a247c8f70d2a1a720cac195091d232e50888ca8a6314c43c349978a3e0e0220ec44d02fe10724c7cac70ae525f63bc8b5092d32c4c14e80ef0e11259628e8a7a9197128446545d18f9e24d42e847df92aa1f7a498c2cb107e082a48ecd9714f523e65828d99089e368457f48f1965a05b205ac0b5152627d44b68abe91c322cc33d48dd9a7214d457b486d8f9e2a3436985fc87df19b41f741d584a2147c339838103a9213e7428a008f373a1455846ad9d0a1ab238bce831561162649885888ccb24c47374617909e1622129cdb904a508de6dc8236845b08b46c74615845a3642005c22d0015020e0418d8e8a3f) (q (ReplayFast.packedGroup 6 0x1143ca83c9122a14d400c80c914f62a4414941cb850a072a16fc26b1e6d0a4e4ea861d11cd0a3e586888513ad0a2e4d686d084af1c5c12b866e84b32bf450c82578a2a23b2126c6070c3d032679780c8806709340198b1304ae2c542a9829d1611095e3848b0f00662c4c126892b1612154c1a58256849b00cc5868885049a0a2c5828b130e122c3c1a58b0d049a1fb4019895512562c24406842b051e10ac1a58ad504b20caa147c3d9017e096420d428b962a2b5458d425985fe29e41858a23091904d67978135161d095e15782b106222b72126cb1300662c3412b8547049902960528a0d047d095e5898709161e00cc588834315aa0abc158831115b909361ec829d1611090658a8a970c8906862ef8978832f198c25641518d762adc364413591ca1efc321827701160912064cf3701910116357879511de0d72019cb0d1626011437780328153258c3dc8392806700cc1548b12814b0a2c2f2889312f100ce3848b0f160602040198491008a2c340528b15154a1ad44d1898916260a7458481350b6a02a209ac709161e2c145818081006612440228b0d014a2c5455288890c8a2b2c35a89a316260a74584889514fa254c4b082b1055e03bc09a84f90482065c58a8b0d154a1ad40a889a2832f06840cb8a8e84832c0c0408b1516260a7458482b1055e03bc16b8151032e2a3a0d0c5e50ed229f435a8873057a1b7c279862912f21a84087823f0499065e1a88b090332263416c84c109421e9458b874e82a32c544c48b09112a1a9c0cc8b5a826b2c14589870915262c3a093cf3707d223943df86630bb100ce589829d161203bc5868045014a2c5455286b5160a2c0c12b8709161e268c322888914fa2b445658769026a049c18484f9006604e41848889053a2c2415780ef0fda2c0c12b86270d4e2a7c0cc84c105260b640a88869047e128416b82eb145500ce1a8888916122a943f685950526068403088f711e61794019824b138a26f41f34135814a2c545818081161a2c4c15882af008a2a943f68b050e122c3c2ca8061092a120c547412785620abc54940a58e122c3c5828b1316060abc1588127014a0b3454740a5961a2c4c58282b1055e1c245878257010202945474127960a2c0c0228b0d0fda065c5528889162603bc3848b0f12562c2409a834b04822c4c0938b04848328d40d0c5db00e21cdc3d08b66832f1c245878b0516260ac41578197059a2a3a0cbc709161e2c4c1a582b1055e2b7209ac92b16122c4c1a58b03010204e416f8135144618f41ea805f059a065c20883f7088a1ba2093c14715bd03d645e880481cf139412e40c99e5e2c3c47287bf0c8609dc12e808b884e01e636588bd06da3d0a02dcf3711c901163848127160a2c4c587876906b21ad402d862316261c245878b110b6a0e9402287ab125603bc3d08b09024e2c141ac8b0d14fa222427c8963011628d439b405b8c4600944ba40458e122c3c5898b110b6a0e940938b0512562c241ac86270116051c56880ef055e1a643848b0f162216d43138b1302960d0c4958b09161a0e940938b0506b229f444484f909020aa4315812112c61da41f980450e122c3c58885b50c4e2c4c0a5834312562c240938b0506b2120458688890d6a048415489630ed20fcc2f28979046a1254087810d0d421a8c11f824d0b3a17540d0887100c2164c3f783a104821362022c2d7036e000c25a84a701920e843a787ef0fce0eb41d783ab0766121c506839d11be11ec02d8045046a125422985df051e039c4bc825900f21a940d088fb0c2e0932045cad1161a29f444484f9090218ac4b1876916220fcc1a1845514862a5c17788b70fde0ecc24e88df0bbe0bc44bc80f501160b5c20682a702e62f4c2fa46178db220e226cc39d08a61d6a1accb1516262c441a182af05620d6444581f286df39843558afb0c2d049e5898709161e2c442da83a5055224ac58485151c962c147588d39039a331c05a851f0ce6398458685211d360db47a28f6b1dba3cbc1b78b13079a049a1b7c7ab06de136434486ab080a1abc47786c70cc6097427286431ec6276448a879509a22a540128dc289b3073405a851f07010dbe1588b1107e60d0c226836f09b10d6658883f306862c54385881e824f1c245888b0d074a2c4c582892b1612051c34c88fd111229f4581805f039e02045878343046a252c18489470ff20d6409348159612392c40a44ad848a3d8c25646c991de245430dc6c713b2198c7b185d984ba12b632184e4874b1c245878b1316220d0c4958b09095a16d41f98b0d12d622245828963024228d41d28057094e251c30d43a5854e06dc22a82ef074a1fbc1d985d905ae293c0b9426b9da209aa31cc6391ec10fa61f486c893630fa47a948bd917a1b22472c8bd1ea51b867608ed68d7f3afc35f46759d7e3b5a128c2510ce919b633686748ce70944339400b801619ca331cf970dc118467cb866289cb3e5c308435f9f321b8213bcf990c21072e0e5822d039a354c28e89f51b16146454a889f15763afc76a8915117a3d446d089af1caa39a45488ea51d763b444728f371e9a3d942728a67001619cc3448617080a1abc47786cb084e09dc1af8fc2933b2b5458a43c586a20f12467c769119d123e479848e92e7267458a485b86ae216a3c2c785160d232e09c8b0a8a4f149c58447f58fea) (ReplayFast.packedGroup 6 0x11540ec426d90fa254c2e9426b960a214458782b10221093611287f6845f1b34367889516b508460b58d38801f003c58940e9960605cc07485070a7a240c19e41e394460b9c413400f801e0a741d041a39622288c4bd85ee832f288c3ee409f960e053c04f8210824b05341a4400f801e2c4a048cf37032d022e290815080871584583400f811608bc00780428117022c583822102822c0c49981791609022e007822f00862c3c58381e3045e003c5828b0302f2058c12480990f2e02441ed8e9b1a9632c469c851d1b8a14d46c183cb06b2362c4dd8e571cc239a431a8ea5089e3664663816101060e0454a85cb13a22c447a1893911223cbc1f7836f080a2c3475884770a42255440886bf1d761e5413e888f04c623d47b5808b0856008c0b681990a8213c441f807304da0e140b9408b9e5e32c430d808b084209ac2e3824c8123189c58484a91622288c58684770fda2a9408187de801f08bc583800f02820ac4157831312a1003e1178cb102c2360c04183591b8a0fbc1c08a9506de078c74d8405160e39846c58d4b1a7214d44e8851d1376172c0488b050796395c73486351d4a3dac587836d1e5e2c3475881250a421afc3ca8ebb1e8a098c13e835d0d8e27642358f63001e1b440f88f3704d6187c1668807107e0fea048c2e303c63a6c6a58cb11a7214746e285351b060f2c1ac8d8b1376395c7308e690c6a3a94582844f1b323dac6638b0302c2020c1c08a950b962c3c1a1822f11220fbc1b78405161a3ac429087951d7602440f681a30b8e09e4138435d9e5e0d72171c1e31d36352c6588d390a3a371429a8d8307960d646c589bb1cae398473486351d4a2c0c7b5816101060e0454a85cb045e0fbc1b78405100e18cc3708091960e2c141248b0f06da22447978b0d1d62148435f861f04fa098c13588bd1e6e022c4d887bf089a11ac368800f03e224640488195029e044213cc19f020e3934220845284e32c3c1ed882308ca09c44b6422f83c63a6c13c856d05c62c3c1ee8b07028215b47b58cb102c2360c04183591b8a0fbc1c08a9506de10146c58d4b06861b5c1e982b1118a25443d38b03198a02742d986ff02ee08bc1cd828a85c72c4422b8b030dde2c3213ccf6b160e3b7465881611b06020c1ac8dc507de0e0454a836f03c63a6c2028e611b16352c69c85350a3a26ec2e583d501322c0c66285b304f2395c73486351d4a0b8c7b5829d091a2c22171cb1105c612521eac47b03c63a6c65881611b06020c1ac83811b8a2a546c58d4b1a72147429a89bb0b963dac1f7836f080a39841e58e571cd218d4752829d1e863b747978e9b100e18cc370891513b20f5222bcb0702820ac446242e39622366425f8a231e8614d47978b0f02c2020c1f78381152a0dbc2028d4b161a3ac429088890e862a944b187ed0d7e3aec3ca827d11ce393417188ef13b2143404583d50046115c3ab84da892b2c243a18b0c87ab3d0c7978b0f161a3ac429086bf07a911ee23d829d161111ee65881611b06020c1ac83811b8a2a540f18e9b07de0dbc2028f6b1b16352c69c851d0a6a26ec23d829d091911ee5838cb102c2360c04183590702371454a81e31d360fbc1b784051ed6362c6a58d390a3a14d44dd85cb16062c141e582491cae1f0423d448d85161d0c586428b8b963b747978679161a3a9429086bb156e23bc48a828a88f72c1c108814d029e2c3c1b68edd0222049a145cf2f161e0db445e8f4513b23d8c758828a88af3984519859f018a1d72229c2a71299078e0f18b12824f3cbc5878b0d1d62148435787951d7623bc48a88e7024d0246583824902f202421d2c62105e9078e58683a51606115c582825f161a3ac41d28b03160a37146588d83198a36646a585b302ee078c22789d50a4239840b0808306b20e0454a8d8b1b42282457283ef06de09643578e571cd218d412b8795053a114a22bcb1101de2baa229c5211612201c3a18ea71d7609f41418f6b07420c221d2cb07160a05e41d2402d961e0d0c21e851d02ee34e4411846507ba00b20d7cb0f087a06ba1d0cb090f9e28441b341af835e0e82222c5390f22095628385ab04a910ce6a58cb11b32370c6c1853508ba167a213ce611b061744208c5350795078e29a8a7a8347352c29a86c2808712fc5868b111022288c05980430151049658684bf14460494021862101510246499821101220d6c08f81a303c50fee1a48916824b2c3444d895d097e288c55287ed008602a43008124832f26c41f48196845f2c1429a8456824b218c26d888f0bb6049434141ed9cc207b411743af93be2c0a1d6cb0704be2c341d783ac87ef0db447543e78cae1e921eac61f11de239c13d86cb1e6e196c534438596222a943f68a2305f20e120ddcb07044206ea1d2cb07074a058a1d7c09916061d0c588825f1609022e7978b0f1e6e26c43df864309ca022c12e434f869e1a620b5c85104de0134158816a82072c442fd868b0bfe040c32643ad960e2c443a18b03049208440a687431606013434c43ab8fda288c07781da874b05340a78289012d0d7635d835c87432c3c08483dd02820d0c4f483d3030622aa1aec26304fa0c221acc1610cf50cae30a838086133d145888b0f1e5e0db430d42f192c6234a177c4e504b90bae2a08432852727647b186430d76239c4778f3707d23d341fd42859e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aec4738f3713621efc36881f1144602fc4a484af1472114a03acb110b8a02fc278876f1349017623582cd1626214434c403b80760e8414e8b12807700ec0038cb102c2360c0418359070219cc6c588f904d20dbc6cc8da1160a113c7b5800f1cc2352c5878f2f06da017469c85350ede147453d8a0915ca096403a8edd161a1484062829d162503165848679128e12a412b83bd0d7603147a280e58d923ac43ca40c5961212a4240894711aa22243118a23154a080444a8a81129216340b68ad114da180411c86850fe60dd431b837307860ca44a983e102e501d62a38ad5095d017601d800f160a2c4c65881611b06020c1ac83810ce6362c47c826906de36646d0844f0d6e05ac6e18e9b135e10142e58b0d00ba2c2433c8a851d4a3b74587836d1ed6049a02ec29d162500ee588803b0fb62c3201dcb1114463d0c0038d8319620d646c58d991b422c14227800f1cc2352c5878f2f161a148444484d51022268455287ed098a17ec76e84b10b1a2b445658a6d00ba331c758803b1d62003c5888b0d154a12c45658ad11626268476e88110a423cbc5878f43196205846c1808306b20e043398d8b11f209a41b78d991b422c142278f6b1cc21adc6e189af15ca09643578075053a2c4a03acb090cf2251c44a82570b8a096c3ca84f101261b241f687fb084100ee69c85350ede188c4a4851d078e0a9c0ee8a7b08b212444a98a0900c20dcc340875910aa21346e186951cee096c44a803b086e2c2472684271186138c21985051d36072c753863305bd017658887ed144612fc29c8963018a218c08b84d302a612640b985f900e9001e003802b87420a745894007801e1e4466381c5196205846c1808306b20e043398d8b11f209a41b78d991b422c142278f6b162639846a58b0f1e5e039456a873f1dba370c4d78ae504b2001c1b68b0d1d62148435788ef02ee1e5448a88bd020e05fc12f844d04d600ac08c8e9b1a720adc29a851d0796395c7348a911d4a3aec4738f3713623d8c3688f5f0c7609ec02e861e820f003c0728ad51dba32c439f8007161a14847588b130f22331c6e181770f2a24547978e611b060d646c5816101060e0447c8d991b422c1422789af15ca19cc134836f04b21abc4778f6b061232c400780e515aa2b2c39f8007161a2224587836d1cc2360c1ac8d8b02c2020c1c088f91b323684582844f1b8626bc572867304d20dbc12c8edd0f22331c3c187931ed62c4c6a58aa510fe1634536871103da2c4c58783431b060d646c58d991b422c1422789af1cc2352c0838b1302d63a6c752829d0cf1041e69c85350a3a0f2c72b8e6915223a9c0ec8807020e09c20f6c1270b96095c74d802d084d05de7308d8306b2362c0b08083070223e46cc8da1160a113c4d78ae51a9605da02ec05d03d9001e00780e50e761ca456580070f061e4c5898b1114462c3444484d5154a1fb426285fb03ba254c22d817309ee104c0fe829d161104962e88ea481cb001c587800f160a2c4c072821108d60b343b78279024a1a62108c00f000e039458685211d621e4466384b108aa2a947a28211198e32c40b08d8301060d641c086731b1623e4134836f1b323684582844f1ed62c4c0078e611a9605e435b81191a7214d428e8a7b14122b9412c826d04ae19e42e882710a2108463b7821084f3003c5898b0f08d60b340118bc50bda096c0cd869884db14843578f45161e0db479787950d923b74542829d16110846587836d1e5e32c40b08d8301060d641c086731b1623e4134836f1b323684582844f1ed62c4c7308d4b1b861f2c4d78edd15ca096435788ef0d8e198c12284e50c863d8c4ec89150f2a05de2e582571d3600b420885d081cb2c3444487830f262c4426a8a23154a0c3c3f686710bf613145368a7303ba254c590815301de219a02ec271100d001e587800f0f22331c3c18bc50f26071465881611b06020c1ac83810ce6362c47c826906de36646d08b05089e3dac5898e611a96165c2e3869f02ee16145048ae504b2001c56a8acb0e7e1ca476e8dc30796395c7348a9104ae2c3475885210d7e1e5402e836d03b2049c0bf842b089a00ac108405d9dba245479788ef0a422c3c7b58b1316223d0c09189d90d8e3d8c3688f5f1e9a3cdc4738ebb1d4e0a744034007961e003c5e28b051626001c39e872b0d6e284c26e84a307ca042c3058087161a22244f7805d14462c4407785290686039202ec4b701de1e92003ce611b0632c41ac8d8b02c2020c1c088f9160a113c6cc8da1001e1e4466385c70b0a2824572867304d20dbc12c8d4b02ee1a7c2cb8f2f161e2f147b58b131b860f2c72b8e691522095c02e8a2316223d141b68b0d1d6214843ca892f1dba245414980071d750846587834300062c942438a1309ba0f9446041d9960a113c6cc8d83000d048e4f983ed100608fc4a0826c81cb14dc3b340079d4a3a9c74d8211000d01767308d8319620d646c5816101060e0447c8b05089e36646d0800f0f22331c2e3858514122b942cb869f1a9605dc6e183cb1cae39a454882570ce609a41b7825900063cbc5878bc5038a3dac5898b0d1d62148444486bf0f2a27bc13182790ede241c49781231dba24540728b05164a09ac0f4805d03b212c2072cd3909ba181c0728ea712463aec01183fc84f32c3c5888811154a12c4011892283b3) (q (ReplayFast.packedGroup 6 0x54c5848b11121a1d0a0dfc4b5091506d60a4862706c106be1a5841a82ef10ac589834b01ee106c1668698807719e401d415396262c3c0038153162a05dc16682cb05622a3c5824177961e054c58a834b08561c1420a416b8fe22c4a0a9cb13161a2c0c00387f116122c4444a84a90ede2c9c2e2406f9d62213c03741519b0634e40b48d8b03a2360c29a89ba826b360c66380b51b1636844d7801e826316b434784b28247020c339406f9caa1e54734891515222a0c03741199e5e2c3c4278e550f2a39a448a813513b23cdc36588e706be3aec1228ea504ee2a44321801914b9045e37a8978820f141c1df41038cde1afc36485210f2903ae1668930800f001c1548b1281cb2c242548625074903261b986471641027e0cc81e2812316642f8407587ae2c52037c6bb11ce23bc04840439962147403780431a7101be65889a880773cbc74d884f1d4a1afc75d88ef0dc2245406488e711d100ae5838b15058a058c16682cb107d001e5898007053a0e82003cb0d0a4232c40b08d8301060d641c0802b1b8a2a54730806f1c96227c1f7836f1612145457e8007161e3cbc6c58d4b160a3664227803b1b4226bc69c86790a6a147412b83cb0d76201c7538ab704c614845848b15160e10647588b111d761d0c13e8b0304920264589851b041a027c156406f853a2c4a01dcb15160e061c0da8b1303a606fc17f402b80560e8414e8b128057188c0038b0d162600ec7b58b090a2a398465881611b06020c1ac83810ce6392c34486ab162a2c3c1a585211b16352c5828d9911f2113c17f83790356368444f8eb108aa2c4474d8afd14461fb426886af00de2c240038b0f162a0d2c1bc8b110e86331c58187ed144614547308cb102c2360c0418359070219cc72586890d562bf47a182ff08aa05fc5af8d8b1b4206ac22789470a42352c46386b7099221dc6e1861301de1f7c3b38edd005501be69c85350ede12a428e8a7b0206282433c8ea50a123b74406828e80770a74589402b9e5e1abc4778e4b161e39844d78e550cf239a412b8045050a287c1e4400f95fe26cc12940079626003c7308d8319620d646c5816101060e043398b051b3223e42278da104d20dbc0038b03198a16cc29c87910b0a282457282590056217c01d8b0911aa251c2a98b0d0e4a258c3a1833b1622143412f807514ee18fc03784e680eb2c4c588825f1d363dac145406f806205b201dc29d162500ae007800716061e4429c84bf00562c2446a8b0d11121c8c4b185af0b620cec286803b14ee01bc44086691596163419088e3143a225a01dc02b1612001c5818b0d0e863d14588800f0a721e4412a87250a42154c76e8e611b0632c41ac8d8b02c2020c1c088f9160a113c6cc8da10b6633142c28a0915ca19e412b867304d20dbc12c8f6b1626352c5878f2f11ae05447528ea71d36201c4ea8dc3035e14d4098402b853a2c4a003c00f000e1b3c366802b10be296403a8b0900762c32062c961095501d614e8b128057003c003802b00ea0a74589407596122c34037c6cd0d9e18fc5ad402b9cc2360c65883591b160584041838111f2003c5898d99160a113c00380c515ca19cc134836f04b21b343678bd1161e3cbc03a8b090cf223541178257106a2c447a28b0d0a4200ac03740c586b2362c6d08d4b135e28246e182b91a7214d44b24075853a2c4a01dcb5b0fce1272015c54712721682003cb05001e001c1a8802b10be294451e8075130a260c3b8889d00762c244a387cf08da2d6a03ac00f000e00ac5868a3d14a2217c5828b13161e008c03a829d162501d658488d5128e01d45878b130d6e017458880bf0ede152203ac76f0c4612a41de82d916b62c441bb80eb04be1374229403b853a2c4a015c02b07420a74589402b9cc2360c65883591b160584041838111f22c142278d991b42352c0158d390a3a14d453d8a0915ca19cc134836f04b2003c3b78007161e3cbc586852100762c2433c88d5128e12a45428257077a0b645888f4500df0db435d8edd1ed6039201dc29d162500ae0078007160a2c4c35b802b007626144c1825b0d2900ee0158e611b0632c41ac8d8b02c2020c1c088f91b323684582844f001e2c4c35b8dc3135e2b94339826906de09640038f6b161e2c34290803b053a2c4a01dcb090cf22a1412b8edd0d7600ec0b5836d1d363a94093403b9612251c00788d50a422c444088a23130e0b6412d84f1012601d47ad8421138201ba015c02b1cc2360c65883591b160584041838111f236646d08b05089e003c58986b71b8626bc572867304d20dbc12c8f6b161e00ec584867904ae03140b5836d1d363a945868a851dba049a062ce611b0632c41ac8d8b02c2020c1c088f91b323684582844f001e2c4c35b8dc3135e2b9401d867904ae2c244a388d5161e1e0c3c9867304d20dbc12c8007162226244c382d904b613c4586852101261aec03a842100e61dcc0914075950a3b747a18f2f1ed62a8c364403b853a2c4a003cb13000e0a741d04007962600ec42f8007196205846c1808306b20e043398d8b11f209a41b78d991b422c142278f6b001e39846a58b0f1e5e008c5868eb10a4201d414e8b1280eb2c247258515128e2a1444f8afd1dba1abc477807504be0db474d84d10f2a245445e805d1a7214d43b786230952147453d83bd14122d6c33c88ff1d4a) (ReplayFast.packedGroup 6 0x854584809d16062d4a05bc47103f9005e00b809d161203a408e8b09013a03a4254876b164e02dc0748623002e02745848b1312fa2c3c586834b146a046423c844d1609047658880bf047504663b5807509f6251c24f8a7d06fe210403b81a0816f005c04e80e90ed604645848b0d160a02dc582811d089a2c3c1a28b1308f2251c42f88590fe902de588897116261d0c0a080b716050476589803b0582107458240e9823202745848b0501d22c4408e877902a22c0c105862703fe2c2408c811d013a2c140748b1116260544581820b0c4e005c1d68779144613ec4a3885f14fa0dfc41c81291192037c40e817311a2076a0a9c7ed05ae1f0c3e641518e862c3208ec11901d22c445828b090cfe2c0c3a18b0c81d32c1458380170232027458480e9160a2c2404e867f16062d4a074c97d0ef212a458780c309f6251c42f8a7d16a602841bf8467107204a44648b03066e037c31381ff103a05cc16b84b70b8601f45864057960e2c0c25f896301d22c4c08e82c108fa2c3c31f82f10546015c25285ad037e194c32f865909da133208ec963007601d45878b570f4503a6028806501d103965118f5b11ae26fc0ed407d867e1e94513823e80eb251c44c4045894a072a01dc4fb0239005e0778016805732c41ac8d4b16122c443a18cc7160621b474d834b0a2a3984725816102a20194271807d1b3209444cf832b1b421a2457f86ab080a054c01d89af0a6a370c4588266802f2c2400b8b0d162600ac078809d10da01d458887ed144601140b48a34808b2c3408c807516221fb45848a2303b61d0c6638b03002e03147a18b13005603c40728edd013a21b47978521128e3a6c1a585151cc2392c6588161160a3ac4022802b02ee2c12022c3590a3e19cc0a8806509c601f44cf8f6b0a321a2435584051b32368457f84d1007601144d78ab316be3d647ad89f31b8601c420689f90d6e254c54586dd0c9505a65598877118d054e1298a0900750546153894709f61c640b982cf15e2181203ac02b00ea2c120a5cb0901e2251c04e84fb06961dac162844d04660b3414a897711720c8c0cd8698828f110430240e58a8e0f62015c119161a2c3c584809d10da00ac589874316062c1438a804d06ca1a62071ca230fda17bc2fd835107fe2d12015cb09013a2c3c586886d0af22c4200bcb0d0232398458485151b8a392c6588161029634e40b4851f0ce627c4355809d028e2c1c58980f11d3621b45a980a1080a2c0c663878d1a9614d428e8a7f0a322a54268802b16223d0c071880d1ed63b74758801702a200ea071cb0716262c240a5809d028e03c40508b5316061e3408c802b1622288c58687ed1e863a6c6e28cb102c234e40b4851f1a96147429a8a7f0a322a542688e610a2a392c33989f10d5610143bc84fb0476251c436834b03b63dac00b8edd12aa0bac400892706d603940718441062210520a8c5c715cd005e29086bb1e5e3ac43ca8263002e1142015cb13161202745a98b0300562c120a5cb131612027410a8b53160500ee730803a828f2c3c584809d12fa2c3c5848119013a2c4c582867f16062c3443681650e862c42072cb0909520bd40728b4c828b1f2410e413599620d644cf8a7f19ba336c41185c102e9049e23a8b0e82330aa458940f589de0ce200bcf2f161e22b408c8795002e24541e480f482470fdc796411d90be286a06dc68b0bce188c59840b7844202dc2ae409d81360e82021ccb1008620a43f88d4a813724ac003408b89220cc4038406f8d9e22942bb4007961e054c045800700de16d404d8a2907be036c589409b962a0d145838187154e0b340a2408b800e022c0a985b5161d022e582844f1612027403785531dba251c2d98b0f02a614547258007196205846c18123010634e451481d316260f040b483df1b3208247a2834307e60aa407b8d8b1ed614bc3448e611b4223e40a4814b036a1aac44f8dc30b1e2bf44d78cc50cf2026c12b89d5100e3a9c587836d1e5e04440458b0c81c314ec4f6409d800e054c5878b07162605140a4809d030a269a037cb1302a6001c587806f162a04741a18699055e0ac41668adc81b72c541a187ab029626dc1578adc80df001c0a98b0f0b6a2c347b58b090a2a05ac00382a91cc2392c65881611b06048c0418d3907021a2435581d91d361014587815306da3cbc54285211dba036c07087ab0292370c54a806f000e054c58780e10f56051c0a58111160901be6cc813500dd03860b58b0903b212a44a3876f077a0f9417b8629073e03bc4448b0909021dbc0f182bb1542104c4f240db9ed6001c0a98b0f01b605ac5688b0903b212a44a3876f077a12041f282f70e020e7c07781e281b71eac0ec8e9b02d6001c1548cb1198e05246e1815316062c242408ad10952251c077833f01b6054433c8ea502c2360c0418381152a13440a38699150a3b7428a8e611c96048c34486ab080a2c3c1b68127000e2c0c0a982a481b7337466d888901b603842e4847312da08fc536824c83c7222458484a9128e0cfc3d085270576114c4f285bd0d5107660038b0f1606076415f82b115262c120eccb0f000e2c0c5618b0482d7001c0b58b0283a707dc5848895128e12a43b7862b12fe12041e083bd068e0b640b685b10b5e18a42dc82d709321f8c3e4845b06ce17d45068b2a839716b40df4153961a))) (q (ReplayFast.packedGroup 6 0x1be1d389e280db2c3458283a1161e01bc1ee8b11068600ac58488d50136005c58a80070d6a188c35b82e10d7a057c05b8b09055214547308e4b1962058403683590a3e19cc6a5832b0d121aac00b8b1500560e84003809b162201bc35a86b71b862a5444f8afd1ed628c46638b0f06da3d147978edd005a028205bc7930c4612a43b5894714fa13ec4448481042e210459b848f0bbe2834327402d9b3200b46d0843a80df2c34582806f16120aa428a8e611c9632c40b0806d06b2147c33985351a9634e428e8a7f0a321a243558a25113e2bf46cc8017162a00ac76e83a11e5e001c7a28b0f16220db47b586b51462331c53e8645048212041648aa10226283456b812b014101be58483a1000e08ea036c02b1612235400b8b150742001c5878b0d00de2a9406280b700da04e458783dd0f5501b64088b0512e601b416c406f87422c3c58885b5160a2c24588809b0242005c58a802b0742001c35a8b490ed62c3c0378b0d162a1ad453e864505920a340898403145d02de58a86b50ed612a431183e312e60cb44c382d90ade096c2778a7514de1d842c08943019101be31184a908c612bc517866080db2c540cc806f06a201b2050ce4b1caa398444f80751611026e1d08007161200ac1548b0f002e2c5404d8b0d013b0f743b58b030a721e443a18b110686232c04e83f516ae18c41a0409d960612fc3c88539072a258c44b87e10fce1c04404409b80562c0c1d080070f222c2407e8539055228d40778b0d160612fc39289630545025e1c8874a80eb3ac458681e1020501ce07b8698805700ac04d83a080af29dc292402b802e2c54584802b127a2c3444d8b0500e601d43bc84a901ea015c55280b3012e03043a180871606189c0b140978fda24f43bc84a901ea2c1c29e853b160609240ef82fb0982189c0fa8371010d015e584802b127a01d43bc84a901ea01cc4068b05161a015c5888097160a2c1c015853b160609242a28b09127a01d43bc84a901ea01cc406833f002e2c540d48b0d1136155c313808709ea236c2df85bd01be02f41908458812f030458983430e42021c313875702c61f9c581871d097e0c9c58b8896810f1de40ff8955101a0b5c3ef836b17421f9c151816d0bbe137203acb0d00e62c1458480870e4e01d2043cb0500ae2c1c588813b162615b448981ba80eb1d0c581407385522c4a016ccb11a9600b409a4043928e03aa015c02b1dba015c6e28017162a2c24658807316263dac03a8d3911ba1de429a8b0d160a010c54a808716122d4a043cb0302c61e2c3138d4b03fe3ac404b8aa50756021a04bcd391962147458485151cc2392c0b088dd0a3e19cc4f886ab113e2bf429a8f2f16223d141b6807708a1021e3bc84fb128e22241bf80eb082605ca03bce4b1cc2227c72a86790205010e65881610a3e14640218a7e80eb2c4c584807300ae2c1c5868b050e4e2c0c3a18b11027622fc0dd407385522c4a015c057160e2c24586897d162605042b68b0500562c0c03982a9162501ce3a18b110c1e244c0dd406d823627a202bcb09161e2c140158b0316a500ee473852080571c9c0b186271035005e01d802b013a015c00b8b09146a2c34582806d14a2017458885fb09a901b6584809d00ae00ac01d806d161a2c4c5828a3504ea21b41bc8b1114461fb40b4406d80760d2c589403b96122c3c04e8b0d10da00ac5828b1300da00ec0b2406d81c62c42015c09d00ae1dac00b8b091626025c1a58b0d00562f445298a5100e6008c03a806d058211e4582844d162213542e28a2309de13a416b807701de0b6c3d283350ce20f1a03bc4a90b0101d601580971626005c529805716120274586834b0a7e1d3405f8b1100ea0b0421487d7160901d64d584c9023101ce1548b1280db01d427d894700e500ae584809d00ae2c4c04b8b0d06961dac07884fb128e021c0508b1100ee025c00b8b051d622c2458980f1128e027427d8057161a1dac2a3873b0e9a3b74015809702ee2c12015c06d1ed600aa043c07303fa021c55382cf081a22a420940a1960a015c5898097161a03bc0a5407785522c4a036c4a500da15fc03b8298812f2c4c04e80570ed6005c5848b0f160a2c3404b8ad114a22914565863f014202dc584809d16262c345828b0f10da0b0420e40b7962217143f684ef016e22ba050c86d058202fc20e8b10812f2c24587809d161a21b438a8b0d161e02845828b131612027443682c1058a03a41b28b09012e21b2074cb110e862c0a050c2a916250266494892105b5021e153894709f61c640b981470acd015e00b809d161203a4582805714aa28e4043872716a62c0a043c5e509521de458384fb16a6028407d8b03066e189c326403b961e108c01d8b110582107202bc11d1612015c254809d0ef22c4c582801701d229145288a5314722c1c586808705522c4a043c023010e189c0a6814f055a01f40618b11102205443f68b03115e02641d581dd09220cd4077869902a6017c1b882a0810f082c5818b5280fb2c242548779135601d427c84fb128e0dfc04385c300da284c40e883902b201f208ecb09013a015c4be8b0e80af2c34584809d01d22c143938b03023a1d0c588844d01de015a08ec2a9162503ae27d82a7028903a65828b09013a2c4c58380e906962d4c58180eb154d03a6074809d161225f458740e99626) (q (ReplayFast.packedGroup 6 0x534156811513f62c4403f80ef053a0f4434c8b0915e22c343f686ef03b62c0c0e9815b00be18340f080a3015a0c5442e80cc80ff2c4c0a78b05003e2c540c9814d022a2c4458682af0dde01fc58140c388aa1b12043c8210cb20f9a00fcb05011a007c1118300803f2c4c1548b05003e204c5814045829a010434c401f810e007c3a18b0c803f3d1458880870a2a37145828b13011a1a4c69c81cd0292352c29a83f903aa0cac54a836f1cc205340a78627008a3b745868eb112c629f4290888901863a6c27c85e101c20d0c0838249039e03bc14e82af1c9613443d48795043e1b9448a81ff05060b5c00f836b055a1f5c3f7831903a1007e74d8f4502922c4c582808d0d2606ec6e281a1003e2992083c1490c4e021c7a280c301c237145828b13011a1a4c69c81cd1a9614d41fc81d506562a541b78eb1161a148474d85e116221454730814d029e011476e8cc5037e172c3ca891505060a7472587c714c63aec4738111034103866e28b05162602343498d39039a05246a5853507f207541958a9506de3ac458685211d36178453e888909f2011476e81bb161e3cb458e85eb003e284431f87cf11de172c10583bb0f2a1ffc48a812714a2291c3048467036e03840ff89ff0eea0d4a061cb0d0a423ac458880870a2a37145828b13011a1a4c69c81cd0292352c29a83f903aa0cac54a836f1cc205340228edd053a392c34c889f0082045c66281bf0f8e2a240ba8915020e030c4be81ae820f25f458740e183ea07c2043cb13053a2c22022cb0d008a0aa45894045808a2c141f1808710262c0a043c16915d6205c054404596260aa45868b0510262c4458281b516260d0c07089291242246c496808d0d262c0c25f8217161206243bc84a9072a041c043862717821d5c022831d162e0c9a043c18916060e540838086842f0a7458941b5960a2c4c0468693036a25f458741b596120a7458940e1961a2c1440981b51612038458141b5853a2c4a03fc07f053e20fc19b414b9d622c345448175029606d2004caa1144e00220d7c1af162107d64c181f4842b17ac50889350f9e078c3af41af9e8a06ba109c885126a28ec0b041bf9b322c140df8848803f26bc00f41bb9b322c140dd81be84231804341420d894e2112105c4a70d1e1ddc0f141fd957e0072082c0d1019e04120d7cb0f1e5e0db40d741f9962a064c0b241f79606257457441f1942207c403a41f5942219a40f8c7570942292203ac07502d9074e4e181d283db035426780ec83c7129c32441e1926a111a0eeca8d126a1f3c3a041d9807a03b20e9ca3500fe09240c983370dca189c0ff416182c210320e8c3a3083d072e4098b02837f23846a58d390a6a2afc52f41bb902633120dac915035f23bc093413b9d7604ea0a4cb13029200cc0468213126e060c34c413b8cea09f409d41a98e7e09fa0d1c83f060104ee131812793b222f4093401980321bb2073c1191d761e5447788e704fa016c0734127827204ec17740e78342039c7a1836d024d039e1f480e68343220c365812104ba1394091c139028a048c3d940e7824204e407341959ebe048c31c4191922a063e4ec81388247048c797400b845a002a0bbc615001500765358849123a08da00cc01d003207e20bac7950a4105be251813082d7255c255416992aa17720b1ce610226045c57d87c6820f2c0c2d581068237142c55841038206266c08d41618a1e0a520afc2ab054e12e2092ce61024905661b68f430f65055e26d8b9d0401054e546840705290546153869b091d03c60788afb01e9052e758811a801f29ac007402d9622068c016414791c222cc0b741459eca11ba09dcf630c2104e67b1846e826b3ce47a6412b9cae1992094cf6b06bd04867b58662823b3dac32a411b8d5a1afa08cc4050d7d045e57e86ae82271ab435741038d5a1aea07eca7f0a3103ee2eb879a81eb175c75340f195223a9a075c833022d038e0718b1081d30aa458940a981522c3206fc1af1629036e3b780da81832a94559403d807a22ea05ec26906dd02de54a83ef06dd02860308194813723cc4a98941156901f612d858680ef211c00340758d7223fa036c8171095010e34686910a6100ae0ab8328800f2c14589800702fa05ec34c4017831e06444f44007962600ac0038017162a2c245428b0c805b1fb45528b0f07ba288c17c887702120c6a003c02d00560e84003876b002e2c5458484a907c622545938b5a805b2c341d08007005a005c5848e9b160a2c3c588836d1e8a01b47b582a9013614547308f2f1dba392c6588521008616d46a5835906560a0434486ab080a1adc6e18a9509a21aec3648eb10f29010e00b8b15111229f40158b09146a188c03e402d961a026c58883a1161e0d0c1b68f45002e2c540158f6b16120aa428a8e61000e3cbc76e8e4b1962010c1ee85b51a960d6419582810d121aac016804301361adc582402d9b862a5444f8afd00ee331c0168e5500e901de35a839512c612fc42987e90c621f9c405870680870e845878017162a00ac58482a9000e1ad47978edd146a188c0218b090742001c036802b0ea608ea021cdc310a6331c7588b090a2a39847258cb102c2237428f8673132e1a243558a95113e2bf429a8d3916220db47a28f6b162a01dc22881d10b8e138c021406d80da00ac00b83a1000e2c3458a8aa50c89) (ReplayFast.packedGroup 6 0x1fb407686670ca20dac0158ad5159a06ac15e8b0f03da052404c402b960e03b407c80d5101a1ed449d882f105a20ac15e815b160e03e416086b512e22ce45528763161e10c442d802a82b706ac58781ed02921df20aac2c1083a2c420a9c2a912aa03a44068071002e2c1c0a981690756288c3f680ed047a2b540d58b0f072207b43c084ff0bf626541e2889c82a70b0420e8b10829313fc38140ed817e15640d58b0f072203b209fc63f00462c3a093c07101d2005c58380330c461da42ba86b5030228d44aa813f01d2005c58386230ed2049c2ba413f910a08545878213062227ec4a441278d661ac435a81ab08022c3c0ec8b1080e30aa403840c99d8e3b2422f89011212082c2538a170191044e08b82b5022501c65868017160e03a43c1812714461fb40ef8671101a25541b5887110e601c409f8b0f069612dc3c98149126a221451f840d146a1b4c3fa4149802e2c1c07481270f06288c3f681df0ce220344aa836b10e221cc038813f161e1e4c01581aa8187392c061402b8fda25545118b0715aa25c444d888f07321db4015413f89d605744c54071802e2c1c074812700e225a402e8b0e82632b5405f858280e320344aa87ed06d621cc43881df0cba05a45118783178a28d43b489790bbe0354038815d159a119a093cb0d055204c45888017160e1e4c3c180e909d62a340ee812706ae113444e413186222c3c5888357089a1faa093c7cf110a20344aa89dd13720ca415988f3091e287450581a5040a2b6a061c8ad0f8e1e5453189151d76239c0614111853a2c4a07ccad302d5030e141888307d2030a074cb09053a2c4a070c91501a71b1c4ec80c38252030a066c11d019900ee01d8b0c819b190412e40c3827209dc12e40ad82d21bc43b240a1926a226c2ad87b481372c2452b81730f3a251422d405f961a1fb443084bd07c62a940564041853a2c2200fc77b1611005e58982a900be2c1400b801f1626270c58180a116121d0c586401f96260aa402f8b05002e064c58980c316120ec41a58b0d16be026c5828b13003e005c02f804101862c241d88b0d02921d0c07780cd146a288c3f681db055e2c0c1a5808d01a60b3455540d395e20cd420640cd87622c343a18b0304922c4c1a5819316be28d45868443096e0a9c3f68a230ed2188c0b082e50baa251449f837515362ab406488210495030e14e8b1281430a74589404194461da43118b0503260c7c0fc81ab05822c3c2f5829d161225e41588b0d0dde1fb449284431606195c02080c31315026e58982a900be0f8c00b801f017e1ad4510809b053a2c4a04dcb09146a06240b6809b146a0f8c18f82c101de2c3449280cc813729f442f84f30e8e20e4586807594461fb42e788d9096e0c1202fcb05002e064c5898b1100be1b5c58480a1160a005c0c98b1300be050404682290432071458886d713862b042268357003e01d40a980ef01362c32050c165058a2c3444682cd05960ac409f85fd161d026e42f8149160612fc58484f912c602840118b57013502865818963029212fc5848141161e1be431f8aa909962c5c08385e900fe15ca04dcaa9099501fe08780f90d0d01d600b8b131622097c582405f96260aa400b8b05162211340c98b1300be054c00f87690c460d5c03a82c5161a223416682cb107e01fc14e8b1280ff2c2451a84f905ae03bc15886990a5a042c4bc82f30d221a343c3840d054e1f243f08945127e17d41b5881902aa2c0c22c8249014101d65888b13160a007c00b805f053a2c242408a3501de217c226819302a61da43118b0d09f20b5c22984fb0946026c34784b71072135c3d288f70b86289c064405f960a2c4c588825f002f2c4c1548b0d162a017c53e801f0d6a2c14589808d0292222403a8aa5048e15bc0d487530ea201fc58487431606034c1148141002e1572069ca2314fa28d44a481890b9e0b6203fc29d162501d65898075161e017c58a888914fa01fc27c801f160a023431180e1045205045ab80170aba086406980ef16061a2c17840e196260a740a48d4b1a72073433d832b003e01fc51a8535162201d4587836d1e5e14547588f4500be148474d8e61162a0a0472586890d5617840748b15111229f427c82d709520382074ccc7157e2894268879504c6049c48a8a851db90386098845280eb017c58a807f003e2c1458986d701de0abc15887a90f9e18fc4448a7d09f2023450880e901c20b1c114855d160612fc4b186e30c560a8c3348074820f12fc4b186e3093619a42fb816c81c31da431187cf111229f427c80e1081503a63b486230f9e13e40a0840b01c323d43fb407f96260a74584405f961a2c4c582805f00fe1d0c5818041055e20fc2af40cd8fda2a9451181c7015b0cb403840a39136275a03fc29d1611017e03f805f162a007c5828b13011a052431180ef055e0ac43d480a3045209cc2ae821903122c0c0e284bf12c60ebc295847f16ae1434587866914221bcc25488ce81472c1402f855f00fe007c58a8b1100be028c0a48a3501de188c5898b030f2212fc4b186fd015a0d0c4448481019a0f9425d40cd8a5e0fd41f88789110e1eda056cb0f0ed20c92051c29d162501fe589829d1611017e18f801f160a2c4c046814f029a081c1448925008a1a641b180610675007e074801f162a19dc582801f162a064c589808d029e)))) (q (q (ReplayFast.packedGroup 6 0x106589804101aa2c0c028805502de0b5c4f08b08808301dc04680d500ca2c3c033804105960b3441f8b030cee2c3416682cf01ba111458280db16220d2434c40db897e2c3406081970891010606a8b0300ca2c3c1a581870f5e2c341548b05089a2c443a1804080cf01dc0128b0480cb2c3406a80df00ca098406d829d16110196032806701de0a7455c8b0881bf2c3403b8677029a053c15680d51606023406e8963097e0cf4030818d0d3103760e2879105d1035603b80d480d32c245878a1104ca0c5c2f3806881ab2c1458980d512960abc55540d585960b3406a883f1625024658689550fda16a42ed809081ab157c58240d3802e360c582855f198a22cc0418209089e36641118a9515fe37143aa81670df62382066cb050446053424986eb1606071422580cd16220d6c42880d3029a060c49b862302162c0c25f80ef053a2c2425481e301e62924398874481a728443e940cd8446124c58186ef161902de1c080b6806700cc01e40b5816a352c29a81fc81872c245878a7714222c3c58487cf01b9003e6c188b3010623841c08d4b1a7214d455f800e81332afc1b08cc6806b231c01a87f4811704d40a28195019900ce00b8033160d01fe1a58aa680bb10ac06f403d96260a740034031960a005c5838033161a03a40458b030e862c441ab8f45198a23844598eb10a2a39840158edd1a96370c19581d5152a1aac01e8a3500fe3a6c29085e101322c34045803d00fe03a400b8b0700662c0c51a8743162212fc4b18791027e2aa42618a27143a03bc02e8b070f221ad421c885f0dc62c3c2f480310a9628dc520878514a208fc181883700ad026604c811109a102663ca89150506030c04c8143136a0abc0f940c3961e3cb43de80d280ff03a400b8b0700662c0c3a18b11089a12fc4b182c1018604fc554870b10b611f42208b0f0bd200c451b8a5100fe169a01ec0e901162c3458187431622038407485151cc2005c58380330116331447088b31b8607543558d4b06562a545868b030e863d145888eb100563b74071836d16aa392c06a8e9b0a4213442f08795122a0a0c36380ed01d22c3404580d514fa217c27c82d7002e2c1c5818743162204fc02e803c81db3cbc4ec8139019a3d7c3d988e71d76298c3e3805d037d038e00b8b07161a022c58180e9027e1d0c5888357161e0a740718b0d160603a43a18b11089a2272071c85f0f9e2bb4508810681c3030c20c8eb11d3603a428a8e61002e2c1c019808b198a23844598dc303aa1aac58685210bc2352c1958a9516061d0c58883571e8a00ac76e8b0f1e5a23bc14e84d10f2a03b407040d5960603a43a18b11089a038a061c70b02c9022e7588b0d01d21454730802b1dba005c58380331a96370c582852101aa043c5888f430e86331c45988e10656075454a86ab011606ac74d85e101860a742688795122a0a0c08682cf0a3504367588b0d0a4203a428a8e61002e2c1c0198743198e22cc6e188e103aa1aac0158b0503563a6c2f08d4b06562a5426887951dba245414183dd0fda288c1a5810d01d221b4586410d9e5e276403c812904ba09dc09c8f591eb627f427d89470212057c07781da81873ac4586852101d214547308017160e00cc0878b110e86331c4598dc311c20754355802b160a035404581ab1d3617846a5832b152a06fc2e587951dba24541418f43021a3a6c58685211d6203a428a8e6100563b741fb8b550185043679789d900f204a412e8277028a1ecc4738ebb14c61f1c14e8e4a8117005c58680e9021e04fc58280d501162c1c58880bf14fa217c40886b510f20624528816d09aa0d4c3a385fb00e9022e0158017160e2c4451187ed102203a409f8aa5017e04341ee885f06960a7c34c808b085203e407f88770705043653e885f005603a400b8b07146a188c3b4848110f227240c480f915a20432087c0d5160a017406a8b0508323ac4586852100562c1422680e31d3603a428a8e611a72073400b8dc3160e00cc33d81d50d5617846a5832b152a1da43118a3506da3b7435a813f10be29f424084f905ae00f479788ef16aa392c2688795122a021c45e87c714c63aec473805b0272047412e86411ebe1ecc7a283e312e202fc56889c9031204363c1816d014a0d4a043cb070c46370c0df8853198d00f63b48623146a0edc01e85eb094e25e42e78899010e178a071c34b1169035607480e3161e2c3407480d510d9038e1d88b1081172c443f68017160e288c1c8802b01d20a7c557869901de1c2c248836507fe038c0e38291011503e655780ef011503b6582848904662bb47ad8f59140e03b206acb0505821072038c13902b20512015cb05162600ac586404392f20dcc48780428057005c5838623002e2c1c01980e900e2049c01580d5161e045415487ed101a2554511886b10e621c458381df096e03e41a5831115e207842fd89930406043c0868131160e2a6c52583290eda15d2098c5ff02622b340d3824a82631fb44068955144621ac4398b070262077c25b80f9069602644da8b2315e215d435e81e10eda0ca411f82bd153627da08acb1101aa2c3c02e812681db284446784a70ffd035600b8b070c46005c074802b110a24d438980710daa221449a87130db615d204ccaf305621c2c08a402b81d2005c58382a9101a25540a9862f0c5a055407c81df0756) (q (ReplayFast.packedGroup 6 0x2b61c98b14814f0e6458a409f87c62c5204cc32d1629024e4508b14811f29bc58a408b84362c5203fc8a5162901ee4bd8b1480cb2b2c58a406395a22c5202acac9162901464c48b14809f01fc58a403594c600ae0158b0c805f2c1c4b38098800f00bc58180ef000e001401e82a9055e0a741588b09049e225401a804f112a00d451186230902001c002803d031212f439e8299160a1a34555894b161a229c3d280c50ade29b4194404f960a2aac0cc8a81161900d63a489da805f0a7458488950c560d1c154829d16122254077803d160a009441d862314461e4425f805500ca152c5a18201092e04ba003c02f16261d4439f87330ea6288c027800716022c345528889006a2c240c487431606014410082a708b2223c0308491055e2c143ac809f1555014658980251609001e01a8006809f288c4a48b05004a00f201ac29d162500be1548b12800b0014589402b9d621484530401f80f60a5a002c005160900764088b5a800b00740028a11053a2c22002c01f16222c34552801d00822c1c21a897b017e03bc14e87c516121f3c002818914460b1c1a3816d0bde024c0b940218d9e13a200ec02b00420074581801f1622010458380bf0f22283c1a04021803e2c440208b07017e0074581802b00422c34552802f11461e445a1803500c617c201acb0302e6141c4b18ae30b3900be5298a5b0a2500ae0208623160d00765388b0d007a007444d8041160e2b5400f8b11017e0aa451081690f6a0d1c2be8548803b2c3c00e80f7003e2c445868a2100822c1c05f8811031205b40cc8698803b007414e8e4a803b2c3400f82a910222c4451187ed1442217c587842b007a00ac0f38d831d6205fc552834b1e5e010458380bf03120d1c0b68093003a34e44e38035118e168c027817110ee13f43e88003115e0a9c51e8226803b2c4458380bf03120d1c40886230a6a3b742908d4b0016370c1168743198e0e0454a80bd0a2a398444f811711de288c3f6885f154a3d0c00e8abf0f8e2a243ca891513b200bc52884d50bf60f2c07c8af51d3603c430f8633167e0142017cb070c46248a00ec69d1a96370c58380b5003a331c3c88098805700f41548030804700ac01e401f8552010401e801f01021174581402194a22964289401f803e2c0c020845c803f03740208b07007a007c586802106320b3414e8b090d3204fc0cd825a804300f412f81cf004600bc11a8020805f00f400f8569005d014613d808a805f097c587885f00a2007c12f80a7053a00ba028c87b053a2c22017cb0f10be2c244c08a1100a22934335871e8047008c0bf803d089a0d5c21587af059a00c4056869880472c340208b07003e008c09f898104b5008e14e8b08803f097c01e80df14a229545228031003e008c04783e506ae11340bf87af059a10ac586829d161203bc34c81891422066c08f80ad02020d241c1835502da07a41e78487076600bc0498003073a288c3f985fb14ad023e1ab844d02fe007c3d782cd0046037c5868a55011e0a7458480ef0d3206240cd834902da0f3404980c30bce0d54112836681870b5c4cc8bd31429023e0208b0701c2188c14e80d1161100861ab844d02fe1ebc166842b03ca07ac22683570faa1d6c1f58b5507a61a6408f8021075200bc1c3401f84be037c5288a451472217c5878b0d01de0a740618b0917a606244c08a11003e23c42d282a708b2023c41c40e1807a214407082cd0d3103864a5869881bf037c0208b070c460624586813f068e1dbc2f640df853a2c2206ec041160e00f40518ad501ba0f6458640dd853a2c2206dc7bb1619033e067829d1611033e1888b15019e2c441ab81c1089a2c12068c76f16c1033e4068311162a2c344aa80cf01a224d406d817f1609036e58787cf14222c343f680bb01aa131c4f585e706a2263a06aca1105ae083430c40d1961a2212067c311162a0d2c3828aa68177176c1bd80ba819700ac4a740a381462c12057cb070446068a056c17b0361028e2a3853b039502565868eb10a4204ea045c6cb0115019e03b8067160e050449b8183030a1a62044c1090359019e03b82b106220abc183806716ba022458a8705160a0b145708b0d162210943f686e70b2902260338b0d11360c1c03b8311084a0da45888b5d01422c12033c2a9053a2c2403080db1446019c0578089161a11dc0b480d50fbe17ec17e408980ce02bc0c080db00c20aa41898311056201dc2418699012a066c58786f9015a2c32033c0db00c20a74584831306220ac4077807701ba036c0448b03061a0c4c14e8b0905522c340ef84c100ee018406580d1019e1fb451180ef15aa2a94051819f02e22c1444d806714ee219206ecb15031a1c142428715123e02542208b0f126a1be403440db96220224581831100ee028458240d583020c4c188807709061a644288b048143252c597408980c20a74584831306220ac407780770aa62c540158705031a025434c8485161e153c56386f901122c2449a806881132c441628b0480cf00f44ad869700ce2c3c5888419150a2c32033c0890562019a044c03d0d2e256c01a8b15161e022456a8b4f0d9a22540508b0c81132c3c1ee81090ffa1eb2033c03d12b62c3c1a8834b069a2c540be8ad5161a2a9444d81d7140501964448b0c80af226c58a400d801a004c04440558e721c32028c85f00ad) (ReplayFast.packedGroup 6 0x56c4e588310f6215442c8859b0a6500b6588807b161e000c04580e91e86137c0438b0d02a6039414e80171b8600cc6a58cc711c20cac54a80030a4205dc03d8f2f01d23a6c28a8e611c9627c435584d112b223bc36380050272276448a8eb10f29009e1238b0c80431cec14c401f802e2c1c074809f16b5006e75d803a800700c400180e9161a005c5838b0511aa025c5888b1300be006c16188510d31006e018800301d22c340878017160e253c0b18b03160a235404b8b11162600f4050805e80072c34589805f161e00c400b8b07013a000c09e8699009a2c12001c01f002e2c1c5898b0f00be00c41ee80e911aa006c037816d03320d3c0778031002e2c1c07488d5003e2c4c02f8b0f07ba006c037816d0042066412d87ed05aa148c001876b129e0f4c34c80ff06360e3c3cf802d025e199c33883b88037017c58785230062005c5838b13013a0f74588834307a603bc013801b03362c140268698803700c400b8b0701d2007c5898b0f00be027446a816d0042006c16b402796262c3c58883430062005c583894f003e058c01e805f013a02041ee81c301d223543d284c1004e1a640cd80ff02da026412d806b06361cbc5a3838b071a0e240308b05018e103c1978243006d00a62f084d100fd009e00b8031160e2c4c587805f013a01345824003961e017c07484b710ea009c0338017160e2c4c587805f0062027401e831f0102050c09e8289062a0ccc07480ef06321a64025829d07562c441a1800307ba070c084876706362d2c11280b9090e0df402c8b0505ba07ba013c52301de1e9200fc0310126005c5838b13161e017c04e83dd01d210f4084801f00be00c45898017160e2c3c04e801b007a014c18f8081046200a421e87e701d2202c1ee8343020a2c94058819d004e0b5c1b5842505122144582401f96222c14078804d069e0df200dcb0f07ba00f40cf802d160a006c428801e81372a240ae401f863e014c118826f009a2a6400f406780be019c589408f822e1482043c0671db901fe3ca88ef122a0312037cb0f0fda0b545118017160e03e402880e30c020d0c037405f960a2c4c0478111002e2c1c02f8b1301d206240a4810d0f062c3403f83ab161a027c04c82d51446005c583806500c6253c3b48623026e0294123829d020e116439a89530a0603bc04d407f81d2145473080171b8600cc6a58d39039a14d41fc8b070c461da402f81d50d56265c54a894f010e2b940a48063021a1e0c4ce8b13161a01fc75881131dba04ec79788ef018a24543ca8a890f8e0a74725408f82762c3a02fc031007a028c586803d1626005c5838555063e056418a805f12c204ec0478017160e00cc69c8d4b0242073429a83f91b861142047c08f161e005c58387690066188c7638ec900fe0b4c168890512161e0c2f8884302c9023e09d8f2f161e2c3402f8017160e155401e831f01d200cc5898159062a0b0c3bf8eb11dba352c69c81cd0a6a0fe40bb851f024203f46e18a95017a14547308ae5022623bc0568017160e150c29f803d0aca25844a980e91626253c3b4862305aa027c2b8873504b601942c686f701e20ac4047834d06e603aa056c0c5122a1e5454487c7053a392a02fc13b161a005c583803300be3ac476e8dc31a9634e40e6853507f2048479788e9015a23bc06289150f2a114407480331626005c6e18d4b1a72073429a83f90a3e2c1c09080fd152a14547308ae515121f1c14e8e4a82b304ec5868017160e03a40198b130922017c7588edd1b86352c69c81cd0a6a0fe428f812101fa2a5428a8e611e5e23a405688ef018a24543ca829d1c96227c54487c708a102b675880e900662c4c00b8d4b1a72073429a83f902ee147c07e8dc3152a02f428a8e61022e227c14e8e4a80bf005c583813701d2288c04f805f0cd602ac0e380ac80bf017c58a40c59e5e2c3c5888f4506da0312017cd390c4600ba0a2cb051b321732090c8cd157d047e3aa8a090a6a29ea064c8ef0191031636380c4809f047c382804f059a0b2c58282b1151d047e587829d0741032636380c8818b063c00240c380ee031406189cf0d321c142488a79037103260c88004818b0044160842f0316031203ac0e900ea056203fc0e9028a0322010c07f0a7e008458a400d802200345834087802e00cc0434031962600c401e40cb8196008c1764005800a047c09040bb81762c3204ec0e9013a2c520b2c7e501d1029605280e8820b041401e4163802e203c58a41138226058a0b0c5cf01d1057e00b87e882bb05d4586415b802e1e1458a415986a603a2086c0170219055600b82e11629054e27c80e88293005c43c8b14828b07fc074413f802e1c3a09dc97d01d104de51a80e8826b17f407440cb819600f2098cb07002e360c041822d026e352a05acd3901690016002825c82532c1c41f8936802f005c01e400589ca001413b404f800a013a017c02f1629049e0038b14803b007458a40cf800a033a06dc0db16290176002805c823f0014094402d805a2c52054c0a9162904765428b14822b00142044111800a06aa087c63f162904364e48b1482171a7458a4107911e2c52080c5b7162903e64088b1481e7154c58a40f190ae2c52076c005082d038e11c8b1481c3120458a40df93022c5206ec895162903460028418818b001448f40c3800a0a1a05fc45d1629))) (q (ReplayFast.packedGroup 6 0xa745848e4b0a2a227c02c802d0f8e008408f801f157e13446628e9b008a157a005c029001200540138d39039a020c1048b0d0a423ac46e1804b152a051405b8ae5002e00844958032800b01cc582400180ee2c140148b071b8a0004589802512b60062000cb1300022c1403b800500a62c1c0bc808d0446004440989370ad6053c14481c50d321cb42dd8061072d001603b8b05160e05e400289911625001603b8003004e002400a8029160a002c7a28b0d0a423ac474d8b0702f2023409885351b8a352c589895b102634e466280b7157e003c2f0884f003e24541418005005604941e5400b960a01dc5868b07011a05e411185011026083c2b58b030c4e07145118963001500c62278b048053360c001c0150005009e00a8e608033204c66280b4802f3ac4018401585522c4a009c009004e007c064400d80ee0224582400780ee2c145818813000d002676e800180ee00e45838b13011a005434c8077160a00e458380170446023400081790ad601240d981bd062210fa000c001125200fa000cb0f161a015c03b8b050072371458380171b06088c01f80371a9608b40148cc507022a541f7800d016a162469c8abf0a6a0f2c09580131c9a3664285801902063cb40218b13000202bc0bc856b038a01445878b0312ba00f401d805b1e8a1e64004806109c1004e58280770072010c01f8b13000202bc0cc8b0d005201445878b03097e013c2a68040800301dc5828b0d007e00e458381790446010c2b581c5006e00a40288b0f160612fc4ae800100aa011c03b8013162600e45838b0f019a0a6a023cb091422180c437804703ee1c6c1da895f0be6153202ac07700262c4c01c8b07161e033414d805480b724b401f4055961e2c243e74047925a00fa021c07700720234583403b80ee2c145868039160e00fc0148b0312ba088c01b803b1446055c0238043016610b402a812d0421003603b8b0f00722c1c5898141001a033434c4051960a01dc01c8b07044605e4313808d041d00265868b031d3600e458380171b0614d46e2857b00120f2c0fd811b00b500fe01f86d7161100fe5828077161a00fc01c88130fb22c0a00ac0770446060c0a6820e802301dc0088015030604a2017c5351b06370c01783ca80732c344958051161100a603b80391025002e0058028800f002c0038b1480c7002c06e405f8016039a02ec00b024d0076005801c805f002c017405b8016025202cc00b0295015e005806d1629002600580091629015600580a880a3002c08e404f8016043a025c00b0215011e00581068087002c23b8b148083002c06f403f8016015a01ec00b00a900ee0058be9162900e6005899c803728cc07a801a800b220c3658123000900ce7308b091c9614543e3809a8033360c544801901f5002e0058b12803f00cc586400b960a002c58880d1161e0a741d0400b961a00e42908e9b1d622c140208dc3160e01dc1548e610006013c3f68d831a9605fc116829d1612392c3a18b0301020e0454a84d10f2a002c76e888503be255440684c106d6188c00f886f01820174185809080172c342908e9b1d6201046e18d83009e352c00589f10a2a1aac2f08cc711c22c1448a8283007600ac53187c7028900ee01a847507d2001409c805b11063d0c0688f2c803f2c2458787cf142224d44428041160e00ec4aa87ed1446007c406804713ba02ec54380d50ac621c4115403b962600e606782c1056200e415781151622030a01ccb03058210bc01c86ef161900e6588870501d900de5838179104a2c4a01acf2f161e016c03c8071000900ce2908aa2806300b441e8112805b2c34758808e80532c344888b4302ae036a013c11913362562011ce9b0069007e5878b09101a1f3c03440039626005c58380e9003e2c0c001802301e5000e018801f004e007c5818033002e2c34001803101d21d0c2908eb11dba352c66288e102ee3a6c6e1810f1e5e0cac54a80bd053a00a2013cb0d002e2c1c4a78b030dc6057a00fc031003e2444586401f89f6007c0188027000603a400b8b0701c2137c4a7802d006e177c46a8100806f03a441c8017160e1da4311813705e61b7c021893f01b100b607480030062137c41c801f004e005c58380e10ed2188c0168783014a2c32016c031002e2c1c4a7853f027d009e00b8b0700c61e4c0aa401f8062007c4888b0c803f0a7400f8b0c8043245436080c4803f005c6e18021152a148400f80871d62009a010c0331a960084195402780063a6c26880e90a2a398400b8dc31c9600cc6a5802102ee27c435585e10f2a24543608135018900860198d4b002e051c05f8cc6803f000c26f801f02a62c3200fc00309be03a400f84f3107200dc2798017160e137c0108027007a020458d806301d20184055802d01d21d0c586402d8072130408681c5081e035c0164039802e2c1c0658a2301d20c1446c8133010a25bc2308516806f00e401f8017160e03a406e894f00f9007e07480dd003d00b64a3858a804f274c4e681c88043005c5838623002e2c1c588894f004e005c5838b1101162c6c032806301d203740198a2300a200b45888051002e2c1c001808b1636019403180331446137c4a780e90cd613cc41c8b0d0fda23cc47b80211622005c58380330bf6264c23480a68043058403a8151096e00843a3402d805a12fc3c8854b0cfa) (q (ReplayFast.packedGroup 3 0xa45828001161e00140068e9b161a14847588f2f1b3219b414e8b091c9614543a18063198e001c4598dc3010627c410486ab152a134402f8815028a23842da80f7166a0ac43c7801c80172c447a285b506da352c1168209001602f400986d709a1002e03b8a951b8605040694005853a00240138b05000600a400a80011e5e2c342908d390016017402581cd0106370c05b8209152a0514572801711de3ac45878b091c9614543a187c716062a2400f8915006a008c00d804d005e00146a5400b804e00240148031002a01dc5828d39039a020c1048f2f161e36643368b111e8a0db400580251a9619ec3aa8aff017a) (ReplayFast.packedGroup 1 0x2c4c14e83a10062000c00a80291b3219b45878f2f000a003474d800b0062000c0138009002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400002080000040a0002000000004000000084008000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400002080000040a0002000000004000000084008000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400002080000040a0002000000004000000084008000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 75, 86, 91, 122, 157, 173, 175, 182, 207, 213, 234] 0x400002080000040a0002000000004000000084008000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
