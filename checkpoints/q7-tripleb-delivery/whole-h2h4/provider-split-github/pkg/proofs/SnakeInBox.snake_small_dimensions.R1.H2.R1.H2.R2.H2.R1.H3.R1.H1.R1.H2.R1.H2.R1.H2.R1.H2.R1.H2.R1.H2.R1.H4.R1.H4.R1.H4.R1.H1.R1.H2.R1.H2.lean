import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x115623444)) (leaf 0x1622bc5382f)) (.fork (leaf 0xe615429813) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x106a0b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1468dc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2d81f) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x150870)) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x124e42274)) (leaf 0x1e22c456831)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14b866)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x102145) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e25c4781f) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x141e7c284)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x15787e)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x138840)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x157ea8290)) (leaf 0x118a2f)) (.fork (leaf 0xe21a432849) (leaf 0x6704e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c32863) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1538f6)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12c651278)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x12622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x14d86a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c48821) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x148689288)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118e2a26c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x15369f28e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10915f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44688b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x176ee65ca)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x128649276)) (leaf 0x1762d459833)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043e879) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14c868)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x144e82286)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16625449883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2b9)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1762bc5588b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 56 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(start h 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1398c2)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14a8e4)) (leaf 0x19631461883)) (.fork (leaf 0x1d61b435863) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1418d2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1558fa)) (leaf 0x1a23346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239c54869)) (.fork (leaf 0x1722c454889) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13065927a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742681d) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x16bed029c)) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14be9028a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x111195) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11762726c)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a869) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x150e9a28c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee19c23827) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x134e624c2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1962ac45883) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x173ee02a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x126645274)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x161ebc296)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x142e7e284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea19431845) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23646a899)) (.fork (leaf 0x1a22c448889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x18ff1862e)) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11ee36270)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0xf61cc3585b) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a6ad292)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e26c4581b) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13b66f4dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1548f8)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d22a453889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13d84a)) (leaf 0x10d1b3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1f63cc718b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18624c41803) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1696cb29a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x14968b514)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 48 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11ae2e26e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3945686d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1488e0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x4e01c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c63897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1528f4)) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xda19426845))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12a64d276)) (leaf 0x1762dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043c841) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3298)) (leaf 0x1ca35462845)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x109147) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x146685286)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca1a432845) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x63e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x122e3e272)) (leaf 0x1822c456891)) (.fork (leaf 0x1b61742d84b) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1181d1)) (.fork (leaf 0x102a03) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x15687c)) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13e8cc)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x14f8ee)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1a433827) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1368bc)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b875) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x14fe9828c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1346614c0)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x172ede2a0)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x125643484)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1616bb296)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x19222424809))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be27c4781f) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x14267d284)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x18bf102ae)) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 55 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11de34270)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1e23bc678af))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1498e2)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x6b056))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13ae6e4da)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce19431843) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x104139) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x17e6f52a6)) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1622a453889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12d653278)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba35469855)) (.fork (leaf 0x18622c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x168eca29a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f821) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x148e8a512)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a25449815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3446784f)) (.fork (leaf 0xea1942a835) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2b44682d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(filled h 42 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 58 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 43 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1378be)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a845) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1546a128e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10c15f) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c63897)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1776e75cc)) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62d459893)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69853)) (.fork (leaf 0x2022043c871) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x164ec2298)) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43582d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x145e84286)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1a432825) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2bd)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121e3c272)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1101d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4294)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d897) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1857032aa)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e23a472869)) (.fork (leaf 0x1d22e454889) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16ced229c)) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14c691520)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 49 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x117e2826c)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0x1e23b4728ad))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1478de)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13f8ce)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1518f2)) (leaf 0x19e3346584b)) (.fork (leaf 0x10a16f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b846)) (leaf 0x1762d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e635469893)) (.fork (leaf 0x2022043f879) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1626bd296)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b435865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea394718a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x143856)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2b5)) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11fe38270)) (leaf 0x1822c457831)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15b6af292)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3686b) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13be704de)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619431823) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x181efc2a8)) (leaf 0x1a2334658c5)) (.fork (leaf 0xe618c29833) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12f65727a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14e86c)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x149e8c516)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11be3026e)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x156ea6290)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x5b036))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x140850)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17aeee2a4)) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c8c8)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x165ec4298)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43282d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea39452865)) (.fork (leaf 0x1822844f891) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x144858)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda19422825) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622b45282d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a844)) (leaf 0x1e22c456891)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb6294)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1428d4)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1887092ac)) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b45588b) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742681d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x16fed829e)) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14d693524)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104177) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622bc5388f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 61 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13683c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x108177) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14f69728c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13466127c)) (leaf 0x1722dc598a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1508f0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d83f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x160eba296)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x103145) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x141e7c4f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224446889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1578fe)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762b4558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1388c0)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x149862)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a432829) (leaf 0x6a054))) (.fork (.fork (leaf 0xca12422843) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17def42a6)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x15229c52889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12ce52278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1686c929a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x148e8a288)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xea19422825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2b45282d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 58 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13783e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x153ea028e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x85))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1376674cc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2344580d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1776e72a2)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c428831) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x128e4a276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e841) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14c8e8)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x145683286)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2bb)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(start h 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12163b272)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x15d6b3294)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de74282)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x184f022aa)) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22c454889) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16c6d129c)) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14c69128a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x114195) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 49 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762744c)) (leaf 0x15e29c4782f)) (.fork (leaf 0x101153) (leaf 0x1e23b4728cd))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x14785e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13f84e)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x151872)) (leaf 0x19e3346588b)) (.fork (leaf 0x108a0f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x1131a5) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x126e46274)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x161ebc576)) (leaf 0x1ca31461845)) (.fork (leaf 0xe21b43582d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x142e7e4fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x112a23))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2b3)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x11f637270)) (leaf 0x1822c457891)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0xf61cc3583b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15aeae292)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13be70280)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619431843) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1816fb2a8)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x13d8ca)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1696cb594)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16629c51883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x149e8c288)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 52 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b62f26e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1566a5290)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0x5602c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1386694d0)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f821) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10f18d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a6ed2a4)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13c848)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e635c69853)) (.fork (leaf 0x20220438861) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1656c3584)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43284d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14227c4c821) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x146685508)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d432835) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12363f272)) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1568fc)) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1d239464869)) (.fork (leaf 0x1762bc568ab) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x16f6d729e)) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4784f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x116e2626c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b839) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15069928c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e6227c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19626c45883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1736df2a0)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x125e44274)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c4748d1))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1616bb574)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b435865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14267d4f8)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b235464859)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x18c7112ae)) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762b45588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11e635270)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x159eac292)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21e434865) (leaf 0x72064))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x154878)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722a453889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12de54278)) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x168eca592)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14e29451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14968b288)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d432825) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 48 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 52 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11a62d26e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x148860)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x87))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x137e684ce)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x152874)) (leaf 0x1d63346588b)) (.fork (leaf 0xee1d439853) (leaf 0xba15426845))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x129e4c276)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x164ec2582)) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x104147) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844f899) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x145e84506)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1b434865) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x16626c49883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2bf)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 30 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 51 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12263d272)) (leaf 0x1622b454831)) (.fork (leaf 0x1b61742d853) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1121d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15deb4566)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x185703604)) (leaf 0x19a32c6284d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e84c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14ce9228a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622bc558a7) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11862926c)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x152e9e28e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2444688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x176ee62a2)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13b8c6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043f861) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1626bd578)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1438d6)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2b7)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x139842)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e234466851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14a864)) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac3182b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141852)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619431843) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15587a)) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a452889) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12fe5827a)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14e8ec)) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1458da)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11c63126e)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1576a7290)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x6604c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1408d0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11718d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x153876)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12be50278)) (leaf 0x16e2cc51833)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63dc798d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x165ec4586)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1448d8)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2c45688d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 51 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a8c4)) (leaf 0x1622b448831)) (.fork (leaf 0x1b617c2d853) (leaf 0x114a27))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d86d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x15eeb656a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d639c71863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14167b284)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac31823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x188f0a2ac)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1706d929e)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14685c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x105177) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98453f440f87fe102e1fd83f704e9102668c8475080301ec07843ff86f60d021e0cd1908ea022407843bd88020ffc13a43bb879a0f4c13c43b9a392476218dc31b20750ede18d903887670c6c81b439b863640d215fc2bf1ea50e6615f8f50872f0afc7a74381857e3d321bcc2bf1e950b461688f4486db0b447a1436b85a23d021b4c2d11e7d0d9e1688f3c85ef0bdc793436585ee3c921b1c2f71e450d8617b8f2086bf0bdc78f435d861e3b1a1adc30f1d890d5e1878ec286ab0c3c760435385fa3a92183c3071d290d3e1838e9286130c24743431186123a12175ce7706220bac734434b862239921a3cd1506a9056e688815a808734440214335866a25646934345996e25ac5c84343947e34921a0c45f089d0cfe40b8dc710290cf63ca881486771d743af8d3486734134827832192da349218dd02f000240c218cc89d113e2284451827b145228b469a42f385e60c5e3cf8890862b01ec0394313968a2d1c13b430b99de2f9a0e8c1d10fe50c1668f83a500aa0eb2181c7091a490bde78d828d1e390b4679c87a11e750b2e7948d6f1e550b1e7aa8f57033b06743e08d1a857f3d1c1538f4881fb03f4778400b80163c0477882c700160c341878f01057e3adc7638ed900163c0c7708eea858f3b2c6b28ecc857f3bc47568d591d5d002e18982cb061e3b241868ebb06163aac1838e9b060a0b1c16882f706060afc00591d723aa38aa005c00b1c710afe15f8e4686070c0c72842f785ee397a168c2d11cdd0b1e1638e7e860b0c1474642cb861e0c3417e830706123b7476f8ecd1d8e3adc75c8eaf1d4e3a54743831505d60b2c7338e691cc6395c0be8e54862b39dc39d8e7286273b8477743118622394c13e8e5486230b2c72b430f9d7a0a3c75f430d85fa0c2c75442fd861a0c3c17e82eb059639e473d8e731cce39a47318e5702f63952187c3091d110c361838e9686170c2c18483051d150c2e1838e9886133a040018e82860f3a3c1458e90860b0b1c17e8e7c858f0b441638e6c85a30bdc1688e5c85ef0c0c17b8e4e86070c0c18291d523a638a2182c00b1c6d0c0e15f8e4485fb0b1c1758e6a858f0b441638e5a85a30bdc1688e4c85ef0bdc17e91d323a2389a17ec00b1c690bde15f8e4285d70b1c1658e58858f0b441638e4a85a30b4417591d1239e3892175c00b1c650b4615f8e4085970b1c72482cb05a247348e58e2085a3002c71742cb857e38f2163c2c70596473c8e68e228597002c71842c79c7e0afe68a8e3a801734447164009801236fc00542af801236f400542ad801236ec00542ab801236e400542a9801236bc0054007801236540054005800a351400342a7800a350c003428f800a35040034003800a34fc0034001800234f4001428d800234ec001428b800234e4001427d800234dc001427b9a2e344c69842799a2a344469742779a26345c69642759a22345469542739a12002a138cd07001509be680800a84db3354005426b963e002a134c981000d099e4bf800684cb25f4003426392f6001a130c979000d097e4bb800684bb25d4003425b92e6001a129c971000d09464b78006848724f400142419276000a11ec939000508e649b8002846b24d400142339262000a118c92f000508be493800a845b2494005422b8f6a001a114c7b3000d089e3d88006844b1ebc00342238f56001a110c7a9000d087e3d38006843b1e94003421b8f46001a10cc7670005085638e800684271c6c00342118e32001a107c717000d083638a800684171c4c00342038e22001a100c70f000d07f6386800683f71c2c00341f98db2000a0fac6d5000507c6369800283d31b3c00141e18d92001a0e9c6c7000d073e3628006839b1b0c00341cb8d82001a0e4c6bf000d071e35e8006837b1aec00341b98d72001a0d8c6b7000d06263448002830f1a1c00141858d06000a0c1c6810005060633f800282ff19f4001417d8cf6000a0bdc679000505e60038677000905de0038675000905d60038673000905ce0038671000905c6003866f000905ae003866d000905a6001866b0001058e00186690001058600186670001050e0018665000104fe0018663000104f60018661000104ee004865f001504e6004865b001504de0048659001504d60048657001504be0048655001504b600486510015049e004864f0015048632480088237183400441198c0e0022089c5930011043e24e8008821b126c004410986d60012083c3690009040e1b3800481d30d9400240e586c60012070c35f0009037e1ae800481bb0d6c00240cb86360002063c317000102b6189800081570c4400040a9861e0002053c30d00010296183800881470c1400440a1830e001204fc185000902760c1800481370604002409782fe001204ac17d0009023e09b800080e302b4002406f81560012036c0a9000901ae053800480d30294002406781460012032c09f0009018e04e800480c3026c002405f80d2001202ec0670009016e032800480ab018c002404f80c2001201ac05f000900ae02e8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd4c76a835686b73b841ad8eeb1dfe002c78c4729858e3d82165cf751ee61ca47b182cb1ec91ca61838f3306da0e641b2c2c71ebd0c1e1b287290e3e3bfc183835b1dd91ca678a871f1df23bc47898f071ad23c1238fc30706af3b84774430985d63b42183c2eb06a63b5a175c3570e3e1ca418383090e3a0baa394c7111d451c7e3868eb28e3b39cc35a8e70800f408400390228e37416c002905c8e3341a438c906906fe41aa38ccd1f0e3241a41c5906a8e3334844c6906a8e2f442c2d9910c8e2b1c5c38a8d2722de305c8b647179a3e1c5c38a8d2722da30648b747179a3645b42b5916e8e2b45b42b3916e8b1b16348cc8c93232d1636693858c8e2746e415791ba86bb470400491c286b70d4c76d835d0e1a0c3475b435386b61c4c38883528e271c3475a47119d3a34640438e9e8e1f3f6414f8fda8a0315b42808c768e1b3ab41818eae8e1701f4039470998fe320452e856c8def32444248c7e8de71e5440946f1929a2762377cafb15f234d2376c8a1113e116a36fc00106ee1b7a375ca1f1a691b9669089fd140e1a9c36c827b142e34d236cca150db11b7e193831c8db72fbc7038be88db3286c13d46d7965e1b565ff8bec8d331a6436646d393121b465fe8bec87e70fcc5098d1e8d9f126413b46cd933e269422746c990220fd40f0827a8d8f349c5b38df916d1084e10182130e951b1653c8d2287eb203410e881087d70fd41f582788d8708140ea46c198ee383c63f46bf97d2379c5f846bd9926349a35dc90f0e911ae669083bb04f2013427346b7996e1a7e59c8c768d3b2cc459982768d371fb468d469993121a262338d1e8d0f033c24284508cef347c13f8281050a09e41f386771a651a0668f83ad060a349c27a84ed02121a02342c429007203ca341cc8f16523202340c09b04f119fe06f82788a9315242a98d328cfb25ac552467b9aaa093233cc281029e093a2eec5dd050a092a33bcd1f0a920fa41d64675933a268c13b46739a4e154425584ec8ce3349c252866f89de145628a851704f119b605d80bf04e919ae25f84bd04e915562a585551a6519a669085b30791199e691895315de291c332cc8f0cbd198e6918a7f1bf22a020fec74d03fa1d22330c3bb074d197e53d8d228cbb2d8c693465b850609e232ccc0517fe302469383310749195e04280f08cab45445d391528ca7348c13d86e108762a02328cbfd13222fa2327c2491aa209322b3c5670a1f301c68f415182a2143a326c7e103b635e40ea4649907a20e469a450194be1402323cd21090a139a322c98f04ed16368cb91990b1a325c69146439156229c69a463f902a370c409463d957e2ae413d463593222d145f446338bca106a317c78116d9188622d89d48c3f149c63b402f805e3462308cb850c1f2a7c692460d967a2cec13b43c387863482305cf8f1f490a1e7ec82871fb5182637d88948c0f251454046059a4a32dc52b860392d218065528dcd153d17fe5418d228a0f25ac61c85068bfb2a946e78aa28bf7245438088610af117e65ca8dfd173117c63bd87708bdf07ec105874e8bcf460415591828b3334944b58cb70b31177e13d894d1505175e6928b0d0919174e63d8df31901172e2288da9089917163df8bec8b7f42e486445bd8f7e30cc4c485908b77445c15491188b7330cc5f945b5a34616d22dbcd210b020f0a156c2ad235916d615691aa8843108469145b396363492263c7b90f36131a2d8cce51a1916a62d4874e8b5b347c1318267139d16a66e18750866f0cdc4ab8d268a1b083c28645a58f9233c45f7450d8a1a09ea2d1c78104f516662938a9a8a1b347c2868265139d15d666185748843107c6cd84208a1b083c286459798662faa2cac81d1029164e3df8c330b232fb470f8bea8b1f20744108d348a33454428c91528b1b465c2f391988b17347c4e88e01139d0ab68d382ad235116263cf8b908b0f219443182768b0b118463b4579997215d63cf888e8a4f2964293457199c634322b7cd2514a2132465d84cd112a087c13d456d90c2217413b41f983f209da299cb39068914be3df8bf28a4f295c13b4525901a377c407434786420d1a290c21304f5147e68d87eb1bbe1fa228eccad196a34d228dc96513f9143e2788d9b09e51436130827a8a1734945518e1115391426134827a8a0f34844ff8e0113f914164a98c8f16c510462088d228a03297413b44f993122faa273cd21078e36741e144e58c6230ac271c63716722fba1e3c3c71a41137e156861089b71214690415982b21e1c69344d985da0aea1b7c37506de09d2044c0890dd6348a26bcd2709da13d404d851504f1133e68d8695103e1fca266ca9b04b62a82264ccbb111d131e14688530ef21dc2262c853192a31e2260cd19058a01e407a449d8f3a09da24dc2c5056d12663cd880c892f0a343bc87c50ee112466928969153512365518dff1541122e6928cb7147e2a6a244ca011bfa281223ccc951932106a237cd19010a0b1407a446196822d0c13b445b9422282c13d444b9a3e1a5450889d488932bfc5858d3488772aac21d444795e22bac69a444588ce113c221c403080a09d2208c41114fe10ee557827a886f2efc40844338f362d0c3b84431902e376c4084429823a047c13c4427996e349220eca3d148209da20ac48b1a4a2aac552441394063482208cd2314f6) (ReplayFast.packedGroup 6 0x179a372d1670dc91c5e8b286e4876f458c1db43b3a2120eca1cdd107073516ee88285bb0e2e44422ddc5bb22390ce68258338870341241c0436ba08e0daa18dd0430635001e808800686d3403c1b44361a01a0d821aad00906a91c667e387159f621c4e7d187119f1a0de67bc8367858e3d9a1afcf0b06950b1e38682c706f20d9c7968f0906bd0b1e1638f588e1b3bcc375cecf1dc50c46731831087733984188435d87720d7438991be86bb0d748e343b987721bac38991bc8dd70d748e245e78bce45fc38a91748bcf179c8c446e58dca45f438a91728dcb179c8c343b7876e45ec38a9170876f179c8c243b387661c5c88a43b38b7644821cdc39b0e2e444a1cdc5bb223d0e5e1cb8717221d0e5e2dd911a86730e5c1cd833920b10e6e38d9066872f1c6483a438187020e5c19c9056872f1c6c83243818e3241ca1b5c36b07020ce482a43818e36418a1b5c71920e10c6e18d836b0672414a1b5c71b20c10c6e38c906e800f0c6c003878b203d001e003902c86d30edc1b4878b20390da6003902a86c30ecc1b0878b20350d86003902886ab0e6c1aa878b20310d560039026869f0d3c1cb80b91e620daa1a7c2c71eb90d2e1a5838106d20d84797434b858e3d6a188c3550e1a1c441a7831106961c7236cc03f1a3119fe59b877d10a61dc233ed10108d243fa308c89d1a422284451889f0dca258413d86a714021b6437543ad970e184218ec0011a3e0eb4182867f063906fe0df8d1f0382027433044db932626644c484db089917de2fb867c82830a340d1816d02811ebe161815504991bce0cd87288dcf118c3d746dd88c6348c64787ae8cf70a2c37086dc8cf30a2c37386dc8c97206c3794073851601e403945f18b662b3422940b1851602c404880728b630a040a7867b0cf115c614685f082a3349c28b8150801300242b845078a0e34822d6c0090b61138e31884e285e70b9c17942f992360be2219c2c50575099e14684328083098c68f8267008216b2311c57f0012120c311864a83b70acc6bd82b683b3346c0ec8d6b03b513362668d24898f2d0c26340af851e02ba3f9c7f31a35106e20d8d2290ef000449f487596ca349a439c005130519064fe8d20855f0abc320486f81ea3462434ca811a45219e5518d2490bf2a746924851954a3492425ca7d1a45024e1818d1501252106000831c907f29fc69146cb80061b2a41ec9d91a3d20ee4eb8d1e891312246904839940e348241bca011a4113b62768d26893f0a340a044198832348a20fc41f1a45108e2118d2285530aa424f4835851601ca077c0ef1a3103e607c8d1881e303c468c40f381e6346207bc0f71a310e961d28d1e906709f401643a38746347a27ac4f51a4d13ae2758d2689e313c469344ef89de349a279c4f31a4d077e0ef8d1a905b076468d41d583aa346a0eec1dd1a351dc6146877090570eb468f43ab8756347a1d3c3a71a3d208e5b38d2690172da469347ef8fde346a3f4c7e91a351fc63f88d1a9013273c68f47eb8fd6346a403cb6b1a4d200e4e88d1e90030abc68247ff93aa347a1e4c3c91a410efe1df8d208ffb2a8469247fb953634923e2c0091a191c7e5b08d26891b1234692469785161b721b1cd1b0f7e30143f743099a36208460787ee8083380c4ea403f808200fc68f86971a3502e61b180b91e1e3c447838f051dc234640928ef11dea3b9418480c59d96031476640b98e3e3bc43e28d191dc23b941848ecb01723b323fcc2e70579075e0eb8d1a870b0e141c682748fef32e442d86c089170d4424547f5819a032413a47ed88da2bbc22847e79a4a25ac24547e59f12208c7c545058a0a349a256c4ad04e9189600486250c951a2e13e898b0d621a2a19ec81b06791f8e21883f5103e09ea3f0c05d04f11f7e61587dd97de38145f3471d8e3a39d238fc71f1df116362c6919c8f9716348cd47c58e3e3bea388c7111d411c363868eb08f8330745f747b79a3e00ec02f83a68cef0a0c1408d1f04f20cb433b83ac8f6b348c4a98afd14f51ece4e98d1e8e17034438547b1849635c412747af9a46119c2368d1f0f5b254c54147aba2ee30b48bc47a982a6028412643d5a13a0f5484f470b85160fec38547a79fb222947ed47a5a1ba2ac486f47a39a3e0e9407283a68f1f243c35288168f17405448d90128f133f9c7ec8fdb1b211e1e84e8a13213d1dfe2268d5f08ad0ea61d48d1e8ef334640788d5b01dd160e2c18c3b1a411dbe68f83ad1a920ea23b6c4430b811dae5ff86da8de3116c378827a8ed3033c31682bc8ecf114c6d0844c8ecb34841b884850d711d7e619867517cd1d765568aa91a691d5668c80f91a9203d23a1c70709911ce62c081910a891cde4cb87358d222742397c7c50f9609da394c2c90565121e24284870a971c1c3a442079a36152c10381d8885b1e7c40643c583360aca1adcc2b09310d5e0ab864e86a7347c0e481d3139d0c3e2168ab11a450c3635986b505fb0f1469042f78fb21f6c13b42d184fa1a2a0acc7d50f9e09da0abc15702b2346a165cd1f13122ff44ec42bf8f2e227c44940fd9492291413b40d7a13a0f9484f400b85961ca415f82d1060e3cdc17b835b06a6002c17e830d061e3c5c7828f191d963b8407e8ecb1e0a3a7406b8d1881fb3a9475c80fd1d9a3c1c39a8eae81fb3b1c75a8ec51db63bac07e8efc86a7))) (q (ReplayFast.packedGroup 6 0x32ec54ac7070ff525064a088768ddb0214532420b841607ec3a5460988b61bb430442eb9dc20baa1dcc03f01e10c461dc803f06212a4e83f90909523346c0c68a8e806b21bc01a80f083ef3e240fb8f8a951f346c13c81ef006e24da289cd250a252a1e692843b0c0212344b186fd04f52a1638182768eeb0c4c3ba4a838f2a2e6411488148c0318046924a819a421acc6928b17125a29fe55786fd0ff929f6458827a94f7349c602856714ba346a53cc07f05261ec250ac42d0f3e2852536cfaf1f6d29a63c98815044e2262533c793112e089c40a4a6582aa091a531c5d10b81298650889b894bf2d1451a4215842a083441f4a5d82aa13ca52ac895043e223a522cc0517d128e62ff820f0cbd28de6938b2f12a62ff44c04a35928a21da519c2e105e21442517c335039928b61c4838304e920de69088371bf6104a515c6a7106d16f660285bc945340f419b903e93e727cc6924a27a1fe11ec8804a21a07a0cd481f45138dfe1ff410a88948a23144c2884a1f90a2080c3fd4a1d807e03ca3b9c7730ee1286e65d87070e86087c44a4a1998fa387c63d4a178f3e30ac2168a15837a2052502c89d1409283e4a6883d04ca17fa506c27b0de22534504cdc1107524f6109883e8597227c49e426f9a3e254c165422f845e09bc69a4089811203c2095cf071e0a04a40958278940f1dc413b477584ee1dd43b84a05914634d2501d0d521cd28060f081c7102d01d603a883493ff05cc0b581c70d9127f681e8333207d0d461a8884093f707240d8874a93f33484692895f10a2099441c49f393e627de21d87fc93eb348422d827b12be20e24f9cd251b9e1bfc4d049e188c6113a4ecc7eb03961fc24ebcbf9180634d24eac72f17d1112e60a844a936b26d469049d386c6374c34d49d1985610b24e7c4850efd14462888d32939b071c0e9874a9143228413d49cb85de34ca4e4cc050f7e30ac5f549c388a6368c22749bf8f721ef413b49bb9f6e3f324dac9b51bf626ea4dccd1f0d2a26e24decd1f142226d24ddcd210d5230cc20949b9980a26de3d98df50ffd26d669086a9186620da433c26910cd26c635985068a43349438387fd099a14843a749af914222524d6c69104ed269645086ff1129266658b89989343349421d827b12be21424ccc7070d661d224c1c0c308c6114a4c0c65d044a201a4bfc2b11af20ada347c68f05a125f63c9889f112d25ee1158221112d25e63a98dcd0e9925de68f8bfd12eb254c0e6c803039a20f24b9cd23082210ec37485de92e310ec13d894d10d125be2a8873892db1c0c34b495b8ae615124acc7bf0fae1ca468d495785820b7415b46bd8f3e1c1c661888e8bd317a435e49559a46329c3da494b817a030413a4333866a0ccc69149439a3e155c01e83a4927f09dc49a82d0927b1e5c44b493b97ee2fc249cc8f50f7623ba49bcd1b105a35b40ef49358fa21f3413b4933832e09d2498c1fd0e9a074c478492f85ca0af2496c641106e094c36447c78f8e1f0c13b492b8d220b42494c4a7094a09d2493c03105e924960a4816f093d248e3e98c3317cd24861d38d990755084610082110e9d15c63e18570923f09ec22d89611071098e40582630cb924765958b2d04ed243647a87c911dd1bc63788d1e92071bec45088ff9132377444a48fd8186234a47dc275028123c65d18ba504f51bd637a867a8caf1f245ff8bf2895b12ac25642f59a320b4c32b42e385c60bd469948e3864a21020c7c0310182063c41948df9a320b4c03c80f082db05b424f44b9897612e413a41f39a3615940aa81d51aee075a0f7c1ef03e609e246cc0850835235e68f83310aca0e9246ac7c9180a1b6a469c2e50592063415e476b8f921daa466cd1b05a605240eb48cb991e2cbc63c48c78e421a5a23dc47b15fa348a1c8c38f072209d2462cb35166e09da460cb35117f259443b4477917e2bcc23b8d22917f2bdc68f4243846a090c5c84335866a255468f48bd9a462bbc32f4245853a09123e5cd1901f2354c079471ba266451a38cd13322850e5e8939103072d1c5687090f08e2742fc8684711a14242ca386d07b211d0d5683d909286370d5418d46eb9fbe3fca342cfb31f9118ee7d98fce86cf0d9c7d246399ed23e02249cf691ef5123e1bc87191fc10de61bc87151f950de61bc87131f690de61b387111f4d0d9e16383791f210b1e16383671ef90c561458013077a0c52163c35f058e3daa1acc01d0036346405b8684805b003c006827d00a60dbc01643018b66123a05dc28b01760c5204cc30101310d2e24983588267124c099404589260112152c63b05490a8e31c82a282bb18e40ae42eb85d63bd41a5870d1e190d7e175835f0dd63bda2c6c71b0b19179e2f387ca917745348af48b9a29e457245bd12d227922d687d83b29167436487648afa1b243aa455d09b215522a684d90ac914f0ce484340079ffe001a452d001000d22367eb8fea91173f5c7f648859f5a3efa005c00b1f3921f60058f9a85d721f41758ed290fb3b3c773435da3620d721ccd1af06b90db68d891b486cb46bc8da40b981723e121a7c0b91f05002e05c800b1f0d0c1e1a78f6c817321f41b2839906da02e41838f3490fb0d3c7b8487b869e3dba1aed1b306b90ab68d282ac8b1b46542c647cba32616323c5d1910f951c768c787ca8bcf45ac2f3471ba2d2) (q (ReplayFast.packedGroup 6 0x1c4125406780ce01b412549f9903e27e24d5cd1f1356267c4158b4d1a4132b642c885704ed32a6114827a87c742741f1909e87df1a744a4887687bf427c84e83df07de1c5669087871a3d0fce84e8da7213d0f8e1f983e31a410e5e38a83968c8b26543224ca58dfe22c464fc8951bb2224a4c6c195033209d207bc0f71a310e2e615815917cd0dfe1c5837f1a42263468f4107820e09e2493c51500d3091c034824c86bf3464770835e8cb70a0432d40c19a32118c68c80c1124d327669387810cb932660618b64992f206c3c9881499272b2452a852089931c1443084c89913293c529827698eb294c382869698cb00cc1d24a9d8a9a2a723c4cfe90f123f0c7e64c61857235741584c5f996e1a0a629c2750cda20ca345c7bd0d15314668d82c910590ea668f83a91b2e0e9a5eac46117a9308668f854f185919de33b8baf8a9e347a294c52904f22ebc6104c43992a310a3dbc7a30f6e09e2626c337227123de47b8c111001199e04286669897052468d4c498e661cc413b48bd810a021c45e4c4782ae1c7a622c85b066b32ec641433386660cd468f4c439a4611d4042841e9883242c44745b780b216da61acc351a4d19de33b8d1e972b2e6c6ed8b94987f349c6478b291869021e0438d18987b346c2ab8c2e8cef248401c86769877213c64a8c82986b21d46ea88069863216c65c8c82985f00f40eb4c2d9a3e0dcc33046079a462bbc3034c25829a091a610c00304f5087e10f8812983f25a443b4c198292305e1698246982705342764c0f9a3e00e423a8bba981b0f846994c0193262b0a5fbcc0517e52f9616c824697c300e41d3434598720d125edc9630c1d2f663dd87f097af2ca45eaccb7190507e60c3824103f12f4623183fd13852f3641e81cd04ca09ea5e4c47b0d412f0665c8c76977b03c403380f28a8f151c4ad4479992211e41988d269777347c198854f07492ee60eb809510592ede3a68dcb0ea1025e12380970495059e68f832b105505160a28167093d289e68d878517fe1faa2c2ccb90b0908ee11d823709d90d7e175835f024a3bc2048c5d10121288620589e0916b175420d48a78666347a3d5c335166a21da2c6c7ab0b1919f633e88b4872f289c33e8396876f1eac1db45bb8cfa16ea43dca2110f50c6e4fe831a86d727f41b5438193fa0e021bcc9fd114d0d3e510834e860f288418340b9944202e2188ca2106220de2247c3111442123c7f9436794420c441b342c794420c44163435f94420c441af42eb94420c441754885801622122f3c7ab0bcd1b963d586e48e2f1eac38b48b7944e22da1cdc67d07350ece33e90fd07652ed65139128866f289c8954335866a0cdc69142e785ce10ca5d9c5350ace1642027c1d7009e07725d6c1a1034a09d25d5c535180e16425d4c2b91ace0aea5d3c1ad035e09d25d0c85710b224243cf824304ee24d40c2842c971f2d341548d32971b346c164819b03ad03de07b8d4710dd2e2e4b38a34970f212c6fa883e970b292c5268276970332e4551cc8f15452dfe074827896fb346c3f98dd50d3507ce68d803d05a607ca5bccd1908ce00cc0784b779a3e00cc4904b759a421acc61c864096e7347c1e980390755076e31b8cf103b52dc61bb837d04e92dbe69180850bca10625b5c85b197631da5b4cd2519762d9e37f860e96cb0b140ed4b63832a1ca25b0ccb90f3e225a5aeccf1124510866918463084103160628d1887ff18c41ff4b5b82ae1e141274b5985ce02d415b4b578622288416387e50c152d465a683a6969f0b4c0784b4d879e0f446994a7f96122ba232fc085010e197a350cd1901e6354407b468d94fe3492168c6a10d1a0b42376c5e50dd90f561ea909120ee41fa591c2ad0e3a16d45914b4b8ba2193a5a4c8911bd6223a59ec2f717cd2cd64c2898b04ed2cce60289d4964b18dc31686c09643030c162862d03b528a64c48bec90fb2ff45f8400b944221f45928f7714522c840054b25869e002a514c1f71ec5289e8918b3f2249288679481571e550c461888d1893fb288469189fd1452347a33ecd190cfa289c68f4b23a36e0d72590c307017125c64b88d22963f1c8c380869680c7018c030886e963b02d40cc8ad49637066c58ac57b0a891c9e39386ab12552c4e0aa81d6961f1e4c4148814960f030c4f04b0383322b2a025c04b005e20ca57bcaef12ed2bce13b815915e31c9c35582d0824b3c1c0928f04956b2ad45cc4aeb88c6116256fc7230e4e09da507cd23141e347a4e9cd1b103e1efc4e9449784ee18343ce8496945f347c5778a2e95ab014c5654ad199de2cbc6414acb806220ca0bec1bd039e1d2a0bdc17d02f61d22564c74f03721d22433c25d10cd2b1e65d8a18935f1bec4d74ac59a4230cc3598159125901260178049106515f62be854494f72ff453d4ac3980a14ba55fcbe517be31da55ec96b17392aee0d38ab985da0ac23d9cd2118661acc320425f8f66097c401477584ee05643c68774956f0994129860e956b09745c847598b8617023abc7590eae34d249ec20b12792ace40d8793102d027e04f8278954b206c3c9833e941b347c22d8a0c95472ca463d4aa199720b2a504ca0910792a7e65b8a8681770f6c13c40918bea1702046c091017501d60468074953b151c6994a9b86f6347a4fcc81b04f5080e3fd89f910a2080c13d4a979a4a) (ReplayFast.packedGroup 6 0x1c1c5534e3d810e02144254a8988762a245468ac89c132fbc7048bec9c7730ac5938bec85730b6446482b89bff18b469b4b97972e37fc5cc4e398d4a0d6c21882770e0605f271bc15702aa197271ac1a30356110a719c47f08ba1142718c19f032e110a717c7810d8d38b648a86bc823f346408f87ca87d742741f5909e9c570d847f18ff69c5316ac1594a7b97fa349c25185d100d2145453d4e259c4a31da407c79f1739108e0a584ec80d7106c0358422870320a4407436187020d8218dc38106350da61c08368914b0e0445240078702001a713ccb91a7938966f68c809c4717a46404567980e159c68f4e218fa6243c4084e1f967230a45f84e1d8186346270ac9891a3e0fe422f86cc819b0b941584051819a01444194e139a422c4449647cb9a3200dc3e5433594a20cd2497c2c3125d383e69084890d4e247a705cb170fcd381e67a8a5118ed35460b481610d663542536cd2702a6145c27947899fce1e243d38a6c8de3347c22d86f10d2a26da701c5e5048d38062f48c91048d33463548cd09bef1e5441288148ab337dc70a85589bfb29a46e78a66995334944af8aab0bf91fc64ec8ca90fe1266648a89989bf317341574df794ea29cc38f455994ea29cc32e450f8ab2143a5c8cb911c2a2e4a6facd25155e07ec3fe4df3922a1e7c44d40d7a13a427c06b80ba9be3323c5eb4583902e205435a8583077d37ae48d84c89b831fcc6e087f09bcf05cc0bb89709bcb1a344d04de391e623e469a4ddf8d52207c4084ddd9b760d5a6edc00504f532ce0338cb29bab01fc07d4dd39a4a10ec69c86ff0919372e04d84f49b931c0c3a44dc799ea161c5eb4dbf8d5634ba6cec13f02c21ee43bd87991b3936f667a8c309b770a1413f8d329b731f5c3df82b90586346a6a6cd210792353417e4db790a6215413b4db59236242424d4db393fe26d26d8cd19058a36be68c811d196536ae03487a904f136a63ce87709b4f30ac2968bee9b43296c63b456b8bd2173c63f45678ace15ac6938bff1a3534ae5978cef1a552b064a68ac110d10e0680282d9200502e61c080b91b023dfa05cc0b91f2d36067c48f8b1b023dda6cec8c5140d365e3148d9587f227826c9cd270f0a254c38f8e150cb9364616180cf03361fe26c7c5e9191e107a3adc75b0ec209ea6c6cd1b007e0b4c0ef4d8b9a320b145de4d8992ca1ab413b4d878e0e2b226c2c45908d6360e22e8d329af32ca44fe44019a3209d44a584009aef346c47a8a269aeb347c2a7832707491a3e4ca868e9ae7264c5938c2b17fa2fca3bccd1908ea00f43bc48759a4e21d46fb880a9adf1c8439282769ad3348402c8485077d359e59785871905217e69287fb1c16217a6b2cae306fe113a6b0c2790cb6020c6afc0671abb32c403080ae9ab72fc46f18be69ab318c40d382bc9aaf347c22f8331060935560618728907f20fc5c3846988d2347a6a9c2c3056535460ac880c9a971acc6974d4992360b9444a4d479a4a295c2484d45858a19b41594d439a36206c3c087f09a832c3469fc5b308a134f63cf8c2b172134ee042824694b7296c6924d399a4a10ec13d896310a11abe35786ad077d34de16280c3056534c65c283ee9a5f24542164d2d849a35541274d2b948e2752694c0cf157534762f182ae9a2f269c4d4856c9a2b30ac29742b98566358415c49d5991e27f2446cbff13a9222e446888b1fb23f6c7e88d911f85344e5778a4715d134464d48be896a30b1415e49fd98f237c464049bd8e421c9418949ab9a3e15245a848b7937a34821d9c99313550dae1d988b686c30d841b5434f869e3e5a1c0c0b91f310cde19b913a86730e044fe83392111334e1c09084924f0e0484140d381a2034a0e8c6d903a10b6616c8d188c0f347c6918aef128a263c5e68606923f247c69043ef82c60fba453c143027a26a41c5487789a6135449347ab82d22d1433a87ab114e21da561cc2b16722b0a665c631058a030c0d3892e9887058c6694b4f947e332a46ccd230bca23623dec5e918851c9e3de872695ab02cc56a46939a321a443498b4f1a352e2e4c28b8a94bf264452f49598fa62562687c54f0aca159c68d87c90db5249631688fc9183295c460484d909a1b8c463418b8316249239bc7371a3d1a2e68c846308dd0c560068314892f05a424b452b8d221a2a294c52b0a512e1e5c38d22960702fc58149b7936e347a490c9211a3d18e643d86389a0f264c68f8d071355343642a88531a1726a44d382769a1332dc6404d078ac2156c6994d059a4e323c13144b7997631f225ac4b5096e09d2681c66b108134064628c7a8bfb17f46924cff92a6347a1cdd0f7073513165a384c499fb1acc4064cfb9a4a2904381848c99f3015c4194cf39c1226a41898c7699d328fc64a8ac790922b1a673cd25147e32ec3fe40d381a609d2672c0c301f5337668c80c310dd1df63be877099af2c9459c4cd5956a09ea669c143147a25a41f74ac59a421ecc4b28ac499a3207c4094ccf92c6285c13d4ccb992a332a666c2c50495332e42483349993125c13b4cc7895e12c413a4cbf890a116265ac0d1106919f668c80c301ed125e0b0813f108a125a1b3c67d116d0b1e1ef83e31a6507de16383670c1607dc7bb40658aae2d341d4406180c201941254cb39a3201fc3aa4bb58ae60f0a2ddd0e3176a43cc2dd4cb180d6)))) (q (q (ReplayFast.packedGroup 6 0x24be1fc8463138521063838c4086932e5c10c86c68193439c86690d481170d2442040778192022c03b448f831a24ba18dc48f06353cf61b884671cbe36b47264f3b99ee267c5f34d3199e234c46f84f39908623ba75bccbd1d6d14ce3cd853287cf0f9c32d4f21887623c4790827a9e6f161c6f84f3587f20d02799cd2717fa254c32e4f3190763814404438387063482797c5e91e2d3cb61618ba88d5b34844b586ac9e57118c20589c29d9f2c34767467f8f3619fa5edccc3114210ec5ed4a658ba2299231dce451d8e09da305c60b0c753ca61b886869d8305d47604f2799b2322c6404f1f9a4219d478f4f25964e349a621c9a718853c8e38185a89e43258c4a888729e3f34844b587b29693330c38389150f3e2d2274ad0a51d2939e668d82c9032a39e278ec7311a153c6e23383ae9e33117c22a4d51922a354278bcd2709ea35b427742db8ac6172416d4f1585da0af216dc46b05b60aba789c60d0fb93c465fe8e3a9e1f00143ad4e77931a0aca422c99f1e051df6422877c8dbf331c36f4bb186e23482294cbb10a5135463cc8d50963b346c01e8e7688cb0e2458e43699ff60da216ac61508ca0b52729c1551ca53c3668f803d1d7d3c2e17b869d17dd3c267c98e909e072fac70b8be682cf0f340b349d5965e2752780c6e3108d3bfe8518e949dfb00f46284de9997215b436043e787ce36ea423c847163d0b9e05a82e69ad72fb46f48bf090fb2ff4593887d1bd22fb2124c2491ad6092a3c5c60b1f7116d63058684876f0edc3c585b48d9f05643674efba1463a548604ef992a6390a77bca1519a93bd62b48d329de7434c2dd4eef991e320a1b0cff706c101de03b88349ddb1784699487d964e21f216ac2d51bf13bae6638a629dd3349c2e881550aca331c2764cd595063352773cd270aca3a223b4c2c30ed12ae60678ab89dcb1b4c6934ee392122a9276fc953191e28e276ec81b0f021fba32bccf1165e195a3bec79d0ef93b6e59c8cf11db31f245fb4ed78dfa1232016c03300593b5601988329da70b5c23e8df89da302d416287f88d1f1a8c3474c139a4e17446094ecf95de264c5744ecd84ee2136381884c958b348456286b3162e3722744ce891a4d3b2e23582ae9d932ce46788cb718751c4638687109d8f251460f425b84b609442ff4ec58d4a2a1a761c845108e09da760c16b1a4a10ec37e85d69d7f347c23383a49d7b25445b64ebb88a2172c41f46ad8cea1ab275ccdd910213ade48887c4995732ac6404eb5829a127a4aecc85143125064ae894097ef26245fb4eb390ba3ac63cc87709a87346c3df8bff1a8535c66b88d269bcb349458b8de49d5f16cc586877e8fc70cf413d86a50fc53ab64fc88149d57258c3004b679a4a2abc5b349d7920a245c4eb4ea990b6354a69ec96b1a791da617687689d4f28ec4f946538ca609da752c2dd057922fe4a488be96471b945914ac5958a3482751cd2116ad37c651f8df09d432c643e249339a4e25444994e9f8d4a09ea698c86310ca19d42c389671a6120c6414883104f5087e113821e9d3b25244604e9b9fb20a747ed4e99961a2ba2562c67515893a5e0a4849e837306e40e788109cdb2c3c64b81dc958b34843598b1703fa2b124b0c96104f51d6651f896914bd011e2f68758805f00bc0234e0f88b6383a5abcd2512d6349458b871d8e0e330c42f41f78e3a16d2062cf9f018a07da521cf9f018a2d5a388ca430e2116fe52185be862303147cf8310891f03147cf848e85d70314175460b9f3e182a442cf9f1109002e7cf800b1f5a3f02156ce6d055916d673685b49d2b290c85a4e939f3e3eaa748cf9f1f51371652190b68b731f4c5fe8cf1165e26242dc49619a42258448f8dc508253a3e22d88368d5b348458b86ad0c81358e21d85fc9737330c593896b1735011e023883288af113c6b184569d1b1214067844c9d171e545d28b969143227c4504d3d998634f2744c1550ba213b23d9cb170f6505960b2849e9287347c2338942964739b42f38b229d0f0a1c7e14e218d4a20c47104e019d0a3802617cbfd1a3e159c5ff8c2f1a353a1664780851a4524b635981fd12593a0e14a8d329d032ce43ef4e7f8d6630cc4084e799a3600f473c4e7d96721fda1d1cd9f074539ee68f827907760c7c1d54e799a36052c73bc56503ad39d60a68e029ce72ff45978be8921b242c421890c820f01bc02e8106813b02741274e719a3e15941d14e6f82aa380a1f9d08b07e64232736cd25233e33148d04a43a15e39b48578d25148642c2736cd2307fa42c22dbc5b71a4139ae6788b3918fd169660285a49cd3347c1a981d31c0a20ea14ec29d053209e2733c0c308ce113a6b8c4f51ae213c2732c65b0f61398e23d8d1e9cc3016c13c4e5f88ce392a72ec07f0f6100ee01d83d3075130b601d8c2c9cb718dc3168c809cb32b7456785fe98cb11d463245c5980a171272bccf717471f4c3ef49339a4e2e8c403419f833e24ca375c6eb0635308668f82790072308272acd27174630d2729c5d10499394625485d114b9369622a8da508a5393e13486009c9b121405b84509c97121405b84549c9318b4583435f818a0d7a723c92721292976693855114b939164c8899704ed390e6938bfd100d0a4e1dd8293169939066918451089a2bf452d85fe8a1716cc28587071a491c9e4ca87269c7f) (q (ReplayFast.packedGroup 6 0x349465d885b1672381a073c0e7012d194e3188d25034628fc3298cf117ba2daa329cd250e0e242c0d1885b143632ec51f833319e22dac68c8bc3168a2d1c4de80c31c5e172c228846d08ce0aa40e68737156e194a717c5b3090a324a504c94b08ce11622cec5b30919156620e8ecc8553282468f429785360a5c13c40ed9c6a10142038d27097e1674335855901d9048e09182a89bdf17a461a46498c921a6a449c891112637ba021c6d90085273e1c389ce9c1b349c3c08ba5104536f6383843b12c6330c5534a139426349a12ecd250e0e330c3fd890b14aa3c1c12e8dd29abf120c2284a4993f605f43f74a138f0208ac38f425d9a3e1a544e68ac9136e08d46b742119a4e197461a877b04ba35bc564821104f5217e6928cc316ae349c2b887071216217c24883211ade35a44194931830a200a419cd250e0e2b246618d270d1a29220c7ca3d1a4e347c60a865d186a1dec20e8d6f0d22200c4048185126103b602b818f106603ac0768a129a7301fc6af4a4991e238bc290422b844208ac44847358e061fea07ecd1f1c1a292407e86450e692e2e64e8f529427025c0ad824691f70c844b582fc8e73155c39c483b8aa63b4a3f8c90b0a95188e2308c1e873f18ac05a839e83570a040d544dd8f221dca06ec0dd01ca35320d1c1a31a310cd6693817502f21e043f8871e85c716cc54341a383460d0c17184a91a4e36f2171c1a305c6349c597885b066a3492171c2e31a3e0e1c31485811b32069c2a241ab82a6193a0d1ccf1070e0d0c692858105c6347c3118629095236642a281ab03460c9c5c542e39a4a0b8c1a1887e879701642428d6914260f2a1cfc1a705da2d42171c3431a4a33c43118581073e16bc31483871c6a151426e82e310b6030c71985a11a4a0d0c76485a70c9d188e6938c8f165e31122d3c707121623fc14a829f16a20bbc54e42e3873e16bc71a8cf1180a16842d38403080a3494199883b070e18a42c085451a4a0d0c2a3854d09ba0504764894b0c9e38cc1428dbb05c6188a41dcd27191e2cbc32e815711f609f43ac8f36873f18a41c38d2506860ccc3bf85b3090a332c65d885b0e0e242c52a868d099a324c13d872d0d2a27344e1839f15fa20ec5e588089717252c222462f9a7223c43174b4196822e2a6edc8ad1bb60a72789c2f71e253dce59f8be69e0f330c783478382e21e0c4404f719986265c7228cad1e0d23a647488ed17cd3dbe01e846701e53db6383889498e332c413c4c6d98e231b45f34a8f8036006400e8a8e8f0f1e1c83c4f6b92a63a227adcd1b05863d6a77ecefd1a353da667f880293b7254c4ed4f6796723d72209c4131a413d8668d82d318793d7e3cf8a1512f7223c4bd88969ebb32e43cf857916c228544bdc20112f53d6e0aa81dc9eb31aac20e4f5788ce115a76dcb3f1db53d5622e848108a53b9622e8510971b346c2a8815517193b6e2518ee4998332e466b4b1392ca1eca368ce450da1245e2058eda905f10ec417875c8f8b2c2c66089170f892ad61698b1292f72e6455a897b04f53b2e46289fc86bb178476542ad855a0d724aac7fd1bf6183a43fccf70e563b3a209c45b0825209e4848843104d156665389550dce21fc2ac49b19a422c5c4d84b759a4225ac58b8b749e37155c78d41fd8d6607f278dc03d1e3526964d288369ea728e45e685fe9a5f06140c48d2e9e0302d47804c0b98162e7c4034f2d85ca3cb27a8c0b7197d3d3e0cd8d549e9b16cc6894f4b99a64252238c4711b75104e3548412904f1e4c44f88269c1f383c69048379a42116c4fa86a9106d3d260cd8dfe8fa324243e886ab0859281e49a8a069b9f373c44c4f47813a07527a2c793112d3d0628785570aa2201c32e8225179936f66478dbc9e2b0b2415e4e83926a09dc3588909085924763998731189224744a4c949183d250e68f837b1285220642188a111010e664ff883686cb0d941cc497d8f3e3a0a19accf5191e0cd2413c8991b9e25f2412c2290e3d125641288271a690c066fd8b6681330c0404c8494917f2cc445f4f018592063478a4edf85d6124a76ed0a71b893b6e22f84569cef100c20280d31ced3a4e56f89989d2300f423380f09d0f1754042824a8ed306343b44dbd965236f2741ccc312d62e426cec9650f390c6e6608ea086230c443758e8706350f9e6dd83ed07cd0a4e149829116992be67ec8fdb0e1e3a0a568c3bb09cd2b0665d8ad0914b33bc68b833490231a9440843799a462be4560433982d221746ce4007800e0ce21b6c8a506f10ab6156836c86cb0ab41b24dc59b8a43121a7c34f1d2502e605c8e929cd33e547484e418b9639026e3ca511b8d359e6788d668b070cfc2c14af39a162bca3bacdb70ee903d616c80f49ca31f6c7a04de798523b6a6d3cedd1a35364676f8d22917f28f445f403b8076347a632cc651a3d1ece3d98d208f5705e46f345598ab2349a3bec6311b210fbe0a183ee8c2b058c3d5456994923c0216dc61505b50b56596877c816715a416a402d816600b20e4c1c91cd1297e7288d2690af159c6d341d182ae07423ceca4b14bd15c642b8b2d0f3a15c20adc15702b5255623189549e87183431d4f418d6224244e84f3f95de29fa787c8590e0a24242ba4f078f3a2102782c079048d02c603c80b082573c1c7828f0f02553cce0ab8f32988317a42e887b51a4d) (ReplayFast.packedGroup 6 0x27e419f43c79a420f1c6a783c89f23055c0a4851e8b472ffc2d14851884e2142503cd19006a15323c6cc3317ed1dde3c68777140d2d563cd8e1b16aa2e62299cc330a652c8e8aa918b16453d3e3188f4e9f1f0e446cb4f8d8c5212a44b74f879a46021446c841b1a4e2cbc79f4f85865e3c5a35dc6ab0e4a1aea04fc631160d013e027809e9f07348c19888d89f030c9420d4e8d9a32030c34582c502160af2128c25104a61ffa07bc6311d1901be691846300f63dec07b841f00de2dfa7bec3ff1a3d20ce2508631070e20ca746c3871d193a3e6908c331d1d3dee691846300f6106a7bcc2c51ab11ab66908c290d592fae6dd824c9447288c5f54e4b88c6392a7bacbff17fa346c01e8d1e9e87346c2ab8efc9a07252c5bc827496d712dc70c8b6a993b324463d49ed9a0609d2284c32113da0efa124cc9d0a12201a041c083049129163e48a449e7f17a42ea8c7e9e7b0b0c2d84f3997fa1afa69dc2c50baa34ea77cc5d5012d19a63fe86690c1d36a65938da8983f251c60f47c3818624ba12ec7c304b930066158b391801099e43182669d33349c13c832d09ad39f66928b090bf9146e584851a9cc32c3424843f180a234821f4c2d904950f9e140828307ce0fa41f88278985b347c2ab8019003630b21ebc3d71b7538d604080f68847108c693468180d61a025ebcc9114a22f5a488c90112221d72167c2cf0499386e3cd8a069c1b0b4c32d8d39029e193a511ce1b17d11abe68f89870de10c663578a230631381e68c84751779372e3eb8da9985638221b7c27506de33e65d68cf88f133edc7e9878892fb30e44be4d5d834e06345998d1a95fb1dfc68c44538b662c34229446995fa11a2627cef91a4d305e1bf83711ce6347a606c4631ea12f065ff8be8975f242c50d4b6795fa118c7a94b2d80f219e255acd270942145452e4a2599e22b0a3f9cd1b0f76163c3f9446d88da3462486c90d031a346a4e5c85b178124ce42d8c76926324dc5dc8e60925733bc52886b691f3213c39448af996e381a069cab51a35033606980cc91030fe46d046fb99721bec44d45f9989e31642fc487f858a2d6242fc99b189120ee2ab8b1a9067154458d47538032006c00e87648e1f2e9c76843ef9c8a0fbc13b4051870e014236cc9331a4d1abe5028a250631145e0a9851709dd19ee4c38f3e80a3014430cccf11cf915360d58d3886bb153430c82d706b919e60aa8c168ca72be41eb815e87cb18a44e740bb87ca02ea2dbc41d1e850146028885a8b4f28ec74c45819b9613b2215c42b084913562308da88237135408d864e84bb2d0c3b8405184ba18a402884a90b02069c2db8d2484bb34646788653121a332c12e84070ca618a402882c51a4a160425481a70a8a153c68f8f0701861c1c6618e3310821e8475a84430b4e09f43d886791e85189624185f30c49097631480510b0212a40d385450a9e143c4e7877f0b660d0c665825c8ca701440d387250c520d0c3908d250b0212a42a2854f1a3e3d0c6658f0681bf0f0c06f83be8c771334450461380fe35722dbca3b0a8a21fc5d7424580fe09122b8c90b1e710f76395890c84732c3414a40519a4e014411c43d19a320b4c74843cb8b7e22ba028c0511a310d2e1e8876e868f184c41d42d19a4e1dec596865c85270f341e9829280a334940288d270b022ffc5868a3b164e217a028c3471a4e2c9c16880510c523cf45ff8467106616cc0618450868f349c59382d100a216043148bff08ce1cb422885b310bd0b460288629080e399a14acac90a41014668c80511a4e08e66788211900234920d1c65b07ba36ea028c62900a1057e7ec8fdb0e1e3a6c14a83dd1819014668f80511a4a050651d887e80a3349c0288d25191e33c41a184b681db23e432940519a4e347c60a89530b02050425984bd097e252c0d18485139e39343f68e35088603b4028815f0db20d2c404858b079616dc06f83468347050425e84bf12962cfc2c08d271a3e254c60a8e0d1a4a15c40d184070886217c13e85b31e86216433d41a39a4a349c68f8c150efe270c2d9846d1262217a0a0c39f0281063e55886008283349c593890b1a4a349c68f8c1512a6068c2c081411a4e347c4a98c151c1a349466185710f92101c42f85b30cf62164722863b0e4a0b444958d930d5e0c845b341418efe323c10885b30cba1c7442f815706a2063c0a08afd0e6d08466938953182a38344858d250e0e330c3bf8c8f0b6630d438e885f16f608e410888908e6f252c227467b921634943838cc31a3e030c3f687371e861c8433d8d930d2a072440481c70ea51e066938781174a1b1a16fc2df13950a4e14b82928dd31ba44404833921620ca334c3210cd103f607e8f529da727e440c494996562522766c81f0fdd378e64a89728fe7378c3f9497592ea347a324caad0c911c7638e8d2496cf34946618b668c5f254c3174d939a4a10ec755827a9267329c6c94931947a347c4a98c15121615c4383841d1ade05ec49887f0901732b442045a39a4e23c440589330b453b2e5a685491055068e1c381a29b27349c60a8d929a73196c69c82789c5f1d446e8874a98bf323c7654bc39a4e30543bd8b370a0912de42d84b6968b349c57dcbff165e1972329cafb0ca51926554843b0d2a1922400ca3f18bd068e0d18d188ca7336c64588008347332c0d18653156f))) (q (q (ReplayFast.packedGroup 6 0x258651f8bd11a45255659d8c788c13246c1768a168597348448182cb0c12258205fc0bf006633e246dcd250e0e330c73048af91b61cbc45789a91445236e59d89a717e122be397860d1c111d3e3838b0d12161cac3a747e186e2357a28dc7bf167230ac5f744f188a216cc38e44a7977a1f8449042cd8a363482157c2cd055d052e693814b094e13c2247cb2f091d20fe4aa8d248fef30cc6ef42b59236242415a47979a4a10ec4af8a3b1cf91cce31887331a323494396872b1b2a2a6c3e189b08e67349465b88e50e5a23b459c88af1b423df468c8d2511ca1cb447688af18ee2f444d844bf99863d7a25bc0851df1123e6488b40862b118c2be42ef82a220fa04cc5e90b9e12da049c37b1ccd01be396806f0c56123c03788e50e5a3494661872b0e4a1c844208f070e0e346413b87331a422c5c0498d2500de239466188410f42066c25f8e9681271fdc4b48d1905921e5c661862b03360dfc1c8837b1e02347c15e82ef0126348c20e8c79154e2e0c5578e0e8127101468c8463062a01ec4c1806319ba024c08680988fef3494396806f0e561c9439088e51e0e34643998d21162e09dc4b4862b1b2a1c74691473384ee25a431583870f86348c38e85b308a2119c2db8d1e8e63284424446f7897e110a037cb390c6201bc396848e80df23944768cb91b421fdc4e5872d0e62348c1ff8d1f197201bc693863111ca236c68c8bd113c2260c690837f0b661bdc4d78aa11852383a37bcd19097901be1618b2911ca23b403785e90e6501be59488e50e5a23b437b8d2300de346423180351d0a1cce65c8c7e8def2ca447687f680df18c43998a5b16521cc4472872d11da34644f08cb90fee31fc37b8e8503ba025c03783908e672ca447689ca8e632394398873308c222bc6924e0b9a4e0ca43394a2b9a4228445154ded9a3e2bbc7b4492399ee248a187c32f061e1062345ce1d0d15371e615833c8e5326343944d7f8ace288c5f9854f1e491ce602887391a3528d659a8a3499b7349c04380851d0a38f41168248998b02dc3504c31967230a45f34b3d967230a459e4c11996e34246f68c7682f71c1c0bd45078d62141a36cc629070e1b62605c085048e38042ea8c8085cf21fc6be82e68603349437f8aaf197628fc1808ce697171d6c09848bf933a22fa521ca3f165e3bba41fcd2704f214547c24759985234823a8c7bf1b511d2616182bc8e6f0ccc7b546ed80a2346a36cc3f9181918be3598c39093115f668c84291c6a09e2286cd1f06f6355a25ec2d30dd90126024827486a706442be40c59486031468d43359a4e29b46cc851684e73314692422f907e0ccc1d2422d9a4605ac0ba843b147e212a0ebc5d10f5d062625f84bd0b5e252c0c483870722348403c822f106906261a184a91a4e254c647859f167e08b4139834303ae08b44c78189097e12f44a584a91a4e323c31486f31b8e3492139cd1b0db2305432e88bd171508be1818e0b1a4908b621384a91a4e0d0c64784bf097a252c6cb86290b5e1cdc3da808712a6167c59f822d0db2305432e8b8a845b12a40c483431a4e12fc25e894b0c52349468d86f30eb2323c6b34189868616bc3148189045a04f409f8b35132a3b22116c53f03ad06261a18ec71a420e1c0eb899506863b1c690838703ae05fc0c48185030e16bc25f84bd129609f43358d7f106a0c0c2548d2712a62cfc6478c0b0c5224bc4e1844d088a11ec37387b51a4a16cc51c8cb70e921d44317822d155a2aa46938953191e09cc117875d19b63044379833506a61432317cc311a3630541a98c150c5d3b264e78d209d8f34942d784bf097a252c13e866b1afe20d41818e0a9aff09f403c866a83af12fc25e894b03ae12a43148b3f0b3e35fc68d86f319e230c625f84bd129618a437984a91a4e323c59f8c309aff349c4a98c8f0db2305432e80791717055c162824683af12fc25e894b0b5e18a41a18d7f08ce11ec2548d2712a63b1c23184a91a4e323c3738467097a2cfc23d895314722e9c0eb8c051715075e68d847b12a60b247a0803f03ae3cca763cbfd100535fe6bf8ba7058a0aca6bfc44f0e56113c22c8cf51e9924fe13b86ab127d2d5609f8b54869f0d3c7c480b9060e3d947b18d7f1f1506ce0ce81b29d6f26447b84b6788ce2d9a73bc3731d9503f607e8d228c93192468d406f80de34625edcbdb1a49386e0618f789b9704fc70d491d94762472681cd031a3133e60088cf889ab04fc26a4335866a346a209c17108251e0e0bc87828c47058c3114dad9b5a39da60fca3b1d9d2b065288ac08d5b04f4356425d90c6097260bc387182d2cae5958c1e89a7066c6e5411b89a6046a28bc5171a4d19ee51d867a9d233dbc68c4e1189663b6a39cc3730e71376e7488d189817302c6934dcf86f63c6a61bcc371d6d31062ea8c4098f328f47634c1b947e3b225a0cc7f1c2231e2284c37f0a11099e3e682669497373c44b40ed983603b2458c8b11bb524665258b408637246418d484d948221322f8c46d0be1187e0a18169196e187a7ccc03d119924ee60e893a9f2f1c8c18941dd8bd232447428c18809f13cc02781dc9f2b30143df85909f272cbc79c402b879200ac1df4dab82aa0b0c6d54b9592c62e52332c333064a19946914f819f02348a69acb291a112a566928cc3152932865c487fa9937326c6508d349a9f) (ReplayFast.packedGroup 6 0x19e469187739836349233cccf11e6e320c69385e9165919266788c1b0b6e264470287d91e6e3c4c43187c11a4e309c39d8c830ba21fec2468c8b165a2e243ae8d1b0ee623cc32445f180260034395862d0e5a074c1bf84451a3e0ef46918427030e10143bf85b30be20a2c6e8891f02d20bdc14584611a4620d443181691a4a28fc3f3848d1a420aa468d835b1f1a19e4693491f8e56101431681d306fe1dfc2d9872d084e35bc6a3883580f20c0c41a467999e23cda154c051055117c61458461080a349451f8cf1183616dc75b89911c0a3cdc78988630fb21f046938c27123e320c2e88c8519162cb419d8d1b09ba2a1a0e9c7251a4a0ef46918a3f084e17c467881d28be3349c64789491acd0f961bd8444855313744d7843a83a70a2c230872b080a34941de8d23147e18b4213872d187601e403985d10cf20c0c68d81d31a4a351c63c85b31e75074e2c382770f8e2f5426e85f10fce12346908a6b14e210ec4e184671a3e0aa452281c703a60f9471745f19a4a1cb42d985f10ece2bf468f8a45070e348441f8aaf14e22f926cac17502d6374a1dec00d002618b4692872d1b2a0ef43958f3914413656316872d06fe1cac6ca43bd99e2003400983bd0c5a0a2c69284270e5a1cac49784631a42114c6148b3d12ce1cf46a34319984e0c62798cf311a3d3ec65fc87c08e7b1cf439d864093db0ccc4f649359ba21c846b789350c5d0286050864e9f5b07ec106889497cb116c154404f97ca013a741cc391d052d560b4886316aa320a5f2c10309d921e60ab808710f22f927d5c0511a453ea60108019058a196c72e46039a4a28f430149438666254c4a1462382d2149c311469b8d36055c28784ec9f4f00fc01e87ea9f4b1c1c58687fa9f4722b43c9870711212aee05a8aba907320e432049039086242c4814cc5998a34627a9c9811ea5380e0428e028683004c006840b06813bfe2ea8e958c5212cc2e0470f8c561c3a386ceff1d2a0fcc3864fa188ce3d427c1cd2308ea3e0a7b3cc2b1ecd1d0e48a87990e853ba6586854a9c7f346403c83d0986b349c00a83271dd11b5659386d4923f01e441a80b1060638ba319ccc31c7d01f6691807d0c651f2e3e587ee8ef7349c3bd8c35128e09da31ec63d1a491226690845b091230e4354891e9f3f18c469b4f9d810a17727cdccbb1f3315b463b4f3986fe0e1c5ba481982fa1a9440c4dd99a4e30543c04cd19bbe37646684c01870e1a1a27fccef18010efe27f83be8e8f0dfc1b88f391a3d140e1968278877f140c1df47458e8a1d1c40641bf837e07527c5c3d907ad10ce0f58432962719d45894f899a3e17442ea8d2717fa3da46914f6d99763db270dc2ed1c353e162f480969f03119c1b88e4c995f063426c495d995e2572694c6311a51199619386651a4d231e43288c69bab04746ea4af18faa26a45784e079eee1f947034f798f120da27b8c99116553dbe23689c29ed7323c58e8d269a9700640108d609a3b1f4c6158bf291571e84484880c805700ac13c43f190361e540bc81751a3a10c461c83f089771f4c67b8d72831712ec0c548a9915222ac1f99094892730e46a5435f86be124a0efce2103bd3d7e19988689e9b34844c488369e833c1c6444f3b8ece347a799cf571a3d3c6e1c8877e9c0f3dfc784497d890a34844be8d249baf375c6934777827e05840b488630eed1ede68f8d19007a11d470387b6920f241c2ca4e23810a092c7438e228f4717940d544a781e61e8c2534667810e199a780c38706e23bbe68f8ee599e22ce45d14edb996e28fc6414ed78336033c7544ed385ba0ba46994ecf88d63b92579cd23147617fa0bdc143122a2bcc586817a913324543838898908b30cc4224ecb9fa23f9a764c9931e710e8e5fe83a29d8f2c244f9454b922a152a51bcc8f146d3ac65938c2b173134763dd8ed29047208c6934cff99fe201a59dc38716752f865f0865a989f17a4742841a88e711cc68e480f9856203a2b4c56905aa342a623cd27191e313a411c157188e38644114e439a4e2c9c478827b129e390a398c6a70e613a8676b827a87473dd42b383a31a3d30b62b385571c1116c668f85b10aae30b40b382789073071c41c423992161c1c11c4e8b8e0e2c342664a5384f6228437f889a8e6b242c3838a5487470e8c1d2434d94a61cd217ec3bb069a0bf273ec24b049e17a47994b3b86fe0dc459d4931879a24c21d2c5671eea0e92730cd23010a17547c04e359c8a3e4a491c99f1245375e4038dd7104532f64c98bfd14450b563ec82d4922732f44898c271d41383e1e683d31ac113466158e8a8997132c26882469bc319d46184d5f98523cea58ecd1b02aa2c726a6cc2b17cd33e62b3854f17dd319e5a383130a4e25b246bc5e90b9e2d022eccd1f08ea00f446b442f9a46176421784189083216c4204bf18646022a5decb391a112e0e034804e82cb30ac2c78814828f051c0b24b3b90fa347a553c9bf1d6124c619583aa8f9737843f4457d9a32346c00c801d006e24c43e5415182a20bbc010857c8d8b05342e880688417084c10586c495433e6468d4a9b8042008c690837307760d342bd8d4c8403225c100888e9133226463388908a23349c251851109e5284623183b89027207c35188128d1305cc0b58d1b13f21a6c68c86950d1126be352881f08611896174857f0c49)) (q (ReplayFast.packedGroup 6 0x227e68f827907760df6233889e85070cc41be8c6481070a0c04148359eee20d21f9cedd0fce0fcc84840bf817e09d224ccd1f079a126248ec19b0e911f8e48787bb0fc5244e0d7804a8cef19dc1f38d1e85eb346423182f48bb7176c77649019a4e12846b8420d8cea356a073c37f06e2039a0fdc1fb041a224a47bc37106fe23be5ba8d2491b31efc36a42039612080a466cd230662173c7bd48ab8d1a1f8a454c5ed0be62d32453c27b11e23af244fc039124122160428a1090f7349c4a78e548beb18c42fa487599723e6242fc46311b1214620f882f806a2dfa406c52718211ffe58086af95da2ba22facc050c6e146a24acf43012a30f21f0c6af141a2efc668405980b220321ebcaad092a20ba132c26104ca1ffa0d1c1a307c2196a0d1c3d7034516d62fa8efe86bf0d7c2da44df9f8616d2144c28909bd04de09b8135171520e62798d9909dd0bae1758f091cd2360476f48358a8a3dfc7348e071eca3b7a003c885000d1f9e8548dc48fb3334c454468599a6425a31cc92711510d867f28360869f0d3c7dd400b869e002a05cc0b91f750316062868485d70bac31c47cd827e05a40b08c2b0d9d1f2e73b8d1e8f8f1ec473e4239847234923e0c89f17b51dee3bd8874861f0c3c69147a782d228d23cdcd6f127d19a641f86688f2f1eec48088f311dd067e5a1819e8f233e946924747870e1d1a3bbc3711f411dc63188ed682df05bc455473f803e352a1d2cbfd07491cf67458d248e77323c627416782ce347a39ccca311ed1cb60bc879686eb29444b040bf86ea02fa283c5071a410246251809089ab217426a441382d6104a392c01118691bb659b8776869b3494586834c8d5b33ac489467993222552339c13f0d59195e51e89488c83263c5278b2a8c5f261c53f400791163de400346298f7e18566028cef13262fa22b5cc330da51516175887a8a53348c2058f828a1f33c4597876a894f3f0c3d38eca87bb33dc1ee4499865a1dba1f8ccf11672272a1f2c451090e34921adc7cb1a350d4e692896b10a10d1659c88a6844b1f34112424d8b8e0a7c1264225921e18ba0f8c2c91bb5074e6e08d1a837b34643aa8e6310dd06060c08d18833f1e6c1a2419789321e6c40a81bd19a90606692872d094e18a40c08d21032e349c42d872b125e348c6788df0832f1f4c42d84a70c5212a40c08d210e560e1c396892f1a4617e469289610e421c942308dd103a6109c0cb8c2b0af607c4692860515562abc0008c2b0af61f8c5418d1b1b2615440cf8e211eb507c65418d6f09321cfc7624197894e18a425481811a421cac1c3872d125e348c6928e2d12c21c8439281d3084e065c253862909520604690872b070e1cb44978d230bf234944b087210e4a11846e88427135e0f946b784dd150e1cfc1ad41979a36154461581f106a615146788197044a16cc34643e59ba23494213860508760fc439d873f1a8d0d4e2a8819f0a8908962a884610952000413b85871b961e6c5aa8bd50ad6055c5cc8e0b0ce613cc69183230a52325400c865b0c9d07c62a884a90c522c540cf8403012106066148353094e19e40c0854f03e106061a9818103e3379c68f418183e20f943968d25094e18a44b5822503020d4c33c84a9084e119c1bd850f10a21fec50f8b3919e2174476c87c917e6300c2f88bf90c2a1ce439e4615955624443d9450f8b662b6c1de41f18e5a3494253862912d608940c08353084e217c6f38d1f077a16cc3fd81f10ce90f9625386290a1e195c1a9418194a225840fc852703022c5c32043bd88ce0dec2284353844a34941a98a571add0d4e692896b094e19e41128cf107ca346c2a884a91d1218546b74197832e38c478d4225851a129c33c84a90c52074c692872d07221f043958f8f1a4617e458b8d25094e19e414681d307221f04396872b1f1e348c5a1886319e23b6c1128a3f084e0d4c4c483bc86a734944b583528bf325bc37643539852080e41c8202844b218c3ec8791168612a431484dd0ee2346c112855106a617e23e0c169126919e667886788f6730e46ef833d04f519e61f28d268c9302142ea8c1887cb129c314850f18522ca469284270fa62fcc32485b91a3e34944b584a70c521cb45e583e51a461cac49787b28a1f349439681871c2a34c469143e597fe346c7ba84a71796143c3148d250e5a34c448e827d07ca065c46646498f36099c5a98abc8be3349c68f8d2306620fe434045ab8962304a2b5c5e90ad63b6c69140e7948a347a071c42901c6039a253cd25084e1cb4392872b0e42129c13b85f11a3e119c32483710b5616cc6a387068c9334944b48d21133a2c5c2cc8c290e79188e31687c28b5711542d584508be31c9439084a704ee349429385b71c8a3dc469186231a4e0fe4231833311b1129e77283bd851a1cac39281d30e5a347c5b883bd1a3e0a345b888631a4a3c1c0b48cf11672306c79b8edb1a4e17a40d58d1f08ce18b422282c51f522ddc01983bb094e343c69043bd9a460c761fc8e4885530c9c18e41d39a4a109c396800d00260a2c31683bd1a4628fc395840503a60dfc0c384450efe118468f85b30be2192448f85f10e56101431681d306fe1dfc2d9828b030e118469283bd1a4628fc0b488631ba21cec3f3848d1a4219e43e382a88cf3074c1de8d2310c634942138a3f02d20a2c0c384611a36) (ReplayFast.packedGroup 6 0x5cc39641c782c213520c8c6371ac903be30581c680d703bc6938d2503de213c6788c1b16721adc30f8d2314b20bdc03580190036007418e8b3919e20b546f389891a3606443c3431d9a422cac1f28d1b05922a4216acd1f05aa1432035c1ef1a4a306c6918cf1109e1adc59c80ef1a4e01ac18e81291c3a0dd43188ba287cb306c69185f51c3a2f4218ec06b03de3494678884f0d6e346c70e83750bea03bc6938d25183633c459c884f196e3684141cf831a3d01ae69281ef19e22ce418e8d210ce620342998d251a42213c67886b714b22ce430f8c1b1a4603bc69383e51a4a306c691846319e2213c59c80ef1a4e379c141806b1a3d0f9668d8685100a2cf2035c84f197601aa141c4a11a461f2459f853111aa347c198828307c901ae6d0806a87cb348c59f892911ae0fec7bd43c1858a2212046c3fb011901ae6918d270662235c687806b09ad0c760f78cf1109e349465d890b0e0e22547358b390d6e187c783886d14b20bdc2b84319985228a20f7c1ef0ee50b2e68f8989059609ea16acc291a1e35fc4d1860c8597116c4dc41ef81de349c69183f919e20b2c68f84b1119a07bc68d87c91c922ce43ac41ef9a4e347c19885cf0bb215940f742cb8596188c69142cb9a4a34844c48c290596379c4928d1a8597348458b87311086330c16541ef88462dc2077c42f1a4a06c449280ee83170c941d140ef9a4a0b540c5884d01de0dfc2b48e450cea347c69080c3063903be4218d250e0e242c47f889d1146240c356884d05aa06c432b861103de35bc17b862d01de030c243831908ce0dc42288cf7088e169a18cc611164e347c5fe895317d2337c18c431d88ce0b5469281b10c5a242c69280ef09e20f944b48d6e8633347c451889d0dde0c620c5c2d5085e348c0c5831d13262b7468582c91a3e211c01e80c307810c766928d2303160dfc0d8831c8317349469181b10c5a030c6928903036203bc4218707121623fc0f783f908c624bc229818b105918465938bf5183a35aa0f7c6ad164e34846148b171ad62fec308418b816e06c41fc846305aa210c593892f1ea207bc67b8b3b1a3e24ec61387790c82062c3ed8c4905ee32245028aff0d5d1b8e3838e2e885f349457e87731a4a06c43168d250362348c3e18d1b120634843e48d771a4a1dac61486370daa05fc4ce842f1a4206c40618e14885f348c6538b271a362ffc47a87850f922764664842f0dc61e0c45345719ade15c2515ca2b13e9240e6658902921b0dfc4c384569207210c374ce2d1a4910be0bb86e881030eec5a68081085d23f65868dc891a71c143fd482d8e561fc2404c3711e31108e2118d268597242c16548058c6223f237dc8a10df51e1e1648a8e831733840c5477999ee32f2328cb310ca10c56010801f0032346405b83148ed72c9c3b545978fa6165a3a7c2c9185d1ce61bb8738838f422c6908f4b038d1ce601e8565064e3afa342c37f13121762024ca2d00910cd62e883348c67008c01080d684c3006400d80d6838f3b743c383f28363213c5a1418b95ea1ce20c1c1c703622022077c77301de1a9c0c18d230d0a347c5808d20830703bc353868501de349468c8d231a42347c0f7892681df03bc68d88f50f0a346c5ff880481df34644928d25120623c40778d191a46062c34281831a3d062e5a78d210f8503be07788d31a3104a668f803d08ea0cc42ec8d9f1ce103be6928d230d0a347c66182d5108633dc5938d19007a240c1ee8b0d0e6a23c413d800512c603bc2b385570aca04a40c541ef87f21dda0c5cdd71912098431941839a460fe468c8475031602147308d1912960f42094c1831a2103be68d872b19ee346423a890d059220b40f780810ef203bc094874e940b330c3828a05193d234e70e88d2969f30a45cd46859a4a1a146788b2f169d1a164218d251a32348c1fc84630d0a030c4e185b91a410c666b5831910790806100827a8e1b1c348604b5391ce23845114b4399e2123a2cec4070b392cae68f837107a60df258ac8e111ce2f9a2d1cd27164e168a580c3710c5a387479a4afd909e33d45eb48059a3620145ec4aed870e3e3248bc017002a2dc448b4adb88c2137250fcd23147e287a135cd2512d209ac6a3450d9a3e14343ac8d5695830dec3ac478b86ee238a342cc911581182e7a583d487e741fc1f9420d985208322f8c8f7088912c669384a91a3e153c1bd85f083271e2c30540e7870e039a0c8c193032230c21f9c68507e5108e25884228eb30dfc1b8875917cd1c564c287148a632cfc29885670db513e62b2856709f2347a55ecc070aa21afa53fcd270a2a24023f3c34319051e3e40f878e87ab3b741ea87e6850f0a1c71549d38d2a274a4b9ca3b12e529ae2f48a6c946b26bc6c948b5810a22d250fcde31a45129e2538faf0f112846236866280b31ad402c49cb9a3627e413d869506b5263e04381bc92df0ccc41e485f90be348a4b0c7bb1dc5255623684508be3347c6938d230b9e117c2f8494f9a4a2c5c54a426b84d6183a1aad08106a925263178d24928f058c0b48f1f1a49080e69082031a4924fe2a88e888b1332e42c444119a4a05ac6fa8410926b17ac2e38e94926324c468f4927961a1cac48fc90b1b0d07c60f88d1891830aec6be82b68e2b251c46043eb86f63d5a06bc0d707d61c5205ec0bd1441166e2cd85a10efd))))) (q (q (q (ReplayFast.packedGroup 6 0x31da3edcbfd1a391f0e23f8ed28f7b32dc5948c8f147e174a3d6ce1918f91ea66918c8f0f5909863198260857f18c415f47a79d021f3c3ea880c8f1b204421d467f8f9e19fa37dccef1d9109960bb88490df5094613282510c011e2e0ca8dac8df71e7c48a86fa8f0f262470f429d8fb6265c5f440df81be0a72111c22310491e164b4880a86bf22b453e42c3858638743fc40c59ec63ebc1af80c51a523bc2158c9bf1bd60ac2281cd2702aa174403485031dcd1e0e13b86751281117e6028318858f102c22f845884c3098414b82c68cbb348c198865c8b9f096469645238b9e3492081cd270aba13b427981030a4609e23bcc277195a1e6452542fd9a420bf413c47579a4e153c53f42cf9a2e33ca13fc27f059d1d461618cae8a07140c69381530f520b523a1ca3f1a111cbe42d89091eb91b3e68f854f06e60cb41e6882a8d371ad440b458580b607520b0c16110ba161232ec45f00f918f61c3863c85631eec0ce82b08cb31a6c0e9463d819e12142e545a98dfa16a231dc4850fea172a258cd270952346c2588a5f020615440aa85d103360b0c5c14623990a32aa0cbca83032e10746c9460b985617ec7228f948bcf21743a143d59dba0f5431982611d3638aa2ecc1591b7d0d7e7bb835e8b131ad4367453f94ce08021f2ca3d07c914f669e8e510c1914be668827a86bf346c7b187e506bd0f964b283e48a1b30cc3df8cd08a1730e43cf852488f32cbc1c643818f2a0e021fec6b30c963792119d15904650cde89b8336878b30cc597899f19de0ec65ff852e871b2ffc3df8bee843f087c13d433b925a348216cc8610ada0aee4b382ba857f0b0c1e242bb88c230e42c44241967234f203ecd2307f601f203dccf10d6d019668f803d00c901ae03585d900f6063479642338a1a2c8a0c2ce7916e103366908b17145501ee0668c9500f62cfc0358d25196e28fc72d8c98819b0614691807b167e346c2f38d250466030c0668779182209045e88a590e5e0aec0668d230bce34941198d1b018601ec59f877918222f442fa8d1f0cba296c42f42bb9a4e2ffc27240cd9a4634942318cb7030a01ec59f8d1b1a4226244ce89a31a3e36dc32e82bb030a34842f389891a3e3494691823308c601ac061837f0c6e06445e283410c760ff40668bad18c10aee4408f86830b06143bc8d2300f62cfc68d85e71a4a08cc6088a5914ae296c0618463138614f42fa888d1a3e3e0c69341858ef2348c03d8b3f1a36179c6908c291ab614fc29e8b3f109232e46d08b0702ff08cc692416d975a2ae2066c2ed1a4a2c5c311407b909201ec69385e719221de45978b411a4902065978bc080f72ce469285e701021de403d8779010200540098d2502fe346c2f3806b030a17d4066407b9a3e119c4248ce919762d046d08d2300f611e2040c06b018634940bf8d1b0bce08cc65b87791c4a28fc52d8a5914ae348c3978463030a0b940408d2318521e0c5fb828d10a6347c32e8b7107fe1d42040cd21138618c42fa86270c3a347c32e8ac11012020468f85e7196e389451f8d23071a0ec43b78c0909c9020632c8147057605b416c82c102ae0204490876f18123e9a0c2ccb71c4a28fc691846314ae29643978a5b0466030c42484970bca33245a08c87191a1e0c69089c30c6217d47d88d1f0cba0dc43de8e5f1012182c2d98be909c61c1c0fc8185184e0afc5db833b0eae18f413d89630a151e0e6148de117ee3df23bcc06b0e5b030c31b8b648cb309d405f80331a42196436d463b8022005c1bb8a208c47349438388491976352448d8ac70c4621c4436863a8cbb0ccc1988d270f0a324457d417f82fe34942f38ce882ff34940d481a71a36179c0bf8cef0e5a349c597848f1a1a2f02119ca5119de2ce4608417f9a4634942f381a7034a06840d48d1b01861de479586370e5a349c3c28c91165e2ffc247865d17822154429823304ee05fc4358a268ef3348403580c31af606a40d38d1b0ef21cb60d081a50e5a14a468f47799a4e2cbc5ff86db0c6e126a3accd251976234a3a8cd230db6235c305472d9a3630140d4872d1326069c6778a228e632b7c60f472d8e5a26442f389971b6e34943988c95147e32dc50c473186fe030c68d81a50342348c2fa8a208e5b179c3968d2519d11cb668d80c3034a0684691840b08c61cb468d8c050352069c61485908e5b348438cc5f5138517262e482ae8e2f2c346c346af961a28ec6de46ad97fe1d4226cc0b509b11a068b087168ce7349452788da827304e423f8d848caf1a7469346419a3e2624530463b82fa27ec3f446238c76352230fcc95167236dc76d42039a4a28ec10146119a162232040cd23066211d4040460b97fe301460486808bcf2c8403543dd98663d32035c3dd1a36349403585e7124a17622f3c84f125517665a48d2487bb01ac1ee45cf92d6253a2d5cf1d18ea342a2b8cb17150a16622b4c8bb0a1a14ce28c914089f344d427c45318e32455a19bc3372295143662688b889f331348a544f1a1aa22ca005c00b1115135e8c585e683ef462c0fb44d5810e1a5a208c17508210f5e55483d6817b004c05e44b1927e349a243c55109f1111e3df878c885f22d469141a39f16068a1bec37d1a3d05ee09e813f02f5108e0b08169154d0f960b187a6871b0fdc3c5431d871a244a17bc5ab1a4d0b5641c8d2683df) (q (ReplayFast.packedGroup 6 0x11e04c804707f201aa03ac6a500ea25e2023c04700d7348c0358772808f01ac04c808d0186118c497804710863c0465f81291a4a05ec7a0414b8e5608e2094c099008e030c046892f08c6052c0358aeb197e34942d98927104e330c3958520808f026403580c3011a24bc67b87d302d60b240948d731a4e0b6c59c8e57070e066c254854715d60af402387c2825330ac03580c3011a02644978cf708c61f4c0b582c91a3e04a401e83711a4e2bac5938c2d07523c341da83250f1a2c0c1aa8401032a15820a5c90f00d5022668f873908ce00f4504898d0c2e248203ac7611d2101ae692836502fe3494061808d013205ac164856900d6256415b891b0296348c64a807509f2285a03ac16b011a02640a58d23192a030c16482b705d2255c37983750ad2347c233803d06e2399c04481511a4e0b6c39c8b2b124215945a68729079a22a4786822f0b86011c03a82791562130c144417f90921ba20a8ccef1a46310c1a2861e8297030c4ac86f3125e33bc740892f05920acc68f81290e1a349c00a818a8133349404c8d2319d10266046816b0592030c2318d2506ea05fc4e183f707f6263415988f900f50236046809907f2348c692806b0c5e34845ba899d13460e3204ccd210186026208fcd25197631b44f940998d3223ba046cd250c5e1f4c6908c3319e205ac0d885b91a4e121c4c482c9018633a42628d2308c6090408f8ce91a4605ac3178d2100d606c42dc8d27098a1ccc18a819b05921f4c6198cf1090e030c4848849127215f465d898909420bbc28a8d9b0132052c52b8a590f6e0e4458b864b011a269208fcf73023e17940a841b18c5e05ac6928d2119e21f4c68f803d08ce030c67481b107fe348c69386851861192e619877507e918be0b582c9018618bc3eb82b28c5f348403584928ae3348c6908a47162207f21ffcce91a4632ec68f837b17760ffc6938b2f102d13163e9890f0989131e57784c68ab334844c48c3307ea3a3a263ca51189218ba262cd21162e01ac61984c719e2213c64a8a3f168213144de8ac4898f348c342833b0e6626f447441fd9a421acc619899f03fa384a24bc0c30b72125c3eb8d54892f2cbc61985b90de61b4a0b5c16b00d608ce26f8d1a80b330ac02c416b898e01ac68d87bf1a4a30ac24b8571180a08cc0b58d230cf234946618dbf0e0e3b0c20e87c11be505ae03580c302d601ac35c416b97a2212459c8d2519861e7c3df891502d6333c2ac8e4f14a515c66928cc3098e01ac68d87bf0186347c23383710ae2348c67488111a4a346c2638d1f0ae2348c03587bf1856192a408c9c308a2101c2d989150e3a1a34667457186e2119c692806b0f7e030c2b886b98d7234922b8cbd108a216cc48a816b199e2a521a5cd1f0ab60d2a160c2c11d49131e68d8d25098e34845ba89a3133a15c20f7c1ef0186119c7338451080e16cc65442cd9a4230cc6a882cc8f6f29443db43659976212438383648adf144c2b7480f8b6639023fccd211a3e116c0cd82c90c62030c6d28b17121a20dc78a8bbf021628744db444b8896347a166cd2113323a4c3598ae5059907f635981fd15a624f23fac9e919a10f8668f8aef130e0f823dbca5b13c11e3631880c3125e349457e478b8f76243c51a44f989f23dbc50f4617876a314a2e4c40b181911be3ad846e8ac3346c1648bb90f6e3142269c47d0ac2185c2e4418b964e11d44c6818b09a51c6e5848ea68e1b0b2401e84090e511b9640f88108d731efc48a8c2b0f3e330c24b867309be26bc6df8ec319121cf452946a38dfe2242340c993139113e627c8d228cab245464b878c8c97330c51d8915161a1abc45545d995361ae20b6cedf02d9013e693855102aa013c52e451f82ae147a298c5311a350a461488d328057042401541fd962207f22dfcee90bce2b7a2cac81f10261a8c75c436582f205d40b8891506c914c634a8ecc89f32bbc4b944df8f7e30ac19e44d790d21fd45c342ad8892374a119c9d31a3507de4828594808b13e4119804483272e145c040458e3622ec26b82ad03ee01148aa81930a610d864128a1683271954898400b869e002a0b6c19302d90a1e2b68f6682db0a1c26f836081a31fe4068816c8ad31e2c71445599986371c667880e8a6730ac2ec4519961630da1c6c2250ab108ce8a085bf0a3208ca1aacc2b164e0e3219bc3550e19099619b85690b7e1a0413291550a6614c219ec64b1b860cf22c6c91b121e25fa1dbc7cf162605621b2c8a104f61e4c44d42658b1a0edc1b2416b82d60992357c17302f21aba36fc011002a1b7a0b0c13f02c10aee0a18163057502f600680bc89af456c26b4681a2b61a02022d15b0dc9010e02280428e3744dc8a245bfa26a1c6a1dbd161076d16368b0858c89e316fc278444d8c6e33d422647838772346234dc91b03d61a6a0cbc1971a4919665be86588c1b18343c1422f970e08ba3edcb270fb51b3e3278d188ae315c469244118822348a315c6cf184112ce31584b2904b1f4c6dc47398e72347a3fcc011122d12ce25987f886830d0c5978c8f19e23112068c0d10681205e4248c9c8a971aac2a5422f845e212a404c99b1d390ffe52d8a5107fd201661987bf067219d436b47f986e620ea209cd211a3e104c50647f586663cba3bac6b10ee91e9e59c87a68fd315442508b1a8df72cbc37d47ad8f5a) (ReplayFast.packedGroup 6 0x110c3168047019e2d44768891b1a4a0fe4691840508060b140178d1b022a347c6028061005e346c31680cf16a2110c08a8d1f180a0bb44ac808912360fe4691840508062a9405d8959154a30cc6688d2507f2348c203805301d703ac65d40bb98a600fc057c9b708b60c02030cd21090a014c3f68c5309ce00fc4db8f691006097c7c48a3107b6349c19984a30a2e32ec05d8429051e01fc0308cb1015e3e8c13d402d8f3e3c3c661802d145a14f4690402d82523484232848500a600b468d8c531a3e1eec01f8c050fda26dc12f8803140225146158cad192e0802094cd250a7a37fa08dcd230601045623380331daa0414662402f8c5a033c5a882ed12b2110c0178089123634941fc8d23080e0b1456a8acb0062348435a810518660fd46d9843b022a34846198047058a2f2470883b5010e03e208ace911a3d03ae68f8d25087634844f9883f0b6637ec37f87ed08250226221827d0c5a033c5a88ed1123637fc69280891a3e264465686bc81130dfc233802d1daa348408a899f08a101d66928d19008e0b240618d2306fe03ac0cc819508861a6469080891a32030c0758199032a110c34c8d210b1a34944ac8d2306fe323c08d84431a32030c2c68d250592348c1bf8467088a114c5678ae50d1a01d413d843b04b6180208dcd1f132e26444c989531ede1dfc2ff85b31c7210ea044cd270ba2394c5328155165a0b6c531808700fe2634044811917e2264c7198f6f0efe16cc241868d12e2000c081829104f103ae68c80470186163469289590592348c6ff812906fe34640238dff01862d442c68d250592348c08d8003049a1a9468c80471bfe030c2c682c91a4611a42338d1f132e26441db84671a3e11ac22e8d2308d2011c6ff80c316a216344ac82c9010e01fc0758c4103be05ac3da8c8e82d71a940018d2702aa040c678858702d61f9c53881c912f235bc2f382e917d5077e69188690cc61cdc6938d6d185626bc0ef43b794ca349c4a981c912f21f346b7424d849a34646ff80c30b1a0b241db8d191bfe030c2c6895906fe05044cb899108a216cc71c43b79a3e01d447288ed1485093669385030ba2394c532815505b6347c051807f020605044cb89911c6611442418dbb1a66161c1268f6c82370dfc68c804701862d446928d230876046c6918d2508763aaa08dc27b0d1a16cc56b8e3308a211a4233846b1a3e0edc0438869170e310433187371a4e135c2ae8d6d0d9e046c7698c5d19490ede02382c914ca349c36e41299a4230cc4d18989133a37943fb81291c42347c001872111da3d0c77e85030ace3c2a1dacd2310d2198c39b8d2710ee135a028c2b300a23a8a1d2c9150f3e20646e9409980022b7456b8ae515c6349465b8ec10f1605e44ca8d2501321f4c2c380ed0fc61e5c611875d19f62b6c32242998b0e09e42a681530c9e08444848299112a34943828778871b084449941dd83ba34d21c5c81f1161084e0d682131f3d0d966478b851a01084e69187bd1a49027668d85571541025604a809c837306e46778047058a021477c821104262cbc04b85e91e7e1c24430885d1a2e050c57886110d7e00fc68d8567029e3d1a109c047058a084a0dcc1b9008e0b141088213165e0f0424280c30b963e041bf8d1f17fa256461585908427349c1da41b9922a030c02382c5010a06e41bf83711a3e025c2f28d27165e1d1c31b89591e2106e623180c3008e0b140428ef90422084c31b83b71a4e2cbc0dc85b308aa296c7c28c80837334941db8d270e0e118c06182a7042206e469284630186011c16280851df20a9c108817706ca1aac1db8d27165e0e2c68d87bf06722f04293838d152d06e61ec8a5714b2056423180c3058a021459781b90a96061c1d280f083730844293838b03710f66266817d04f5084e0618d250e0e118c02382c5010a3be4153821117a2172c2d98a97099a1ff40be827b04261aac1ec89690ad90f6650c8f848783011c16280850c6e1d1c7258a5b1cb63e121dbc047058a0ed60a98e02874b3dd45f4438d846a3e6a1c5c047058a3cf40a785e70a4e302a1b2c70708de1d2a0bec707139a05f44fd86a508de1b2a050c56717fa2ffc7ba80a085d7309413a415f8ca60f640af416d85d63ddc3f2816c868b0b1468d898d16390c9658f8312862b02d46ea428988da118c1448d2285df011c69184bc85af348c194885e8513349c68f89531ea50a0e67888ca8473346c16980370b0a1a82069cd1b0aa2034a117c0b708c621ba108ccbb1a4906fe48d8909118106e619c8d1a83631f5c739418b8ba22cb2050cd1f1a360e9c1dd814f177206fc127409b813602820bfcd2308c610ba0bdc08505ae178c12541298d4a06e44bc409999da1462023c0470c5a18c431b80990f4e349204cc17b008e18b459c8637013232543a18d2481330a0c023862d0c6e349c0bf8d1f01320dc402386370c5a30ac693867f08ce2ce4692880d0faa138c1d28325025105fe69182108133011c31b86310c5a349c04c8d2482f7011c3168b3914b618dc6088d248253030c02386310c6e18b43d38b39182228fc6918a5914ae0e2c615815909c6159c1bf8d2717fe04a468d416b937a319a0a8c0c3078104a668f803d059210244c6856081333484597848f10a621541db875e811b348c21d827b170e0014214898e80d730ac13e85891595))) (q (q (ReplayFast.packedGroup 6 0x136c615887c8133347c23387771a4203343668c2911b2346c39c834481230244007862d10fe3e0c3bb8d2101d60fac066834303022bbc67a89488123347c772800f008e18b404880b110fe3b442e8819b0e1e0e7c0d784b106ba06740c080011dd6349416b8099008e18b443f80ed0be634940c0800f019e14ac58b819f0b3209dc29386f90bee2aac4fc87b311ba230c488867b03a60aac7aa8ddc813334844e7809919ea2bbc2d340f5831a346c0ed8a4481d7003c31687771a42119c43f80cf167203963668b5c819b347c23380470ba206ac00780b10c5a3b441bd870f035e19ac2a782a88103136c512400f8c5a033c2018405001e2eb46da8361010218b40678403080a003c5d68db5131a346c0ce83f91a46101c6928dc71986364a044c8bd077237b2040c403080a003c5d6819d1a4a0fe4691840718561e7c66187451b2901865b8839507260bda02ccd270136054c16a4053965e33bc4528080805f0cd4693402d92122a9410889f2804f34940018753154a3b1a007cd25080a011c16280cf0c5a2d446ff82e105e2009c146800f005e12e40a28053005a119c3e9806100b23ad424f8d2702ae02240138405001e00bc25c80591d2e346c31680cf16a20bb46ff802d0fa6014c48d8d2507f2348c2038c3303de2a94668827b08761bfc661883e811334842428f2919ee0334044808700fe1d9454d8c2b1e06342c42c85aa819b3484082811d15a1022623382c501ea3e9c6724059805a009c6ff8d2507f2348c08a87a1005e18b40678b5105da37fc01687d308ce014c48d80590c5a033c02382c516a2246c1768027005e101400784b9028a014c01680890f42119c69280cd01d616cc2288b0901c903ae06782c5004e00bc202800f0972051401680eb01cb34846d783ba819b37fc3e98467028a0cfc69084850776033403f811d1baa03d401f803d16f90166072891b1a4a16cc2288b091a420162072c0e5067e1a6c32341159cf202ea072c7a1005e18b40678b511bfe1f4c029891b1a4a0fe46918407103e206c0728d21090a0162075c40707f2348c40f8d25103603964f98cba8113119c1ac406188ce159c5508df917fe301469385d10d8a053474c851107da0df2016c027005e011c1628d1f011200b46028c4b14f500b61fc8d23008e0b14013802f080a003c25c8d1f0112045407584690c5a033c5a880530fda042c662803f080e3b4407285b31952246c6ff8d25197600b40ab81491f220d6c68d82b90a2627e2016c62d080a009c007802f0972349465d83f9019e2d440728c331bfe101c24f802d0fa60a341768ed112363494691816f0d621a9c45f8060805b014c31683f91a46347c0678047058a009c0178405001e12e4044811501d61fb42d98b5105da0394619828d1da2246c6ff84071a4e1f4c0b786b10d4e01844f9802d130a258447384b10b2d045619989531a4e1744362814d0cdd03ae31680cf16a20bb4013802f00a6039461981151a3e246c6ff89890fa6073441e858b080a003c25c8dff1a4a0fe4691840702362a94075411b9a4a346c74b81490f4205bc6c6833f13c627744148d62822b03940448d1f00a61014013800f005e12e43168047019e2d44176891b07f2348c20382c5090a256461989890fda04541378d270ba21b140a6851509de29ec4b741159a4a282c4f289df13ce17f455786c881cb02240298405004e003c01784b90c5a011c0678b51123637fc69283f91a460b14690848512b20d04066cd21028a349c2e886c5029a3ad428a82790f4213bc072805980b2139a044cd1f000637fc69283f91a46084442d8089005a02ee1a08d268113011c3168ed11bfe216c2d082110006014c013800f019e2d4448d8d2507f2348c202840708060b14690848506821fb4693814d05d62d2c0438ca51f4625c2016c053080a009c007802f0972011c3168ed1019e2d4448d8d2507f2348c2038403029a3ad45a587a1149622b41af871b005a257c20a846908a1014e013862d019e2d441768ed100a637fa030cd2504ee32b43828a691a46349421d8705107e32ea029c28d1a4a3c3c7808d21128e3a0a017c62d019e2d441768ed11bfe3494787802f00a614f469240539a423c02017c62d1da234940678b5105da37fc787802f008e18b47688d251986033c5a882ed1bfe3c3c3cf8027001e0a3448d83f91a4610142038403058a014c7c080611bfe05c40ba8089163a1f4c6e340899a4e0222030c0611a4a330c3cf83f91a46101c61587d3172228544b1843b1ba609ec56681fb0cc501866938cc70ba230ac3e9814d05d6285c67b8d0b0c9e021c21d8dd31afe2b347af823a80a71214023862d1da2349466180cf16a20bb46ff802712360fe46918405080e100c1628d1f0fda0d84029817500c23494661879f011323c475840619a4e30ac3e9814d192e37f473684b11742301c5a9405399861e7c691843b005a349c33181fb04f63c84478825318562e4a017c1291a4100b60078047058a17440a682eb0c9e021c3d5897106be1a8a013c62d019e2d441768ed1123637fc69283f91a461014201844304fa02240168089088609f431680cf16a20bb4768891b1bfe349420283f9058a00bc516839116e2009c6908c3312b2014c68f8d210b79014e0298b0f1bfa24dc58a88590cad014e6908d1f1a4a046c066402f8112) (ReplayFast.packedGroup 6 0xe7c04680770c5a033c6da8aa506fe020468f802d1a4e30544a380dd001e0234023839f005a349c19c83871a4201dc31680cf1b6a2a941bf80811a3e3054162828b00f209dc34880af1a4605fc2ea8463096e0ccc20f858b01d210a40de40dd974e37fc42d80e512a60d0c22580dc81cb347c02382c51a4605fc74381510666329431040af9a3e02ba058c0b10e1d02360078d1b011a03dc690802d1a4e020468f8f490b71038e31685cd012311ac157408d811a34941c38d210872011c7a4862d019e24740408d1f005a349c0078cf50cce251c33e80ff00e60e441468649098e348a046cd25005a349c0468f490db2348c1a0408d801e32ec0678f490102347c0168d271a42261c58b808d08c610d445b8d23089a1c6c40486ed098d023631680cf123a020468f802d1a4e003c22c810b0cce19f2040c00f019e18b4233837b08b20204007862d005a349c1f58777078a3482040cd1b123a00f40858cc480ef1f5c3dd8dfe805b003c02382c5019e18b4016807f14ca346c03b8d2101020e7c6da82110122038c3df808c81c7011c01682c500fe299468d80771a4202041cf862d019e36d400785d11962108408e828f1a3e1a644ac8c05154a06f43784091954a25843eb8dfe8103011c0168fa9012101de242800f0c5a011c0168077058a1b14516877f0eee347c03f8a6500ab346c27f402d801e03ac07183870c5a1b646918343090a273c067802d1e92346c6ff819d04220e7c6da805510361e4c2c183210f210156692800f0c5a038c3bb8d1f01d60e1c7a8847b008e1b646918343019e00b424d8dff035e06b404082111b6a0b1402a8aaf0dfe2da419080e518ba085417940e59a462abc6528fad0f6221a403c89ec80ab18b40758047073e12a400780cf1b6a00b46ff819d1e92346c07189cf0eee0e1c36c8d2301ca34947a8845d1a3e11ec1a1848509360bc4170821114c6174416280ed01f217ac7678a9d180a264c6778a43120228bc02a40f9801e0204075839f0c5a033c6da802d1bfe06747a48d1b09360b8417880e3139e1ddc36c83871ea23d9c076cd1f0c5a12a41088a6318ba2184639885d0c8a03b43cf8c2b1ded03b622e8d1f08f6348c25485eb1d9e2a7460280fd0666254c6b840e5954a0c041f040e381d600b47a48d1b0c5a033c1cf8db51a42251c071856d0d62142a071c08101d60e7c0168f491a3637fc0ce862d019e36d46908aa5001e08440468d1f18723494023839f1e92346c6ff819d0c5a033c6da8d21154a084400782c519a2038c69184631d0e2c5c4868ca513e9038e69282110686037658b89f2811b34947c183eb1866334438d402d8102003c31680eb0422033c1cf8db50ba2216c0768d25001e18b402380eb0952020442d8211019e0e7c6da85d1058a023462d8c59005a329407287bb01f2273c3bb86d9070e3d446918c8f01c60f840828003022a20cc2bd8515180a14c4344815710f2233c27786070d1e037414c411598561cba082cd230d5e09ea07cc0eb011a0394690808d18b2315c22340ed9a3e03347c1877706f61f4c69081ef18660c04533852e81c71e4c456889680ab25c413d8087000a025c071827901f2013402a84e681cb011c1628d1b09620554700402d801e18b402380eb011a316462b8c5b0102216c067839f1b6a17441628e8703ae1ec41ab8d231a36108c3dd802d1a36021c4e780e501da207c34a836281db348c57787ab10b609ec37f8574805b34844a38b170236131c1f5802d0bfa1fd445b40e590b62eba046c00f0c5a011c075808110b60844067839f1b6a174416281051a361eec08f800f0c5a03ac040885b020a346c108839f194a023423186d91a42258458b890d09110236040800f0c5a011c0758211073e216c65281051a361eec0678db50ba20b14691834301da02344e78cf501ca05c40b98695022a04a468d8695103e084442d834319ea320c3dd84a90ba20ccc5398659119e31d43478312825322f412381571396133c1848bbf11e61f143ae41159a361a5440f8b87010e091c0ab836281cb348c5778ca501ca2bcc4a6835f1e8a09ea046cd230686084442d8ca51a3636d42e88d2112c202346908d1b1a46084442d850d01c902365c38087012e045404685de823f3a1c3d883571a46021c1a180ed170e2abc5568aa9155627e40e988f3023634844e7811f175e10ea08fcd1b0f761a5429883090fe62efc22485ac8237346c5578aab13f21eec4b0843b13961aa421b41159a42143468d41058102003c316804701d612a410880cf1b6a0b1425e85511ca629946918737194a0d0c45e8e3d0cbe0fac07b80e508d205c43fc40eb81020242072caab06be3d1421d40cd9a3e011c1628d1b1cf22c7459681990e7209d204ccc6f18e61afa048c0470ba2003c067862d16720244316800f1672033c7728d1f08ce1ddc69080e4812337fc590849b1236256461580910c5a011c48d83611856033c4ac800f16723e0c23387771a421b3404c8d211f06246c0c580731a3634940888aa5196e25ac101876681330264067862d12b2119c00787771a421b3418540999eae1d9c0c285b3154a047a048cd1f09b61f7c2e28f1117da346c2b38b2d131a05540cc84af09e63bac27d8c6f1ecd0206316887f0122003c31680b1019e0264007862d10fe3b4406780cd0336020468d40cd819e)) (q (ReplayFast.packedGroup 6 0x34841c38d19018618b4075862501f2346c0cd82c100b6347c025806b16ae016c68c80eb199603e40678d271a3e34841c38d1b0c5a030c0cd82c11e92189401880cf1a4e012c5d2805b1a3e346407c8d1b12862d5c69080eb0c4a011c162812f025a04d42e38beb1a4e2ff44114031806212ec719406b813a04e42aa80e31a66256c59f84d11a49012e02d8d1f0c5a346402380eb018603e468d819b0582033c6938ccb16ae34841c380810e9218940288089058a012c02d8d1f15de033c69380eb16ae34841c380f91a3602040288d25087628ec3d4404b9c66349421d806b080e00c4097812d0b8e0a145f5824b0292053c04384430cc6012c3f68d390b660014750406b9a4a0e1c719844f1d5e11ac67d809d0aaa34cc4ad8b3f0cf201ac08f40319a36066c1c380891a320b14061862d0aaa038c699895b0dee256456580310d6a081c218409d8b8e17b42e0818880b7346402380f91a363d240cd80eb19962d5c690838700a2022416280c3001e027424a8f611e8630ac71f83d1007a3a44692805b00fe08fc69c83bb000a373c18f8c530d6a0e0421d827b0eb61bf47178b0d023503e607c80cf1e4903e607c8d25019e014408a843b020a1bf408d8d1f01fa34640c4411f8cd601e403982550f8d046e68c80c30c5a024c2ce83bc822b349c5ff8780820b349c478827b12a230fa07ec62d1a322d5c69080f91a4a0e1c0618d97019e349c0288089001e03f40d681af088617c47b78eaf191e347c43d8953182a376413d820b05a23d6451c40fd9a4a32dc007862d1a322d5c69080f91a4a014406780eb199637fc1c38c2b01fa1bf403b833d0876349c5ff80c302362e7c0828407150e183c2d98b19160a2dec2288907022904166928d2701263abc6478d1f150e1aec4a98104823718b45ab8d211a320e1c6158d250186365c0678d2700a22e5c1a486c70f42055c24f811b1a4a10ec301840708862a1c13e85b304ee11443708a108237024c6478cfe822b326c373410585a2107207ecd2711e232dc5ca87e281f3033c6938b29019e349c6928a3b1d8203e44a88e55191d03e668c80eb1996014401640ed9986127440540eb819e349c5ab8d21070e01440448d190c5a349466180dd1c5a03ac0cd81ad035e067468d84431d5e1c744b483430ada2a1c3558ab281d71e7c6618dff18561f443c28b9081bb033c6938d1916420d02067cd2516ae34843168387095203ac2a38d19008e37fc0618b5100a2033c21d8a3f01ba0d742e882c5196e30ac07682c105d22a1c3018dcd161a38cc6998dbb1bba2fac2f687b104ce05343b6808704fa231c13b40ed9c5a1f443018cac81d7014406784a90c5a346451f8b571a4217441c381ad035e110c3b68eaf04e62a1a067c62d1a322d5c69080dd070e033c3f4823281cb216c50d40dd89520e1c2fc8b20819f346406e862d1a32011c65b817902ea12a45ab8d21070e014404485f90fa6033c3558c2b0fc6065c59384b081bb3d245908232819f30ac1fa406f9c7a3a12028cd19019e069c590817302e20b14061800f0c5a34944938051001e34640678b21124e0224061862d00de247c2d98b17077a348468f8387125e2bb42288d231a4e11b44a18bfd01b9014668d8051125e3eaa028cd210d4e2c5c371875b0d16014469140dd830607244bc40cf9a32030c31689590112033c4d78d1a819f1a9404484311a323d24067800f0d4a02240e7874d0301033e68c80470b661a9404480c30c5a349458b8b0d1a420ef41c3892f1a3e1144691846d086226bc0e581e10962254c79840899a32030c3168db4810334640618d97008e118c2ea8f49058a1cfc25d85b0805b137c13d400f9a32011c162800f01fa02040168d27001e033c316808901d60374072877716421da46908cf701d903ae00780cf0c5a03ac1bf84db1e6503ae692862d019e003c0168d27010202240758d2101f202240168d27001e033c31687691a362ffc082862d019e0bb45a881a10ed2346c044800f058a1904733876716e201e403981010ea9041669087771ede25d207cc959136a30cc4ff80f91e0503f6691817f0baa118c04284b7083e03a4214868a81db1dac68d40eb8eee3dbc4bb40e58c5a020400780cf005a349c04480dd0eee348434c8959108a30cc3548d2501f20e6206ecd1f09b62bda044c0890f2a0372044c081019e18b44ac802d1a4e003c04480e481bb18b4067808112b2003c0758d1f0eee348434c802d1a4e30cc78180f901ba0b1440a822701fa00b469380810c5a033c00787771a4203b45ff8d1b0ace3dd40bc8175106207640cc864d011e385c49185f081fb2d646928a4b18dd03e648d88dd093503b6690869912b238ea06ec02d01ba349a075c081019e18b44ac802d1a4e003c072c4db1e210376590876911a2350a058ca371a4d022604080cf0c5a25640168d27001e347c3bb8d2118661a640448e670ece0ddc0588b710daa38ec68d898d02921d3a058c0cf001e119c039810109810226316800f1a3e1ddc6908d2519861c6a040c081001e011c1628d2302fe17542318085096e107c0748429045d02060408d1f001e033c31684db0111023668f890d08f6162a044c343005a349c64780811a3e02c40468c15001e0b14067862d01122ca414440899a3e254c60a808908ad02c6692800f071e02c410883871a42) (ReplayFast.packedGroup 6 0x44c400387d907960d9c69387e51eee2a4c029405d9a4a30ac65b833d135e2a1a011d131008642ec00290cd00a234943d28fef1a32011c7d7800f1de2151405c8b21106a1e241b48007080618b406184050e52346c7b1816d0fb20f2c1b38d270ba23ddc3f28ee10062347c83b85bd07e642345018a930736008c7d481ab01ae014e77d90d30b7609941cb87130e220c4426f812a80473464201862d018610143948d1b0062347c69285e70c15001668c8047018618b424d80051a3e014c002802280a7349c02e8a6300a6075c12b8d19018618b4590895900a234942f38c2b0bf636fc2db40539a3218b402880310186256468d8c0500a633bc30a8635168e1cc4692405380623464590862d00ba298c13980510686030c4ac849b123630ac19e89af00a63e5202ec051068634642e88031018618b459089590936246c6ff8b3f095e00a461587df1a363e546778c63067a26bc029c37f05c61dfa014c047165a2632011c0511a3e254c0188bfd0086346406180470c5a256424d891b058a003c1a186fb191e2cbc2b58d2113863dbc37387b51b22197c3e3802300a2347c4a98c8f1a32011c1a1862d018600c459086fb12b22cbc2b58d211ede197c0218d9113861b9c5fe849b12360b140078a651c6e02c47a98807048e0dfc134859f0b36349413d80750b661a940e48a8d0e95008e68d80230ba2132c1238a6302ae095c2988b6d04d20d7c13d879311323492011cd1f1b222cbc647895317fa3d4c5e182491c8a1a940e48d2503d225e2002c0430062346406180470c5a2c844ac849b123637fc02882c5001e119c00288f708b2113c2d981210046394c6ed803d1d2202cc0148d2700fe0174052810d00da193c0a781c506861bec647866103f9008e68c80c311ee00140238dff058a346c011806b1a32346c31680c308ce23dc029406b9a4e17445a58cb302a6023c3168d190186119c227804300622c844ac849b1236003c03b862d1a32030c233844f006233bc4ac80511a4a01ac03140779a4215c43668c3318b20c2a036c07f007a171c11f8d330abe075411c81ff022609e418f83ae80d718543938f97183d018e1dd8467113e2ddc1968275198e022a02ecd190c5a030c2338053889e00c435640238c5a3464061846711ee113c22c80050062011c5908959093637fc162800f001a004c145807900e613040d987b1199a093c07880350f06018c052810d0376349c2f481571eea369c57881330d3a04c4131875a800b34642338031018618b44ac8dff000a349c011837f06e20ddc0148d2118661b5468d4023800a349c68c84670062030c316844f004600be3568d1a805300f446f898c8047346431680c30936119c22c81210b66113c0028d27008600c45908959123637fc02882c5001e376c01e88df131a02cc0438467068633bc3338c8f165e07f414983ab074e19942b38acf17d1001668c8467008e37fc01882c50186003c316806b00f200a422780050e521ce43928cef132606c2002c62d1a32030c2338047001e0b14018806b00f200a4227808712b2014468d8005007203cc02e837d180a264c39383430c2a026419240059a363464023862d0186126c233800f058a00c403580790052113c2e88cb31642256448d802f1a32119c061862d065a00140118d1b008e003c162803100d601e42e88cb309a62c840298d1b1a32030c3168b2112b2126c48d89ae80a7137c036402f8a9a09e403b80510062128c0178d25191e014a03bcc2b0ce636fc14340299a32030c3168b2112b2126c48d8dff00a20dfc1b880291a423bac619827306862a02036c49b08b2048422780a3164225646ff835f00da11642278b2108fe3494166406d80da028c1428d07167230ac185406d85f20bfc17d813305460a8408c81371dd60094350406b8ba232cc24d80a308ce2c844ac891b1bfe091c04b803510de1e0c1e88b7902ae023c13c8d1b036600140dd813300ce206c3ad8131021a23dc22c40679cfe1fbc1b18d210ace0dc424c40439a32011c31680c309362c846ff8031058a003c1fc85d51a76118c7438085096e023c051868b01e200d40338025038609e40d98005037606dc0da813300860a940ae832b02b61094215810f01c204c436f87611a060d7c03982550541016e6908c330675014668c8047058a030c69183f90baa118c04284b702fe012e20f8cb1105d00c668c8047058a030c036805101123464061862d16ae34841c380cf1a4e00c42bd806b1a3e119c2598d251a3603745ff80770102323c0498a3b00960204018862d1a3216d45ab8d2100d6347c6928093019e349c64784b31a362ffc06e8051165e33bc04e833300b610ec72c8d14813b34640618b571a42033c0358d1f08ce0d1c0188081126a18b4693838708b211fc2418d250f96255c1a0404b8e0e32ec02582a71426369c5598333007e1ad45b98d8b05f901b669183f90baa118c7438085096e1a2c0bf806d10a1020668c8d25019e100c2028ba71bfe02ea035c0cf1a4e2d5c690862d17fa014468c80c30102100c2028d25174e37fc06e806b191d02065ab8d2100a234643168081019e02c2040cd251976012c1a1406b9a4a05042038d2712a60e1c02d843b0dce11442d98d25091a1bf4721405b844626045ef8bcf0c7e088410d871e80971c1c1c38eaf13ed00c60678d2716ae)))) (q (q (ReplayFast.packedGroup 6 0x6600c801f004234e2045cb2f071902265978e3510ba31fa021c0430f3600fc06940818c6e33c469b4077855a349203acd8f01d21cea024c2c51a46012429440738902048a036cb390d6e0584430820c80c719cc56f40518422014202ec85b042231f202bc2c509b101462b68c7c8093021473a40318f26190c448402d833a1eec1594015802a3512011cd2514a21c1c2b74007858a030c0784005800a349402880070681003e56488670bde09ea003c00f0046349400280491a32001c018802309be18b40618db5000a1f244d78051084e00b477740499a42089478f402d9a4a119c02e8a87080e28ec4e1400f9a4a32dc00280311a32003c2338eee801f008c003800500621f24007878f0c5a34640618d250e42014452084df0f162a1c37a805d1a82239c68f837f1391003e316800f1a32030c0118db51a4a0014390870300a22904003802d1a32008c31680c31b6a00c46928005000e014402e8d1f0e4234943818a410f92137c4d7878b08761bd41d688e70fbd00b634684cd159200b2021c9ad0f35008e6938d25000a3464061800f0c5a008c5a881a1034a110c0248043051604f40b187030e422eb4775858704e6018c3168d190186008c5a881a1034a110c693804305163bac1398031000a33c46928163027a161c024872112da014416280571a3e2ce407a87e706fe29d47578cfa80c71cd44858295162e0e0c7574043809218b468c80470186008c5a881a1034a110c0188005000e1f2469385d11a4a01441628043196e2ce402b8d1f0cf2117c69080630ba22ce43e4845f1a42349465b80731e0a0c0c0ab8cf10b4a2ccc0738e451d5e328412e4063975a331c07a8a2d17e2265c7228eaf0a9a161c26e8003150d010e024862d1a32030c0118b5103420694221818d000e349400280510062003c4858cc3008601447518d271a32011c16280790f6218b46928cc3001e1c1c002890b0092030c0118b5103420694221806308ce270c0a588ad062d018e68c80471a4e17441628f0502ae18b469280050186008c5a8818d0062001c0288d1f180a1f2433c80ed16721a4403b829c808703940a5804316e2399a021c90b1a4a039442087070f92347c60280431a4a2c5c65483010595010e6908a2d1d5e01b410c804280af34640238d270ba218b401880c300462d440d081a508862ce40d58fa9000a001c3e48d2500a20b1423384d311ee17c422c81411abe3484031848308fe227c03c84990f62156c6dd404980a20d0a011cd2500a228fc3168d19008e349469382e51986003c3838d7b1236174400282c50186008c14588590e42225439a84d51926052c3d882470b662c5c14f814d1a4228b47578d411c66100c221846b05be012402b857701bd008e69282e50e0e246c0188005000e008c3cf888f00ea30147228b5280eb00140078d2505ca1c1c48d879f111e239446488930046001c3e48d271a32011c16280c30c5a347c233805d0ff60a543f882a7115a089c6c48b4b0f6234840a681d100fe01e4595837100e901de46887ea80eb39ec1b7406d9a4a1c1c3fd87c9180a3914036829511da35bc11e8be880db1cd410e821b1192074a033cd2515522c1424640619a3e0176233806080473494172800510ba3c1a003cd271a321744066800500623b92002cd19008e2c8401880c30c5a256424d891b00a20b140028403080a1ca468d80070046019c4d7805d1a4a055c5ff840712a616845978cdb048d017668f8467080e0d5402e8c6280cf0014201862d1a32030c20287291a362c844ac849b123626bc00280511a322c84201862d018610143948023000e019c593806c80df38f401a406d880e346c2338d2500c22ffc6828cb70d1a00b2033cd1b1a3e2ffc593850480c32c5c5d88d4080bb2ffc615833d135e38ec3568a8706fe34fa021cd25149227da011c007000a34942028d190186011c6ff82c50ba201742338cb300da01740028405080634646ff82c50046023c11b8d028047346402382c50ba2091c68c862d0186126c02e84d3000e001420184050e52346c20380311642256448d805100860ba41f3802308ce346c5ff8d251642256424d891b18561b5c372806116be254459784671a362ffc36b84791c120dfc631845106fa24842d9865b007e1a344fc806680c30dfc03780611241010e0038051000a346431680c30936100c20287291a363494203804300622c844ac891b00ea254461584790dca31bc1af8f6c80eb323c043806f045a2aac4fc8c2b0ca901b65a58153011e13a4270844316e2009475f83af077626c2035ce331a41018621d803f1b4d01760038d19000a014459084030c5a030c20287291a36101c01889590936246c68f80238046323c4a98d2518563c4419e89af00ba0dfc029c43b101d008e5ff8da8800f346400284030c5a030c20287291a3634942038b2112b2126c48d8051000e2c3402e4007800a16bc68c80471a4e174402190bb219a014469287a51fde3ebc0078ef11642100c31680c3080a1ca468d8f631dc200c416290ef004632cc02c80d7000e346400290ef0046030c23380511642100c31684050e52346c20389590936246c03084510b660172003d079000e3464201862d018610143948d1b1a4a101c59089590936246c0288b1700b9001e84690ef0a8a02e441a878906d205b40778a030736) (q (ReplayFast.packedGroup 6 0xe940338030806f347c0028211000e2ce401786370b663464162879f185627544fe8d270bd2039c06680a50c7d00ce1a18006805f001c00286191a323264004c5b31a32001c0028619058a084459c879f1856030c4ac82b71236349440a8009142e28fc6e98f271bee0f5c3838ce6800f00dc00280331a4200bc0038d271a3634640248f8314b601b46924049806e00cc690802f1a36347c60287868067348c0848d231a32012468f8475000e349c1988b6f010a0dc40194049809200bc01b86811a35012601b8d1b1a32001c69380491f06347c69184631c3a1c62024c0071a4e348c68c8085005e00dc68d83fb011228b40248c050a35012668c80071a4e348c04284631a3e0cc45b781090067347c6918d1908c6001c693804916ee00cc083810e81130b1408240759a460fdc16b403d87ba3482017c0071a4e346469182c508c6030c04285e5020a00bc68c8cf1058a001c6938d230c6e021408280370bca33bc06184631a3600f468c8cf10e5900f62de8d2117a2270c79583f704fa0e2431d806909be30ac7ca803d0936040c12c402f9a3e0cc47c180490cba2dc4019841914b62ddc07d81070212148c69040259a321cb2003c0371a36348c012802f00ea001c59787bf17fe1b6c31b8d190a1e34942c9837f160e296c4d1899d0b7a347c6198211100a15b44cc87050eb21a5c068887f107e133464f89eb041e143410f400780ea00bc68c8d23006e346c01280850f7e04345ff8d210112084427280c31a4a39345e889150e0e0a546d3803f000d022669080371a361efc6d18089182d01d601b85b300ea022669180371a362ffc01787bf01120dfc71d40899a3218dc06185ca805f00dc0174025804a18dc01b807586aa346a012c0371a36348c0028b2f004a0ce4044818700ea346468d833903f2022c1628085030e0dfc3df810d17fe035466e87830b96369c2d9803d0216126a044c0371a361efc5ff8e3a80eb33bc4d38118807b349410889150e0e2a5c266823502fa09ec2b68512804b00dc68d87bf17fe38ec6918d2501aa00dc0028d19010a346c0868b2f17fe009467888e516820b143c18074804b0dfc01e80d5008e009203ac8cf0a3e3802012cd1909360b141598d23010a043407880251442023c2e7403d806e346c5978bff19de2b9435f4037800a346409780370c6e00f468c8d2319de2c1c09589831b46348468c8496806f349468c812f007a022468c8d23010a118c6c785e905a6011c096803700ea03aa097c2ef1a4d02260958b2f168221841088088825b346406182f51a4503065978bfd053a23843288586807b348c0608d231c3a296c01e812d1a32077469240c18182102a096cd190c6e33c40408b630332102a01ecd271a320bba01dcd1f08ea00f4498804705a63e74096803b0752196c0bd8b4c825b157c77a412b9a4634640428d1f018607c2094cd1b03362c72025c04b0835049e09d81270271048e0a1813d0a650056009801482432bbc4aa411f82ee1214690817302f216cc4d0408d811a346208dc4670511033e59c80ce82330844280405980b2346208ac2c5062901d67428074822708441674049808e0122087c2c519c904362318d18811733c404541099a3206e2048c61d012104160238e748207011c66640fd808e177207cc0470f5d03d60238fa880a70c0413d894d00a5032e430885d1a2e39147c08d1e818f05643eb82b50991029e4c589951f023482051cd19058a011c201821107ee348c69280a9015a031c065800114b6148c6908b39014618dc21e862719ae187472d880102c221d443085e91a4e14cc1e380a70bea391468d8d5d1e2e2a3c0848daa8147346405180011c3a03d4430856d16ca14ca07ac4031672296c1fb8d2304223c9c692870700ce34640518e1d15461adc50c895d19c603d42f48d27008e38b424d82590f5d03d668d8e2d09361efc48d82e50f3e0592053cd27008e347c02c83cd0526227c03f8ccc8147100c52d83f080d73494661849080d316cc56c845080bf2e9c7cf4047808e3462014cd1905a6349c0aa80470146066c0c6898d167233c43eb8c2b0e7201a46938d19014626340cd8cef0e72030c0c68c2b0fae33c459c81991252011c31b82d302aa3ea43d7827f093600a448d82e9006e01ac0e0805f040a13cc276843109fa13dc053830c80d703d4603855d0ac62eac18c8dbb06fe01aa07acd191a4e13cc27681d51d9e02a40c885c480d31ba43cf886110ba01a401489151c8a00dc40a85c517661b0a076c0ed1a4903ce002834310b601ec69240a39a32011c6938b2c8053349c0aa8d19008e193c16985150c6e33bc04080290186129433880a9056e13cc0818323014e1dfc0518563052e113c0908d8281df349437e8aaf0cd103b686687a51de503ae04b8c7081d32ce46a640e79a321f5c3df8b1c81c7347c60a80e281cb179c6b740539a4a084402989f281c71a542c5404b812e012a041cd1f08ea0b4c041404f9a32346c169804e81c336ec3d840df9a3e119c31540dd9a3e11c433b40d3961a16a2011cd25161a16fc108856d122a1a9401140cf99de345205dca9f1a4902e638d8d24813b154c2394063813a217403140b388c2342204ec09d084d029640f881b1ba502760028ae115ce1a7a04ccd190336001431880c31d5224ac69240938d261e6a041c0830b61) (ReplayFast.packedGroup 6 0x43347e189bb211a391c024913107aa00bc1b580b50c620e1c2428d250f4a0bc4693835d0e221c4c27f90ef1c660e6c1cb804501da0cdc715815f15f2045c5da40d79a32011c16283df07c618cc06b82610bb610a430940c79586347a057c05d04222ce405240599a32017431880b5033603cc6a9404f9a3218c405a8033008e0b141088d1b03361dc415a804f1a361dc4019821100b2323c06640599a32349c5c6803f1a36349405a86310ee2016468c80b50c620b140cd82b50ee220cc59c8c2b097e23ac6a940599a4234643cf8d25058a066c15a8d1f186624644c48bc7015e031a027c12f00b2029469385e9167e0554027824516c102be6fe80ae81f31d04216401180223492028cc8f006603e40b1805080230044006c00d01fe38b2048c0330422323c0998b370121044668c80071a4602d4318813d058a216c07f88c1001a0442086cd19058a06b4159410b9b4e1e4c15840ff9a32216c02f405d9a320174214868b1a45005668c863719e2150c00a839080bb050c02e407d895a09d41c28bf080bb346400386311a4a348c05a82c500fa03fc68c8d25000e18c46918463010a00cc002810d00ba18f469385e91a420c3c58b835281ff004c15981af08161a2c08580ff15d61c2c1c841119a32001c3188d23016a04f4088407d9a32001c3188d2308c600cc16288c1057a001408681af035a04f46938275065e01f20a1ccf11a3218dc00380b5058a004c0a182b282233464042840b04ea260c0888cb4828718dc6778d19000e06bc69180178a862882009cd190026005c02f41019a32001404c8d1b0672018c692837b006616cc21f848512fa3484295871504ee0a2c3ac84b50642238c02f40e59a32386a04ecd19000e348c162809c806700cc1a18d22806700cc68c8631027e118c0618a5b0282027c6d2813d1a4a295c0808d191a4a348431880e50a8634da080c6310d163a34080870b174d04fe09f814194a2349209fcd1901862f443188032816f34641a180b704220ef46198301023e14ba09ecd190022005c1c78a2081cb03944cc413b9a32383432d83e90fd504e60a186ab0b7d013e68d819b009d04de6078d1880431784157401d80420074693832d0ead00160028ab680db0014036405d800a0172059c005016504d60028212826700141b24051800a0142045c005011504c60028282808b0014022407b800a01ea097c0050f5904b600287bc825700143114119800a0fc2089c0051a69043e0028bbc821b00145b54109800a174a083c0051a1103ee002892a81f3001462f40f1800a2002075c0051e4d03a600289d481cf001469540d5800a27f2068c005157d03360028a188193001446540bb800a1a0a052c0050d8102460028c7a811f001463b4067800a320202cc00518f901261ea84f0805f00bc692402b80560f2201bcd251476175a018cd1f0a9e1262017c7a5019100a624c83050ede0d2c2a683cf0bb500966928a3f135e0cf405d4009800e346400282c50052347c01780090f7e1f5c3ea80e701023dac5c28d791a4d0026002803110c200bc68c80291a3e119c00386190186002402382c5167230ac0128ac1006603a43af8bef13aa27f40898d210ace17a422880910c4e012400380050c3234640148d1f08ce030c0048b39004a2b04017803300622184074811308a2189c6158bef0ace27f42f480910ebe275402382c504221e7c121803700b2079421940599a32001c0028047058a00240148d1f16720094560802f006221843af8467018600cc4ea89fd0bd230ac5f78567012203a408984510c4e1e7c1088243006e1ad469380cd0c461494443826b13ad01262b68d2f009200dc713850903ce07b45d4404983d607945d440379a4e34841df84e700b20eec1498e5c804b00140188861005e34640148d1f08ce001c30c80c300120b141088b390f3e30ac31b8cef004a31ac15b845112360dc440a8a1713a23484358860d0ada259c5ce8229060209ea018cd190052347c2338007000a18640618009058a084459c879f18561b046608cef004a256415b845112360dc467e8d20805f34640148d1f08ce001c00280c30012011c1628211167204fc0b4828d10ba1f3c7598de91982055c677834308a228645b885e91e0900a668c8007000a186406182c5008e08443cf8c2b005e18dc66c8ce3004a256415b891b102a285c014885d038e055c1a1895d14322e042f48d27006e0d5c1238e031a360964043858f06f214fa014c007000a186401780251a32030c31b8959058a0adc48d8c2b0f3e20546718cd9042200c4014813d149a064c4ae8a190bd200dc68d858f0e02019a014c031000e001430c8d1901860b140178637056e246c4ac80250102084459c8c2b1c8a1b442e28d271a360d0c50c85e9005100de693891b000e18640128d19010200a607c802904b23d9a018c007000a1864017802510c2349409185b6805f001c0028211167230ac3608030801330ac0028b39000e186401780091a320b141088007004a1f7436087bf0fae1f3c4308d1b175238d472281e31a4e2af47ad40098422002431b8b2500631f7442e88610faa16dc692402f8b66001c00280471a320b141088b391856347c01786370d822174430844100663c9c4ea89fd006e349c2f481f301ce33e47d8820d1a42121424c8b2b1a4a153448a831b0e0e))) (q (q (ReplayFast.packedGroup 6 0x2b0c59c8c2b09ca03dc1de80a31a4a003469b849b037e14d42a0802f0c1225ec53685e901990036004800c803f346400d8d1b002a348400582a70066084464780e701762ffc31b8f811a3e254c5b38c010011006e0048d19009a002c00f801b016a00cc16282110c62066c3b882b5019a03442f48c8f156a3d9a00ac04d002a00846938009008a013a010cd19008e002c00a8d1b029e30cc05a8033058a084464780e701762cbc04580cd0c6e217443087711d522d8c4ac86750da616440cc8d1f0ace3dd401081d504ea01e404a40159a32013400582a7016a00cc286803d004e18dc67780491a3e16f4009801500a2323c02940519a32012468f85bd007a3e7c68c8027009a012468f85bd0a1a00f40098015131233bc31b87bf1866002c15380b500662eac2a08d2500a629ac1204049801601340138cef0c6e0a9c3df80b70011009e3df800b006603a40288d1f00ae014468f803301d2349c0268c3313462ce46ad8049004d015e59c8d27186600cc108808f01aa33e442e886105b217a43af84a114d901464c48ac2809b00cc08c8d191a52014402680b50ea2346c692803300d9014668c863719e22aec004404d9a3202d4026863719e22d92026c03d1a4200cc074804d1a32011c0058d2702a602d401982c516722d943a8805701aa346c0d081a90bd217d442b80970136347c279807909d602ac05f404d9a3200f401980e91a4e348400580b51a4a1c1c5b2875100ae346c02681a100f228b45d68d69015a122c58685f51cbe347a026cd191a4a011c0a98033058a091c2f4810e807b00cc08c400b80160022010cd1901460ddc733400b81ca002a00ecd1908fa0082005cd19008e0174005803d004e0014022801d016a0b14318846706f60d74026800b00ba00f4013804518660122026cd210c56121403f811d093606fc0168a790f620bc4149829b00e22e3c2b983c30d6a2742024cd190c6202d41628211037e00b46ef8c970171009e0728026807b017401982111a4e323c0668d190016012407280b5058a18c40df805d042200cc1de811f007a0c0442d87711a6e346c0ce8aa50a1a09ea024cd2701ce017201ecd191a4e002c02e8d210c62039c7c0401d801600744d989c501ca017401e8045019e009e02287bf004d00f668c800b0c62007402e8d27007a3e0469083010162116a01ecd1900ba323c318800b003a271c4e289c1002202d401982110132346c01e85b3090a04042088d211a4a116c38a810a807b346404c8d1b000a004c02e8011001600f41bd8631003a271c4e289c1016a00cc16282c71b2200b46d38db108b6176201ecd190c6202d4019821112fa02ec67783bc803b0394005805d007a002c072805d008a00743df80e7004d0076005804501ca0174024800b008a039402e87bf004e001400e404989fe012201ecd27191e00cc10880511a3202d41628631009a06fc7c08d2106020ef42d98d25005a2a9401e40519a361dc4066404d9a32119c31880b5058a2bbc04c86671a360ee460a89db014e2b8c02840499a3201143cf8631016a3e040138d211a4a0aec15840279a32011431880b5058a3e046908c33016e06fc64b401d9a32002c02280e50a9e12843df8047003a0d74233805d016a00cc1628211037e2304013827900fe04543d8839d074201c46b880731465011668c82c50251002e68c80b5058a002c1768d588017346405a82c5037e349402480451a420174027803304220c04005870514aa20fc55582ca801701740228d21009e0c0468f80330016261459a89bf0f32353c65489f113de1492005c05d008a34840088049009a349402780590016347c04683011a3e00cc3cc87b914960cfc6a78aa5103e208440e894d1952257c5058aab10e62834138826d0ddd02366ce827680b300cc108809105161c1452a883f1a32347c60a89530c6210ec0718a6f08961a5409a808d014609d2026cd251a3e01146908b170a0d012668c8d1f008a348402e804f0c6202d416281bf005a349418080491a3e01740228d211a4a1c541f28c69001501262b686b10ab1011602e804910b60114678800a8093346405a86311a3e121402e8387024200440278033058a084400985c9009a254c60a8d910f5206fc01680490175013668c805d0022002c05a82c5009a2304677802e809b346402e8631009e002c05a82c5037e00b42bc8bd301f101265e98c9717c62f32022cc8f00660844066402f9a32011c3188387009e349c01785c9016a0b1401681bf18aa347c0228d25090a048401980f70d0e028c13a80790f62012437f8889178e032c5e98a0f1d59012668c80b5058a18c401681bf18aa217468f8485070e04840198211178e032c5e98a0f192e2d9c4a282770b2a0d7c1794045805e0a2c13a80a309fe03da017cd19035a0202005c0af00ba013c430885d1a3e002c59a80c6801734646928d2706ba02bc05a82c510b6230417082f101ae004c318805d0022013c430885d00b2347c6908485070e1724090800b00c619142d3400b9a32347c83b8f771ec60c1c703885b1fde02d416288c1001634840238631070e12141788d37005a349c1ae81251c6603dc0518ba700f21ec40228fdb005e220c026838b0d3501167f780471f861bac77080c4805f34840af8bb515f1002e68c90bb1a42011c7d7800b069e129c1b683690c72) (ReplayFast.packedGroup 6 0xadc48d80bb003e1efc058843b0dca2f4c004400f9c7a1f1c12c400b8022349c005863701e1002e005819b0011002e0008d19001a00446938c8f06862cbc62380b112a6030c69b82c30102243c09881090e8e23940608a890036002c5c38e3d1a82006454c800e8037001468c8631070e004469380c3027a02f4692812d002900360028d190002002468f80c308ce00843f083711c66270c02382c50022349c4ac800d003633c4008801c801b348c0068085027a03f401382c1007615244d587cb169a346c0b3803f1eea10340118b5b02750086318800880373464002801f1a4a347c1b8846701860b140088d270012109c00d863111823e7c15f8013033a06bc03483751236346c4d7840f1a46323c34685a28037001468c80c30022349c00480f10c623e7c0098d23035e3caa008c001000a346400f8009070e006c7a78013058a030c07a86311a363e7c460802d035e246c7958d2306861504008808700f200540028d191a4a32dc4d780091856137c29a853b004a0ff421d85b31a823abc75d86dd015202b42f48581005613d2008c0051a32000400f8009070e006c0238f9f058a030c4608f4f05d218c41ae8e331a36004c0d78f2b1a46349465b8343123600b44d787b10022068c2b980ef09be364a00dc01b01e6348a00dcd1900120e1c231802109560fdc1948d2506a232dc04285e50036109451f818e804300840794027800a346404f83fb174d008668c800500020024013894b00420e1c02382c51a32348c2f287a3010a001c73a8d61063a102c04f40218042009e68c8085011100866928d19065e118c04285e510be0c3c52d840b0c0a09f42c3807a803f34640008ccb0011006e03a8d18803333c4064886510c639143ce809307dd002e68c8cf1147e032443288631c8a02ec6478b2f0dba002c545879d0085005668c805e80230384000400599de002400c8d231a4a00140788d26800b000468c8005058a00646918a4705ce34945868e1d11820ba416e891b0022332c023801b0f7e3e7c03185430a6a2ba4689805b08ee347c5958029002a0c9c03c805e803734647a78d1a8033349400c801116e900660008d191a4a294400282c5008e3e7404280110032347c0618463003e34640008463000a006468f80c3008e021416285e5020a39bc3d88d1b0036179400c8d1f1a4a34641458463000a030c023808500220b1458687231a26001c02583f700bd006e3938a07003623047cf8255035e1c2c205807c803f349c7c982e711820e1c15f8f9f002618c403182dd05d2346c0ce81af1a82344c3ff8ae9110a30546d3840b15ea06f4093804b0bd2178c69982ab003e3c8c3b1875b0a3a094200fc0011a32347c6938c15000a00447c982e70e4e29443ff80c3058a230448d88c500ce1dec28e80410ec6034c74f897880370c4c31440199a3200640238085058a006c68c8019000a030c0088f93057e015200dcd271cde015200cc0011a3211d4023801b0002346423a8047010a00441628b2f003200446928a5106e6008200cc01f0d7e00643a380a08037349c07a87a3003500860008d19165e011c6158113076217a40418d1a803f346400386bf082e0e8a008c141001200846918011003b349c0788d248023007c0008d19000a03d4008899f1a4215fc2b9837f008e0b142a78539132614ec29b801d01ba0acc3d880db01b218ac6ba81470cd900860108d190002011c0428c2b06fe0b14003899f1326348468f80270bca39bc3d183311c1e346c3b785671a4a22bc59c810701f607d453b8036804f001c69380e88043000468c8005058a011c7ce808500220dfc29c899f132614ec2968d211a3e0084630857f08ea11cc69382dd07662d3403283330046346c1258b5b0bd22d12010cd19010a04dc00a4011933e004400fc9931a3d005668c8001058a011c0188e648023000468c8d251a420dfc02382c51352264c00a8313003e349c65b80b301e200442f48d23000e0a0470780210047000468c847502ce2f82010cd19000a14d47cf401f935200544c980011a32349402380b30bd206ac69080091a32000407a80de802b2b9468c84670002349459c8d21002a0f4c1e6865b003e349c65b8010803f346400083cd07a6011c162854d0bd2041a00ac0011a32264c6928d21008e0b1408785e9003200540d5801b8c56002200ac0011a320dfc6928cb7000a0b1469380f1000e0b9c1a688fb0d6a23f448d80c31181004668c82c5008e388c05d8d22801b001c30d809c80030004004400b9a32349c5fe811a8003004468c800b1a4a1c1c16289150066011c108800d000a1e4439e809900c62c340098d1b0e2e1484115879311220d7c09c8023000208f4118827500f21ec46f78102801b346469287070c62030c01985231a4204640098f2b1a46003468c80330232030c3188b64801b048c2f38e2d0bf615b42db806100d5002e68c8047001a348c042800b058a3e1468c803302322ce40068007016a084406680d50c6e33bc0868110801b002468c800d002a3484108863117c62f7406580a4801b34640068d1f009a006c68d87bf002a3484242800b054e02d401982c5042200243cf80f3167230ac31883bd01d607dc67780cf02562fe4460860900ed003668c801f0036346c026800b002a1efc6908485016a00cc1628211180a00f4004879f09fe)) (q (ReplayFast.packedGroup 3 0x2c5c012400b9a363d3c00440039a4234640068011001e18dc06182c50566000c005401199e2003e0088d271a4a00340788d228017346400483870016347c23383d3007214d41d340039a3200446938d23191e030c00486311a4a0dd4162800b12a6003c69180111a4a002c00180b10875003e36e806e801b3464061800b058a118c04280348017001468c80c30016001c31883871a4604f401380bd002a349409f800d0022349c04087db1ee201ec4cb858680173494006800b1a3617d4006800b196e346400080471a3600446938c8f06862cbc4a980c3058a042415b800f1a320b1406180111a4e2cbc64783430212) (ReplayFast.packedGroup 2 0x1c2171a4a08247164001800a03cc68c8001000a000c0038ccb1a4a002400080050006001c691877d0e662662004cd1b0f76124a002c009000a346400580c3002618c47cf81af002d002e68c800b1a32000c6928d2301860b1400680031a4a348c51f86370c6201b2006cc9905660adc0ce891b1872))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x8088000000000008080009000000000000000084000000824000000000000, 0x8000000000008080008000000000000000004000000828000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8088000000000008080009000000000000000084000000824000000000000, 0x8000000000008080008000000000000000004000000828000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8088000000000008080009000000000000000084000000824000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8088000000000008080009000000000000000084000000824000000000000 (by simp)
  refine peel_all [50, 53, 59, 86, 91, 156, 159, 175, 183, 231, 235, 243] 0x8088000000000008080009000000000000000084000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000000008080008000000000000000004000000828000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000000000008080008000000000000000004000000828000000000000 (by simp)
  refine peel_all [51, 53, 59, 86, 159, 175, 183, 231] 0x8000000000008080008000000000000000004000000828000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
