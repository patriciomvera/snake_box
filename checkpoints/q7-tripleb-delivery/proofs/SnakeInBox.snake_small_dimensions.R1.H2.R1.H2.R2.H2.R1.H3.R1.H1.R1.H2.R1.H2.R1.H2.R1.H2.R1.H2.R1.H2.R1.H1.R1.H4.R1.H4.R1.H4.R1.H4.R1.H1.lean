import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61dc39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd8daa248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14624c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb9d6c236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13a844)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba354668c5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e22442)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc9d8c240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3544e895)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2444688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf8dea25a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc2d7e23c)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13c8c8)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb1d5c2b6)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11be3026e)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x131832)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c244)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1386694d0)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239434865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10d613266)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x4f01e)) (.fork (leaf 0x1922a444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf4de2258)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11d88a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13b846)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e42c839) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1025fd260)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcdd94242)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc59873)) (.fork (leaf 0xea1cc32835) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c436)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744680d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfbdf03de)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc658523e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12f65727a)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043f879) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xed5d3254)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb5d64234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10760740c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b66f280)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61cc29833) (leaf 0x142854))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12589a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x20238440861)) (.fork (leaf 0x1b22844c889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1338b6)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x5)) (.fork (leaf 0x15224444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbcd722e2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x125643484)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac668cb)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1368bc)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xba1540e815)) (.fork (leaf 0x16228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1005f93f0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4748b1)) (.fork (leaf 0xfa1d439865) (leaf 0x145683286))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a432)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a2344580d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc4581300)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12d653278)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3d877) (leaf 0x14785e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11a804)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04406)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x123816)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13a66d280)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdd5b324a)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10e615266)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x13623c45883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12964b276)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac738e3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x122814)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1376674cc)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d42a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe37a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x17e2ec578ab)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12f82e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc7d8830e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13165b27a)) (leaf 0x1ea394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x20220438861) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeedd63aa)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xb7d68236)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x121e3c272)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xda19426845)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x109159) (leaf 0x10960b414)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x141852)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61cc31833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd9dac248)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1422644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x18628c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf1ddc256)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbbd702de)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c1380)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8c7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x115623444)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde13c1780f)) (.fork (leaf 0x14224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x103153) (leaf 0xffdf825e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x133e604be)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d439855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619430)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12e82c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc357f2fc)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12c651278)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xea5cd252)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb2d5e2ba)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x138840)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7e0dc17827)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105603262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x1408d0)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdcdb224a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e440879)) (.fork (leaf 0x1b62744d893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14266)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5b036)) (.fork (leaf 0x13623445883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbfd782ee)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128649276)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c7250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c728e3)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x118e2a26c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2644a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xced96242)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x136e664ca)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e638c69873)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe25bd24e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11361f26a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4888f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfcdf225c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc758723e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13065927a)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2022043c871) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d5254)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1398c2)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x108e0a264)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13be70280)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2744d88b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7)) (.fork (leaf 0x15226444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf3de0258)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbdd742e6)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x126645274)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xea1541a815)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1308b0)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe0dba24c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b434)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfb5ef3dc)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11f80e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13d84a)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb4d62234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x106e06262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd45a1246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13ae6e280)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3ac738af)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12681c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3345688d)) (.fork (leaf 0x1762744d81b) (leaf 0x15787e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x134838)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x79072)) (.fork (leaf 0x1962ac45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf7de825a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11e80c)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a64d276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x104a07) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x129822)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb0d5a2b2)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2744c895) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e00260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xd0d9a244)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x137e684ce)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x148689510))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe35bf37c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x114621440)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfedf625e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x120810)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x132e5e27c)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14622c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12b8a6)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xb8d6a236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x122e3e272)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xde19c27847)) (.fork (leaf 0x110197) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x109e0c416)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xd7da8248)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd95ab248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b22644b889) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023fc778bf)) (.fork (leaf 0x18624c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf15db256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba56d236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13a8c4)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11562326a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224447889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xff5f73ec)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x133e6027c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110619268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf95eb25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc357f23c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12be50278)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f43d83d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe9dcc252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb255d2b8)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11c63126e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1318b2)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd1d9c336)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x140850)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdc5b1360)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c440871)) (.fork (leaf 0x1762744d893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10d613424)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5602c)) (.fork (leaf 0x11e23445883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf55e3258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbf57723a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13b8c6)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8d3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11862926c)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x13a2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1025fd3f8)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xce595242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x136e6627e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ea1d439865) (leaf 0x146685508))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13583a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfc5f13e0)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a)) (leaf 0x1ea3b4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2022043e879) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb6565234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1328b4)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13b66f4dc)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xd219c32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x85)) (.fork (leaf 0x19224444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbd5732e4)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x125e44274)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b869) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c678cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x13a2540e815)) (.fork (leaf 0x16625449883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x130830)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439855) (leaf 0x145683504))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b9370)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1422744d895) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11161b268)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfb5ef25c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc4d82302)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1478de))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb4561234)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x106605262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x123896)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13a66d4d8)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdd5b3364)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615428)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x6b056)) (.fork (leaf 0x19623c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x129e4c276)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10317b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc838e)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc738e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x122894)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x137e6827e)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x17a2ec5a8b3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba1340e80d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfe5f525e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc8589310)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x110a1f)) (.fork (leaf 0x12622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b826)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xb8569236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12263d272)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xea1942a845)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c264)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x124898)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1418d2)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 5 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12581a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13224444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbc5712e0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x125643274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c668cb)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13683c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x7a0d40e815)) (.fork (leaf 0x16224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x108153) (leaf 0xffdf83ee)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13466127c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdfdb836e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110e1a268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc3d802fe)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x12ce52278)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeadce252)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xb355f2bc)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1388c0)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x10f195) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd2d9e33a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10716f) (leaf 0x139e6c280)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdcdb2362)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10de14426)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x5d03a)) (.fork (leaf 0x19623445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc05792f0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x128e4a276)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c738c)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xcf597242)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13766727e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da3ac568ab)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfcdf23e2)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc758730c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x130e5a27a)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2022043c861) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee5d53a8)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x11b806)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12163b272)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xba15426845)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x10960b264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13be704de)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ce12422)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x87)) (.fork (leaf 0x19226444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11d80a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x126e46274)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e434839) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a62cc49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x101dfc260)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xcd593242)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13f8ce)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xea1cc32855) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe0dba372)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da394568a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11f88e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb5563234)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x107607262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x143856))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1348b8)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf85e925a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11e88c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13c848)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43d86d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb155b2b4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11b62f26e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd159b244)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13866927e)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x104147) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17e2ec5b8b3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114e2226a)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xda1341680d)) (.fork (leaf 0x12223c46889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x120890)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13365f27c)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18622c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf05d9256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb956b236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12363f272)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xa213c2684b)) (.fork (leaf 0x1422644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10a60d264)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xd85a9248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13de74282)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a1a779ce9b15093bc674d8a829ddf3a6c5404eed9d3629fa74fce9f14d13bae74f8a669dd33a7c5324ee79d3e298a772ce9f14c13b8e7598a589dc33a745014edf9d3a280276ece9d13fd3b6e74e89fc9db33aa44f04ea39d46274276bcea3139d3a9675289c29d333a944e04ead93663ab474c89a49dab3ab44d04ed3911e13ea768c88b09c93b3e446823c9d9b223409b4ecb8e92252c3a64ec98d361efa763c6eb1d8b1dac3a34ec38b0617a2760ce7509b61b8c2684ebf81c2224275ecb9117263aee34e889a9d732dcc73c8b749ab3224406e8d5901c53ade3d087a31cd93ad60b285cc9ac309d46b0827c9c13224c2e5891b0b913a564ec89db1d1f138c04388989d2313dc44d4e9f94ba39dc52f4e9b94f6162c53e4e9794d623845364e93951239fc5454ea18a3a225a758ca49148e236450e4e07946203245194eb39d66290c5188a331d4e3acc7558e9d1486381c4f98a03142a3acc74e8ea91486381c5228a29145628745088a011d6227c2753ca0711ae2822703ca33146227a446889ea9d673acc7038e9d140a3aac4fb8ea713ce3a8c4eb8ea11d263a5c74d8e9f1d223a3c6998d3112cd3a3e74789749d233a444c14e9f9d3e263274dce9b13353a5e74b89aa9d273a4c4dd4ea19d422722703ce9d1d563aa47518ea51432286c5038a09140627cc4fa89e913d6278c4e889c31c0e3a6474a89a3134a267c4c98e091321381e4d989ad135e033c7034eb39d3a3aac7548a2d145e28747578a15140627d4758c9e113b2232c4ed4eaf943a281c46a8a089d5b3ab44c78e7313213ab674a89929c0f15144484e9d93f239f44fd4eab9d523a9c4f24ea99d523aac74e8e991d2a26d44db89af134626944cf89931c0e2642755cea513893aa675189d29d4f3a9c7528ea1138d3a9e75189d49d4b26f473d89be9d47272c73a89cc9d433a4c74e89b89d273a5c74989a89d2f3a6c74b89989d373a7c74d898a9d3f3a7c7508d311a5e2592750ce8f12e53a7e74889809d3b3a4c74c89a69d273a5c74989969d2f3a6c74b89889d373a6c74e8d2f1a5a258a74ece8f12e13a6e748897e9d333a4c74a89949d273a5c74989869d2f3a5c74c8d2d1a56258274cce8f12dd3a5e748897c9d2b3a4c4c28e951d2e34a4693895c9d2f3a3c4b54e959d2225e2749ce931d2a34ac694895e9d2b3a3c4b64e9392f63a4644689769d1f22244b44e8d801224640054e8b8012245c0054e89801224540054e878012244c0054e85801224240054e83801223d40054e81800a22e40034e7f800a22dc0034e7d800a22d40034e7b800a22cc0034e79800222c40014e77800222bc0014e75800222b40014e73800222ac0014e71911e222c4524e6f911a22244514e6d9116223c4504e6b9112223444f4e69910a002a733c88300153996440800a9cc721f40054e619052002a72fc827001539763c0800a9cb71dfc0054e598d5a001a72bc6ab000d395635480069ca71a9c0034e518d4a001a727c6a3000d393635080069c971a7c0034e498cfe000a723c67d0005391633d80029c8719e40014e418cee002a71fc595000d38f62c980069c7716440034e398b1e001a71bc58d000d38d62b780029c6715b40014e318ad6000a717c509000d38b628380069c5714140034e298a06001a713c501000d389627f80069c47133c0014e21899a000a70fc4cb0005387626480069c37131c0034e19898a001a70bc4c3000d385626080069c2712fc0034e11893a000a707c49b0005383624c80029c17125c0014e09892a000a703c4930005381600384910009380e003848f00093806003848d000937fe003848b000937f60038489000937ee0038487000937e60018485000137de0018483000137d60018481000137ce001847f000137c6001847d000137be001847b000137b60048479001537ae0048477001537a600484750015379e00484730015379600484710015378e23680089bc311ac0044ddf88d200226eec4650011376e23180089bb311840044dd788be00226eac4510011374e22780089ba311340044dcf889600226e6c3ef0011372e1f680089b930fac0044dc7863200226e2c3170011370e18a80089b830c4c0044dbf862200226dec253000936ee12880049b73093c0024db7849a00126dac24b000936ce12480049b63091c0024daf848a00126d6c243000936ae12080049b53086c0004da7843200026d2c2170001368e10a80009b4308440044d9f841e00226cec14d0009366e0a580049b3305240024d97828e00126cac1450009364e0a180049b2305040024d8f827e00126c6c13d0009362e09d80049b13042c0004d87821200026c2c1070001360e05280049b03028c0024d7f814200126bec09f000935ee04e80049af3026c0024d77813200126bac097000935ce04a80049ae3024c0024d6f80e200026b6c06f000135ae03680009ad301ac0004d6780ce00126b2c0650009358e03180049ac301840024d5f80be00126aec05d0009356e02d80049ab301640024d5780ae00126aac02b0001354e01480009aa3009c0004d4f804a00026a6c0230001352e0028021000d3526002801f000d351e002801d000d3516002801b000d350e0028019000d35060028017000d34fe0008015000534f60008013000534ee0008011000534e6000800f000534de000800d0005) (q (ReplayFast.packedGroup 6 0x39b2703c671112d3abe27a854a9d3b16242f14eab82463f7a754c2f10e562262759c5b70b7239b276fc325076e0d0a770ce73093d3a7e2da85ad1cd93a6e37186df1cd93a4e5f182b117c93a5e3a5894f0e8d41ae8358e971d263a6c7758a791d3e3b8476f8eb31d523aac74e8a59148e296c5038eaf1c0e2824524852b13b5381e4f089f51c0e28245038a49148e27a44f580c50a862242703ca0313e2280450b8a291c0e28fa76fcedf14223b8c7588a249dc33b8c7588ee1145229047598a5a9d2f416c551506b956e2ad48358aa51d2e2a9a835ceeb14ea3bcc77d8ea5a0b62a82775ceeb1d4a3a8c520906b1dc228aa752ca571d4628ec5188a3314aa292446d8a469d4741ac5138a251d5e41b676e8a0ca0d73b7476f8a129dbb3b74835906d1d463a948348eaca0db3a544ef506ba09a27ba834d069112226bc25e89aca0d326b402a89aea0cf2d947418b66a0cb2e7c7408ba0a0c72eb43668baea0c331ac7e58c68a0bf33241e48cca9ed73dac67a843319e53dae7b5889c9db334547458d16a0bb34747468d1e9dc33b7c50b8ee1209a3aac4f94edf9dbe417474a8ed8a0bb41344f8505b952e225c2dd8a98a0b307440d8905781061d6c44c505583862252829cf491cda1afc3a35051863a3cd2827c8950b1219a4312504d93d23d044f5504b948e29242b2855f1ce13d2e44a85890cd23d2a824c4a50a71411e73e8e6ea08b12ac2e650438b06179a820ccad06ee32ba81fc50d094a127a81ec6e709b21342798cf311cd940ee3808898a0730af415b8e6ea06f227441d8951108140d60e58894a06735c46ba81aea063360c6be81aea05f106c44e502d91221494815c66d0a9540a67838e6f00963d1a813c89d10d61e5441d50258f1a1e3c73650238b8e224a810c5a7112d407e448854d1fee40762ab8e70a00f07340e781d31cde0acc80388a6a03309f46b0834b068636ec80c501b909e1e1442150199b2e39ba80bc65703e6224a80acdad1cdd404e1d983bb114d404646681b2a01f224c0aa8893023606140b8500d839e046c0da500b9e2a39bc01c80c2a01310e40e981b0a00f0ecc15a827ca00b065c03950038d821b1c736500187720c9c1a14fff86de0dc47374ffd86760ce47354ffb852a0a644618f8511213fe644c870712861c227fbc8910a9a38942a54ff59e0e09da7f9c70311313d4e44d87211ea61c5a7f8c1cf03913fbe0e181c71b1e3fb60e88e6e9fd707dc31e4fe98ac2158c4544fe78fa61f3c3e687d11ce2156c2ae88a89fcb32b43ea8cae9fc71e6c3fa4fe18e7a1cec3a18e710bf222a27efc1af118e06ca7eec5670ad222a27edc4d90a713f666c68e6e9e931be47a44fd7912e167c309863c9f173e2c32988969fab225c28d86530b3219c431f4fd38c1a182c7e8c6b51cd93e0e7c187c89f9b1bdc7e64fcf8b0a39b27e6c6b50e913f0e44b86531f853dae6798cf51ed6215444c4fcb8ee2226a7e4c6530c793f1e375889a9f8b1cdc3988e709f87225c2cc850f0cda18fa7e0c7d70fba22a27dfc71b11353ef63cc87971cd93eee5688ae69f732c740ea8b1e9f6f226c43586f10d323ed639089230e353ece07288909f630c244534faf912e16643224fad8e1622627d5c3251ea13ea621b81b29f4f167c7d2c5750ae13e8e66e8e8719bd3d4e7148f529f4332b465787e10fc639c27cfc891040e039a7cec0e711213e6e44d876f1e553a4644888cf01c13d067a08e9111213e666038c1a9f2f31d47428c769f1333fc7c44f95886210627c9c90708393e4631388949f1f0c9420b4f8d87b20a4a7c5c8970a1e16647a64f659eca34227c4cf651a0d3e1e3e787cd11513e163bc889a9f0721a443188a89f030c7c7ba4f7f8f82256c3e24f7d8b4a1fea7b4c86b1ed13dee1e982949ec33d8444a4f7987b20a527bbc6050ae13dd644e84471ea13dce1f481389ee3146c3a64f6f8bde17cc4544f6d995a0dcc6574f6b99e610fc67a4f698d361c5a7b3c73311513d966818e891a093d8e30a86131cd93d8643685890c3d3d6e3798f5a9ebf167444b86530cda143c31f4f5d8b3a1ffa7adc6f11cd93b3e75d8ece9eb30f4c11d82949eaf224c2e289330b853d561a388fb06913d4644e81991ea13d4e72c8e709e77194c79d4e539ca622627a8c43108393d3e375876b0e9d3d36336863e9e972254307886d0c3d3d2637b8e6c9e8f0a5c47e82929e8b183c44e4f439d12114a7a0c091112a13e444d4f3f9126194c2d28f389e7b106444e4f3b8ebe146c29c4f39912612b440785c49e6f096c12b8e6a9e6b0d0c1a58d9706de39ba78ec25f1e393cce44a812903953cc62c285e29e5f39dc2b985a10ae13cb644d86990e2d3cae38f89450e393ca644d886b0db21c5a793c79d0f3e39b2792c7690eda22a2791c44910ee225278fc7251e3d3c863ac87531151394e72987071e3f1ca47384f1d84ba39aa78dc895088e023c0e14f198b0a1e7c2b84f178bd624c42f24f1581d203ac7374f138dae1b6c7364f11912a072c47381c69e1f023c44a886f1135394e44c87031ca61c1a786c2c1057e39aa762c6d51d893c2e1868f098daa1d32783c29d054639ba782cd251a693ae675c8b7e9e073ae45be4f019d722dea77fceb916f13bf675c8b769d273a4c54a4efb9d262a4a77cce9315213bde7498a8e9deb3a4c5464e9b9d36) (ReplayFast.packedGroup 6 0x3ae28cbcb1b165d465658c8b2ea3272c6c598519195de2c0a8c7caf1160941ae8358adea31b41ac56e4edd946e3bd2775ceeb1dba283a775ca0b14453c166868f049dd3342c7824ef39a1a344277dcd0b1a21462e8c58ac69d4b462c562506ba31641ac5644ef79dee2aba8c5d18b1d4a3bec7798ee91dd629da8c5cef71565462677b8ab09e0b343c7824f659a023d927b5ccf11ed5461e6778f6aa17333b485c518599d642e27d1ccc71f45460e6628fa2a0d3330c8345061998241a276accbf1da93a666338e989daf319476b4f9798c63e5c8308c6e9f2f3e5c63d5181987245fe611917d981a45ee5fe917997ce42465e88ebda0c62ef2773cb8f1dcd3bbe5c68eee9de32e2c7785065970e3be2831cefd20c641945c28ebd172941968328ba2a0c7418c5d84eb996aa3ae2781cb531e053c065a88f00a0cf2d3477f4efda2ee3bf48338b4b21222d6a833d06716d145de59a9175964245ce585917195ea45be572916d959e3b9655d8eeda0b62aa277aca4d2099416e82f905b1dea3bb45378a4b1dc9416e82d8a9aa0bf28d476cca0b143d3b6e4cf8edaa0bb267476d4f059e0a417476c8d1aa0bb41746914f059e0a417c76c8d18a0bf41746904fa39f46336c82f8cd09f473e8c6725069a0d2336482f8ccea0d33e8c6714ed59daa335c82f8ccc9dab3e8c6704e999d3241846394e999f2e31fa76bced720c231c276bcf9718f93a5674a906118d93a567cb8c789dcf3b9c74a8ebd17393a568328baa9dcf418c5dc4eef9dde3b9c75e8b9a9dcf41945d44eefa0c62eda778cef11dde3af45cc4eefa0ca2e9a778d06317693be677c8ef11d7a2e5a778d06517493be68318bb29d733ae477c909116c53be68338b709e073c0c77c909116c13be68338b6e9e033c0477c909116bd3be68338b6c9dff3bfc77c909116b93be68338b6a9def3bdc77c8ee914e63bc277bd05b153d41368268ef71dde3b9c538504da0b62a7276dcedb209a3a5476b8e991daa41a28b5cc5f18ba45ac62e830318bd45ae3ae88989f0b3e141868890a00f074480350159cf209f46b09015043945a60b081631b323fd27f0c7411fc141c62188441087a41c27f7cfef1129401673a808f2009459e73b815d025e04328b2ce790d7e1a5c34051639cea135c26850438bda410a8b0c8970cda421a822c8930be241128afce750152023c0394fe79126202c2bf85caa01b421c44b503d9cea40f2808c1cf02364044806503f9ce640fa7d2ce771f49406e80d889c9fe322540948ff09fd31f343e78fe91fcd3f6e2898fda9d1b3a34443515d912a0d841b181c29e3339dc78c4ec18a4e181c760515b8a7624842a051598e9224b43a75157912605b446e816e9d233a447d951558c7e225a8a9ce7d014d454620e889ca29f105444e514d883e22728a5c625112945263118894a28f188444a51458b9a224a8a1c2df1131450673c8680a27f3a2443c513d9d021aba745ce8b08cd44ee3208896a27318f444b51379cfa142a89ac709113144ce38c889aa2631c8444d512f8e0a2262769cf411da53b362c58ecca25b39e410e512b8e0e2262894ce770219449e16e8898a24b0b8444c512385c62262890c2e71131447e742831aa23b0b9444c511b9cfe165a88cce7500e5445e739802ca22b3a0412a51139cfe053a888ce8707e1443e0b98892a21b05b4449510b9cf601a2884c1691125441e0b78892a20b05c444951039cee15c2880c1c5112943fe0e38894a1fb3a0c10950fb8392225287cc5c9112543de2e18892a1eb172c44950f38b8a224a878ce8b10fd43be38e889aa1db1c5c44d50eb9d1a221a874c83b1139439e3218896a1cb210c44e50e3907e2272870c83d1139437e06f8890a1bb037444850db882e227286cc54f11213cae795889aa1af39d42684ea78aa22242751c63f112d41b631d8896a16f3a342374ee99dd242dc5288eb1148e29245298559146628dc510906d140e3a8450450b7a16e3a8c5198a311d4e3a8c51890b721ae41b45118a0b1db6413474a8ed71d3241a476a899d117a267a753ca1d14423a9c83650d7940e02b450450d5986a3f1461b50d3912e18f449c8640a1a3225c3298fd6a19f05ac44950cd8eb6146c76550cb84c2098c7354f2984723ca2864c64f09c214f2863c747128e1d32862cacb0bea2b32861c3b7079220747be50c1865239aa85fc0e311213b0e2f68ec2a17b1ce439f88a8a17720743fd89490fe941a683489b09d473a8c51d4f6b9ed633e285ccf6b19ed42de7518a3c9d2b3a544ee504da09a27b285ac8150ff542ce01d8d6704ed42c60e881cf1cde08a4803827ca15f06c447181b4a15b334c40f8cd4a157047c6ce81b2a1532f8c1528be4a14f2c743158b1ea14b30d43958c369f97381c7e590a38a92037a850c08f213f226c3b78890a13b1d7c7e687490d7639b284dc7491c863fca84cc2751b6609da84bc6cd0e9142562fd81931ce2424e7408e6ea1232d647038b56a11f2cac5968b1d163e2c444798b08a11b187c44a508b8eba1d5c12c8274a11319b431d50878a4a18ea842c64d0c79420e3668746a10309f445d8278a0ff08b416f507d826619a444a507b9e421d3283cc22d087a0d0a83bc7270e4622a283ac22906de0d1a839c22d085e0d0a838c83f0db22262837c895039a0722756c3d902aa0eba771c5a10b52))) (q (q (ReplayFast.packedGroup 6 0x3bb277acedb25523bd2775cedb25523baa8c8d18d2321463e8c6918ea38f3b6c92692a9238d460e85691829f4742b47d15187a15a461a834d0ad20d141868569060a36341748d851afa0ba46ba76bd16b1dad3a668b58c5b1d314be682e8c86a5ef417464452f58a26145c73652f3826644a2978d0cf1abe4412844d089112d4bbe7378fff04520d12976c13521f54bae28685b51dc14ba67dc8b2aa5cf200440388a8a03f22446ff84b5203d4b764499045095617c496e4e9d875a32f28eac60b0c1a19a42c491d51cda486c7078e9ca5cb4b0488f88a6a5c744bc4a0912aa5c336d473752df9126451496ec92f20454a6e3ad929aa5b700cc90652d9963a079c58f52d7847644c296ac2a3007209ea969c81d0ff54b463078894a2972254436858922954b3e5248559148d4b363f287e71e494b2e9548edb1dda43147dd52c98eb614643a452c78f164392962d2c104ed4b0e13b82930952015477052c1853e0a8445352bf8ed61d4295ec1d1039e40a495dcf0704660a6295cc22f05b63a3c7f952b78d764ad63ab8748a56701fc0e881b4a5630484958504d887a4132958c03f078e05d2957d0a917e141ae8548beca54b42b4653927f2372461c83092ad9eca46147c492a69cc339847f0518d9db646349568ab925564a9483552ad9d4a41aa955d27715494176640879b19053b6e535812314d94aa69548edb095e4172954c89320ba010c76d52a79a263c12952cef723154a8e1e983aea54343145535117809200bc88b529f949203c4523528da51a1f1a94ec0510062445a94dc4e11fe54a664908faca52f00bc0239116a4df20249375295901e3d72949c69b0f954a4611b912ca51f0c0c3b38898a51b39443df528b9b3639ba944c2ab1cdd4a1e2238420a50b0ec445352838bda39c2940cca7237248f493fccb5196e3db464e8ca0a09b02149314eb1963a18b458f4eeb9dd63ac4826527d97da49ee5e18bd6a4f32b2c2ff8acca4ef2b2c0c48acca4eb491c81152738b061f1c71e85e89f6b3ed444d527199223282937c80f0792497c449526d9df63ba270bce9d0b12385a935cacb0bf62b32934caf315f53e4644a85810bd238ec7c85267912a16048a58e3b0bd149967138e70a4c704840d65261963a18bc58f525f82420d2292ecfad1c5a3fca92dc08d22a549666058c12a4af2b2c2fb8acca4770db491d4e29a26238a487652558b12207474e8e179c2e17a2929d1031cd949466168c42a49f01d488c524d970208bc5c1524b847244b2924d0f31c3643d2923c805101a22a2922c81d1d39490e64a9241994a32d291fcea91cdd48f68c190611eca461477d8f891dd148ee1b588a69c6f2bec5884e3f9c7e38dc8a550d99122155427690d8a47310d486d523787723ab291ac4e10cba14e2919c8950b1213d4439908ca453194c91452318b161efa917c7550ec23e1a8b2c68d22c948b61df803f04e948ae88088e521fd48a62cc8646a3fb10bc8fe5227912642648f2910ca44b16cc8365223a0da24d489d522191260efc090922102b6433a910c893077e04841119219219d487e2538ee0a43b405c89d521b8b5e16ac736521982b239aa90bcfe9240612ac8ad52158b46167c736521386460c847355211822a04c4894520f8b6220843fa520d84ee23e413d520b9026224a7d2c59f1f4948263c387891cd9481e3449140a40b169432352038fa21f4c738520182aa224c8108fc8a3ff224c0c3803b22ad47f621f90e0a3f7169440587fea1830c9c86051f98402082445351f782420f1c116907912160d028fac89d086a067c81751f3913210d403e9142a3e3068c0d08e6aa3df00d48f051ed9c0e41b28f5c12f225147a644983c70242479e88488e9219d47960c281871cdd478e0429142a3c308b41e38274a3bf00cc0af9116a3bb021444c51db8f221e4c73651d98d961d1a8ebc75d060622628eace451c921efa8e9c8990eae3fca8e8c8970b32193487351cf912e16bc294906ca39b323c65151cb991e327a74acc8518c23a528e4cc3b1899471e8bc8c2aa38b303c61551c3981e30928b7cbe917fd418e8318bd2a2e72efc5e95065977e2f62833d06720c945d65918b36a2ef2c8c59e516da2da2c3277fcaf716193bf657b8b129dcb3b94573505ba0b62b0a77ccaab158545c682d8abca2f72aac55e5181a2fe4604627517fa2fa45fc61e517da2f245f46135179a2f245ec6085179a12245e460050919d7a42445f54ebda0c63af45ea5063a0c645c477c8efd1711418e8318bc0a2e345c477f9177169d45c68b89175167145c68b89173164945c68b69171161d45b68b6916f15f145b6772916d15d13b967768ee515a53bb682d8eed157d416e77a905b1559470669c8d371ce6014479b802ca37f3e143bd50958bee063484a4f778b561e2473b85850af23dda7d3ce770f26184c7d351bd90f61df28ddc87b09f93dae18782f89db30fa41f3505f88ba0f9276ec45d047d3bae7758edca09b3bac51b904d20be293a77aceeb1dea3b6451c4fa39f463daa8c3cfa3230d460e8c19186a37332ac65d51b7995232ea8daccab197146ce6548cb8a363322c64d51af991632628d6cc591d3146ae6198c48a35330c462451a79866311a8d2cc31188d468e6038c1ca3432f7c5fa519f97c22fd28cecbe117ed466e7738bca9d732d0c75c5199968a) (ReplayFast.packedGroup 6 0x3d8c99f88951c2207cc09381331d463c1c9ae93629cc32264370875b0e92224c0ac91291cc24cfc0f987f322714cfe44c81ad0366363c970884f267e3a3c89552e191260ee497892e10685398644b864f21a54d6e44983bf26b54d9e73d8e6ea65b4cb444b50b1a41a00e4858535d9062225c319866d0cce22440258e6f1b6a3b7c44d87cd0f9e4d743d590f11e494d8e149829707b64da675d87bea6c34cdc9a388990dc2225c22a845707ea101c1fe840d023244a41c5936126d24d1c3ad8898a6d34da49a388990dc24cdc44b8ecb0e9a3e143a48407081a44a40ae902107320e2c9ac860f10623d8c9b192b71c1e3c1c9b382931b5e39bc6ab804b04f22244117866d26761dd47d68f170caa17b47305369908a488c427884d1c0e19a497e834926d241bc6ea83771d0a229a9b4c897108a488c42788490cde199c1a487db11514d9e3a68ecb1ff54d96304885310894d8e44a83fd081a073c7ea90faa6c321ac44d535d9132213c370935ca6bf183c4368844a6bb226494c933f8e56226a83ed129112e4bcc83e933ea6b700fc86753598d924cdc9a388990dc21d6c3a44ff584b23fd29abc111039e3f7a9aac04b1f654cde28d8896a6a344d4117811906854cd608c81aca65f39ec73853259b6a36e48405347912e146c9a38399076e4c9422a845707ea101c1fe840d265e4d1c1cb839907b60edc992889707ea101c206889b0dd64cd401d8d5d1aae224c3299351106e18243078833112a0f4c2cc8fc31d4622443378667023244a483981af0b1606ec3e38fcb245e1d329a8c8970ca64a0299ac89b1cee225c99a93510c2a4a029a8c6eb213a0a8c9a8532f912e4cbc99a92809b8708b480c4d9f8d324502997c6090c1e4cbc44a8e6f05de0bac1e688a71b3e07346c281aea66b225c3299334a0a73b1c3b586c520a54d1e1db932508aa115c1fa840707fa10342058259268d3dae44b92fd21ce183c880c89521f6233c8804dc780963f2a961c05311214cbe08891291b1e06ba99cc1151bdb07bc0d65347912e226c37593470d724d0a9a3d3471126056444d86eb112e37b499c889b268e37b444981591cee225c99786cb0fe639b47b18527266a44e2997d3471126056447b889b1bda225c997889b0dd618543048f630a3647647598ec71f0a1dbc08a8891225206bc9618d8f1e0d4cbe99a9280a6734ce436587f30a363d8c99a9138a687146c3af8748a66b224c44b8115202e44a499a81ac9bdb1bac44b87a10d924ce4117869922814ce628d874923ae1d6c8a15353860248b29a3c8970a364d1a9a5c119068542161809316a68f225c2d293470c1242129a3d3470ca6225a9a3d34702b204549a59128a68f4d1c44b90d30c1e22542cc8ea31c0e20cc44d86eb1b12361c6cf92fd20aa06b46ea81cf1e824d4c869883311361bac99c8d451cf6225c2cc889b1bda4d0c157932ea6874d0c6e3907303f612bc0ff92df1ed617b47e282f69b8f0aec9a85339a672229c6e38dc11b860bb413b90ef1aae4cda9a9ce6f1b5e36e417890ef0ed63fea9a3d34b023244a28ecc74723b24d1a9a8c277059e09e29a7c8970c121934869534d903a4a529a5cd85112e169489c8837103a41cc8fd93498d964d1e3648f62a52b1ae494a53359b12361497891051b1a4cd29a2c1f703594d0e15d8301007209da6cfc6090c1e225483781cd1b3e06c29a0c8971c0e081c99fd2d124454cf644b88391e92168c89c533b912e4cce2cc8f4ca65f1bac8638f850ed61dbc149932f1122012c9995339914e226c6e38dc105d61bac73790c70ed61dbc149804b11214cde3b58292a3a3474444b53359b0a39bc44d8db51b7a0d1442888970c121bac435878510894c961c69324a66736bc7375331a45e14f48788fe8a65f0a5414c8ffb1186431c2928890a64b4c9444b851b0ebe226c37586b90e913cee2568f3aa65b19a48e7532b8f0a21ac42253299126405c99451d18cd24742994c11525e14c961fa840707fa103412c82d105aa09f46b08db91cde4c9e44b851b264e182430788950222073c09381b3225216cc97e9324a64f225c99188930ca6434a992d0171d454c8e44b8159021e44a46c790d30c9e196c0d953219d7e35cc86e531f8a523d2298ec86b1eb6211298dc86d21d14c665658acd031a064c737501d8aaa407298bc22d076e09d26c9d0cf1b264432905c3bf24154c5635893138ebe1d2a988c1ad1b2a06c2987c22704f94c3607680ef114d4c2e6de8e6ea613224c2be880b21e546b636191ac9f1f22742178f8ea60f0edc83c530584520d02981cd7f1af206aa980c5750aee47d62188edea5ff227497f833b23ea3ff297fc89d086a45448a6819d1e1947d678691f4a50f10c494352fd9c0e19a487d52fb84e6240413d4e95886a450a8d6c7730a4a1d1a7a6c5251e99481e8ed9206a533226494c912ea503225c28d90d2a15b42b4940523da15a48f28b5d16b2359417682e916b1d293b568568ed49f2f45ac7cb51899db64622833d24d20cd3bc69268ef09ddf4934777519ba49a466a752cedb1d493bde76d8ef6a0b74aa476d905aa3173b6c8c55179a552493476d917918493af676d924d25523af2831d2a91db64934831516d9db64aa48b6517da552493476d917ca1234aa476d924d21222ffa8b8d2a91db645c2772cedb25523b92776cedb2552)) (q (ReplayFast.packedGroup 6 0xff42038897268e0fd46e3929b26e220cc41888390a3639dc30a92310c1e22549ae8e6f1cf6480c70091651d1e08bc71684df1b1e4a628b2d16525e604cc0ac83a70732224c329933b1faa224487d889b20a64af47a98f0700963d628b2c8970a3639dc9188e6f1cf6480c3e687cf22ca4da40ac85b31126194c751866f0cce48bc998889b1ee220447925369912e146c73b8615213a096478391290b164da46c4858b1e0e380444b92311cde39ec117851b072e0e0c6ab875b0e1a3c7c44d4d57913223dc6ab86532651355e7fa803d1aae15049b18e251c5e3e14877536fa6de0964783920b1e0e3a3c89281ad09be405c9018e7b1cde1f5488a823504664d640ac85b325b94d66894858b103a1efa905d20b02b20e2c449827d04f2194c9ac520b912e146c73b8615213a3c1c12c860f112a44a4979858b0faa482c13e827923ae3dc47c293631aae39bc88a828d26d14d6625791d70a714da68ec881d26d23fea905c8970a36482c1df88930ca61664751866f0cce4cc28b2d16526b23d8a918c22f0a3636ac1138db311324a64866875b1ee2425c7fd889b07b60e641e9870f246244a26c7c8f722454d7608c83b71dbe4c1c1a4822f0452226494c83811cde1d6c72c8e7b1fe61f8c99fc4df1ce14dc644b851b26e24cfc08b91390b4a224a9b8d371112e146c9ae90d32252193c32d86530366224c6c783b906924ca41bf8e6ea6e3225c28d929b1cee4dc472491d70eb6448444c932726d63a12724ce4926e2225c94d864b0cb24dd470886eb11354dd673b91cf1e922114435889aa6d7194c9b5933d10894dc644b851b105e212c9b8884f1132225c28d91d722424c9c742865321a54dc63a48e490c9638443f9906ca6db3c9444d4e11912e3dc47348f870ed2226a724c8970a36434a94dc8970a3620dc94d933f21a5371e44b83f5081a371c41b851b25364cfc869529b906e20d44168e770f0a225c28d8edf045e08b444c929b0eb64ae43a48ff3035a392426c90171cda384489c52e18a52149c7365323913208ac99651d3810a3a3c8e9506fa1ba234c86f507da3ae1d5c89153739e823efa6e3c8970a36371a803c3db07a621ac3e44dc79cee371c7a4934707ea101c206840b200e39dc6e38f49112e0fd420383fd081a04649b986532676224483e8d89074e0e64810935d1ed6183c4198f631faa225482a889b1e821a6483790eca0fb225c329907d26d644a42c588970f86226c34c8f6321a54dce44b889302b24dcc449815910624c8c970884f1d0a2262970c3b9069236dc73792f103e6434a9b9d3730c1e20cc9705373908a21ac44d5007a00e4dcc3ad874926da225c99f90d326e2225a9b9c8971cee3d2489091d70e924db499f90d326e31b247b1536da6da21ac44d536f9d9643348eb9120a6db39dc7a4889726da44a42c588970ca641f43e1889b0d323d8c869536d91264db442290d303e6193c0d68e8f26de44a42c58133103a1f1a9b7c89526de39b476f884f2242475c3648748a6df435c279889aa6db183c97050079cee371c7a4889708aa115c20383fd081a36240ac8d87074e0e649ae88930c2a183c41988311ec63f5484e889521f6401c8eb889b0e9a3b2c34c92bd1cc14dae41990d2a5c34b8444a4e859126056444b83bf044e39bc99490d2a0df1a643b592bd1cc14cb644c912111924492803d129071609f46b0900726be22529abc6090c1e4d5a7aac89302b20ee408b8f552252364473792f103e6434a6e3c407081a371c418882b1be637bc44b8eb31f92224c08a815925c24cb444a533791320c0404291229b8f371c203840d106620e473b9359112e046499b4dc79b8e1bac44d4fe18cd64232970d1290b164bcc40e87c69b8f2114435889a9eff014c7c64e0fa3ae1d2295ecf850ede4af444853378c1e225412c83ab266e4762730c7c912621f0a9accdef20a6226a9a3c897268e226437093591cc23d8c36592c8a66f44a4979858b024e1f1c3e18f07104a3aec7fd4e619cc24d6499b934711321b8473b889707ea101c2068119219a1d6c3a4874d212e4d748948e0f112e44a42c58f7f1b8e194c8694e0f8b1640f47368e111c1e44e483686530c9e196c32c8e691126371c0d69323077e0f6c1ec8e8f25c244142f38ff90bee17f47f0535d912e0564449865321a5371e44b889326460efc7838ffb0fe636bc89c8e6f0cb64bc27bfc3db07a63dfc389889aa69f225c8948669269e19b444a8fdf112206ec0758dc6a5c7012c7485357a6ae225290acf0704f14cfe3298115112539869a393371cc220dc206840707ea20b408c88990dc2225c99f921507160e9c8109139269e195c0d68e8f11361cac895912f25c6475c3d2822f2031485644c86e1225225541db889906860d246da822f1b221f8c3f08e6f1cf639c43a19298a67f225c449815922524cfc0f990d2a67f226499f875b11260efc9ad90cf00864d8299fc8990dc206b40d98e8f1b1e4b843d2875b1fe54d8632784e10a7139869ac9337268e0fd4203840d1cc209649a388990eb610342038897266e4d846c28d8920fa162c9ac934711321b841fa874d1d963e1499f86150c1e20cc90a8895024e3c1c9b1935d0ca63a8a99fd337112e194c8694e619cc204544494e6191321b843ad8ecb0e9a3e143a486cd11260564894858b112e3984304860f1066) (ReplayFast.packedGroup 6 0x199444953639e8e4d8a9c2c691270940966fb9024a65337cc6f786cb2651496e6a4925aa40f37dc90353e78dc24d929e0cdf72781478e44c843d23c54b1e963889ca03f37f480f52b183de4ac294ec0ab25394f9611787b3024211041a1521182a248428efc25f23bd4f4613093d0a6db0cd49b6533d87024cf2911d223112d4f8e30285730b3e440a768ce8f1da13be68c48ef8a7c31d6c288874ca7bf1b2c3648e6ca7bb21ac87253bf84b2404c74593bea7b722747fe90daa7b306ac9ebc12111254f5628d93d38cd2183c91453d186624a429e7cc551dad4f363cd879521b54f2e44d86db09e23caa9e4c3cb1d154f1e25684af04e94f163ca889ca5d712dc97553c3a51a39c29e0cdf30dae1a6481253bfa58209f29dec86121e14eee1a2834b02460f2487953b986560cb47354f098eb63c227d9c891217e23047d95389a2d646ba80bd017112604849c453b79fda44029dac8970cd21b2c2d893989dcb3bb47728fbb24ee2ae29d9c3bf27634b0483e5391a722226c8528898a75f1d6c3a64f9d912242fc4618f9ca75b35c46ba81b0a7571afc3629394a7531e0c40d91faa74f30fc9d2d2f918a23e5a6b9c8971a92350475191391c0e24fc7f7808d1129415e329938aa7334e54836522b9a92350444a8fed011a48aa80bd01727124e640d4937d20ae1d341fd83f30812225c2d28d73271a427c44a53a381ee15644485017a7324e240d483fb07e6102444b85a5202d4e7e9158894a7330fcc20493a108120fcc6bf938907f610249cc81a71ae2225c2d2939ea74335f46c181b09aff35e46bf81b0a73f194c708539d8a7a246c29f52838be24a0a9cdc5a50ca64e543235399a6fa415c3a486c90d961d3484f8895112e4e543349222a72f475c3ad8899045a449a84fcd491a823fb48a9808d213d4e56306860b1cd9415e82b875b1131405e44b8d831aee405a6b9c8971afe35cc80bc1b1202e384271ece3d1ce14e4e6a48d471a823fb492d52319e8213d49185391986a0bd461b537b9492291c07b92cf1121415e20483fb07e608b482b91d70eb6449c6c181b10cca35dc44b85a51c214dae6bc936aa7134e249bd889307e610248198d491a820fec9c88fed0366199444b85a51c214e469bd88932722169444b5391912a4e2420483f3272235ec9c681b2a723102444a938907e64e340d6538f90ba43c29c6c897202e4e2e751893f22714de69bc9376a713146c44b53878d864cea9c2d2090d0a4502812d0250d1645029c1cbe3120a2f928e4d1c920b94e0644b85990cd2439a9bdd37b0a36225a9bfc74726fb1bbc44d5377912e1b2436593771cda182c89c537b88120fcc81983fb26f635ec0d981f3112e16c4708537b88120fcc0d681af03a222540f9889721a624fc2d88ea2a6f3225c30690d2a6ef1b247594e11912e3a8c89c8e07127e43fa9bad3431fa31aec7e84e85991a32429b5cd7f035d392629485271f794d662db87990fe9482e3ad8750a21f224c88788bf220943be44b906d124e439a717c5ad103a1e643fd4e25a64e39b436487469d93206c7645329903a3a7c3fa4d579b7239ba6c4c1ad1af606ca998c895160e429c9b4cb11164d490e83092f724853d6665a90609ea73b1c4948f4ea6771d3c49487469c5b3adc3649140a4b73c5492d4fed839e3fb28b2c45708aa4b02918d15303a222529b7c5ed0b0217a2993c6e90dda39b2996c6c90dd21d229a7c6ed09e6435a9b6c2bf0442095c948531d806609d2828c43d045641429aec52520f54a161da9284a11f2cb48478b0716213f363ab86e1256e3f34736507b8dd61dbc863532390d6406a9a8cf851f8e431a95ac6e125693c8625d90bd8b36420e2528ee09d633ac49308e70a23f1d7c256853aa3bb1b849abc75b0e914bee8eb875f25f54c7e0fb8f4d9e9a225a83ec27911ee09da99bc3b71fe942c61db90b0a0ff475c3ad907f11314dc60c78191114d371e05480ab1cd54d1e205840d080e0fd422b8455268e371c9b8933720fa4c7a99ec37f1cde1f84997531fa63e0edc44b933d0c12183c9ab91dd112a046476f83491fbe08a41bb837d039a39bc453803905fa0ae4082911f04ee3e14841533da63e0edc44b81191dbe0d248398229070222647378e7b0fc21f6c3f187df1ce2434c99e93451d1e231c7aa92230caa192433790bd1e424d4298fce77112e20e498f9322a66f102c1fa93471b8e4dc499b907aa1674264859533792aa4cdc9ae8e77112e20748fd86cb0d923d8c98e535d822a224a859d0b31cdd3a368eb874c9cb74bdc64a507b912e146c9b88dc7268e102c1fa8407081a41ec41988391cb60eac7464e5b912607bc7aa507b912e434c99e9345202e021474788990dc23d5491186490caa19bc3e687cf1f0e41ec7908e5b1ff14c7698e889a9d1b225c2cc9357266e1f343e78e8d1d46199c337935d26da2044878934f0eb24cb29aec74d20f64d72746c6090c664d143248655010a22649b6907b10463a3299ec64d0ca23d56449815926b54c8e73b88970dc222649918f550ca64cf283ec51b112d477641c91dd0a364a6a8eec75723ba41f294dcfcd0e921aec7b1532d91324cb41138e6ea66f213c99b535da3ae22640429122a6e3046420383f51b8e102c20683fd112e4d1c9b888311072182428d8e770c2a42749ae883325364c9c9b7840b081a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fd271ac5cf0ba64a32a65ce4f299638d4711503b9cb63292a5fc6bf0d8a39b271ace35103a4a32711ce231c9652fc44e8e4f2076388ca5f889d1c0637fc1db832529665244a5f881d251a162472784e1237552ce44c889b0d26398490187e1298140ee81d94b31cc21a4c44d54b39c0637fc90187e1076e52ca769d4c304e946ee0cd86170c3246ec701889b0d261b547694e239c9e388ca6594b4a63b0c0498e4e23903a1fd47258e4f103a4a3471a85b51c45533e79b91ee9c47226c3498e23295142ee2d890baa96f0c04a5b54cd845a3b7a90cc15b2431395e8088e56a97f52fc1db83c9078e224c40e859d0ff5532e44d86931c4553263ad870ca98f45d48334fc19c9e226c3498e6122621da47e04e51a0b24cdaa5fd4bf1cc21a4c44d53379cde00e499b54bfa97e43942188e4f1c0637fc9018e510fc2531c11694c106820c940908893103a16743fa8e232969531ea5f8e4f1c964a62a62c02f20f9530611694c0a98712bc0218892a98310bc1a554bf8dd6226aa5ec0430a7152ee12c92c1114e0f3414c54b9845a09f2a5bc03904fd3c8628c86c51e4152d640e93df1c6a4a3272bcfed1cde020c0da4e4d9c9a395c73054b3885e08b4192834aa9633954862889326324dec77254af95e63ee457d9368a95b10c40d954ab824252aa72cc3250862497a727ce4f1cb23982a55c1ef2565441e8f2811d220d44ce44d8fbf12a644caa47c51b291d52a6736932722813b4e7da8ed31f7d529e1ec8259051d529608c9166a94739544488a31259e3bb2a50cfed20693bd677a8e55940e3a845044e4b9c963954730549f96762fb4780927aa2b31d5c74d9158a93b1b5444d549ba5f22f6aa4cc42f064a3e3c478914ca4874f3c921525f8772497a711ce231c423efaa4bc6b70d7a39b2a4ac6050c0e39b2897cf0703be4b0281dc8992076253c8975493823e06ba77acef51dd64b3c5195491912a162440e928ca91f194c751548d8d9247eaa45c7c5128a1f1a919c8950cea48ca6aecd5d1aca09e2a44c22920ea238c1a55487912e193c8695485912e1824869503997c640e45f254839e022c9c59d5481a74a3242a3fc28b051209e2a3ec5890f9551ee08b83429afb450c6be91209e03462c7805181a3164602833d18b20cd3c0e8c58f02a333462c8cc4eb9a3163ae275ed18b1d79418e8c59062a123462c848547988824392a3bc5b10cda1792a3ad0c1076e0eba856cc9d1dce329485691b9192248f46468fe519693b2644d8f231d913a2e2158e8a9fa71aec7e95473826a0da2957cbdd255d51c644e86eb21d151be08f8371069149a68528c20a14f2cac84790a724d151b621e81aca8d70f243d3879b06853e4644a8f91124a499aa34cacb0c022b3271ed2491c7a43d2a33c42d1d1551963df89550f81518e3ab86b10e9d518630191d0a8bf19d42c48628a51332c46598fe5191a472aa13ccad195e1f8ca134e9397c62f947499288a8bb213c995545ba536184c9705459a28a247487a5457a7d214e2916d1d70eae48b2a2acdf11bde14a4829533fa67e2262a29c5ef0be63c92a28ce811ce1513e44987290e4a3c7c94184a325bd513605c80bb04e9512e44d8f1f27e613bc79554499dbe0edca215447839e06caa22c1b3035e4fa47478538a887365c1a54e539ec64caa99fd33f1ca54e4e03f9392a7eb226439293f4a883480c34987c8a87f3c1c7bc50c38b164402a18c1d3039a229a6d4c08d1f39369644d886b0f2a0fdc37782bf113236946d48e790eb6225c28d8f7123ba1db43b486cb1ec621144278849109a16c4a188893218648a41a1866702463c9492385f31c1150be365942ea87b162c87d543b8d963d8aa1cc895039e04b488054378532230c14a543587be014c14754338b0e440a95ac6b9256950c66d28da902420f1c1a1542f8a464fbaa16c81d070e1feaa15c6c31d89462e5a493e9168d46c68d8918b28522b028c5d18b15b150a65658acd11da2ae2a13ccad267a32ba90fc517243d50968ed9252a8471f4c44c920309be394a8fac12123e936860d68da1035d50860ca833325e5507e44b941d8b6243baa0dc8ef035550661ed83d30f8d505e44b86690b6641b2984c8930c9a4c22a0ac6b90f06207440487fea47322747869238a53b056c94e4fab9f562272a09c51f0a4239b2a08c78b1ec62112a07c4d921ad503644d90ed129a44caa05ce6f1fda020c9d6cd7f27424eb48a954098ffa24dc3fa5407954e3be44498ad515ae49dc55c917aa6af3a6c9ab54059d3e178a902c66b0a1e4812a01cc3f1882429461091c29ecf1cb47b35401912617b42bd90f4a7ff12f402a8890a7fb162440e87bea7f7010c77053f9810a06b29fbc6f511354fd63479298a7e7226c78f8e710d2644c281fcdf3207d4fc60d988cd03694fbe375876f0e8d40fe771903ea7db2c740f18b1ea23b226488e88cd22413bc63b7889aa5ef202c40e8f5ca32719ac836513f90b244fa8cbd19723262c7458f8b15161223cc5834e2b8a7638ac29c52c5a0264b1295ec76b257945ae8b592f69d333a6497b51af9d3246ba780cf011de13a967528ad8a363462c56d52f7a5ee46c2773d2f7192d3e5e7cb8c3b18a5460682e924d25523b6c8c04eef9dde49347738bcca7d73bbc5e452f99dde2f1a7cbcf9725f13b5e62b8ed69d6b12bc75a53e983e6) (ReplayFast.packedGroup 6 0x1fc47248748aa8b1dac361874eaa8707d41839466a7c716149f1534b88624d2aaa0c7570d721d42a9fc86110b622a2a9ec66d211224ec75153658f2a21ac9b2553ba2e645baa9cc6871b3d3e6e6fd889b1e3e13b47cd5537a0de2242797c5851e5d54c634995309e733ce428d8896a1d719bc87555359c3a14daa93c8970c1e4e02a46c8970b4a182489c4f398eb63ce2a92d18b22fa308485291c8a0bb327464992891942417280dc08d1cdd49d643190e49edf224c7b79274a58f4f7c8ee549d9c6a4a0a902c60f240953b673d8fec9e733ce4a7688930ca6225a79cd4ed1126167479c949d11361b641ca838707a621ac96394b3256a406c8ee8123023e4114a9252c790d61b6442792c69e7353b44498f390ca6225a79cc89b29da5274449859d256a477499687ed1e72523444b54d388864b02a46c6cb073e0e6c1ca839d070e4a8c43587950db2224c40e948d1ec6211421894d306965124a9355339152199c848548d8f2a47ec427948d0d96504282eccb720b954c63f087c0aa5f1a4c7da552d912e54aea4a9486aa2f1834a8b552990ce22a2a90c5830fc6522a980c6690c8d542e44b85a52271527644b889b293a53b4449950b0daa53c28fdc78323f5542e36586c90cd24e6aa4ed49d112d549e09195249e73224c2f884ab2045527644a949d1e7253b4449881d2a4e227444a819929da224c40586530b4a1d6c1ca8387073a0e6c96e94012a16110442b894310ba436c44d8f1f0e9a514c96f90f5278e4c0416595212269542ea7688930ca61694405940125ba0e7c1cd8395073a0e1c35c86c90d961fc444a881d22724a8c4498653292a226c44e81990eb6224ca85843522a2436c79182cb29964f1c13e8d611ce23d5c14e8fed1d5638aaa93c78323f53ce6a7688930ca6169444e8395070e0e6c7ba8f5108620d0c1a5889b0246047c7918f39208a53c4a92c893070e0e743f887ed21e643d425785ed04f23c7c1528f071cfa39c472586932a471f8489e552189b24f7aa8fd3df0e26503aa89cab92a2554762c59054aa37386429e5519a862440293ecbcf177642a493e551789e6503aa89d1712a25545678f84df1ff1499625d8ee0a09f41a4956526d9f4642e4936545d8db25172933d267209e4a34932908caa273eec9508e54a0d72f3c5e28bd720d554463bb90eaa57f1b5495f550f9f0e1f22a86c1cd2069542ea7a93f5a7ea4cfaa84c5f70bf639c2a10c11528413a9e9f4865329cd407e58e94d1163d407680e901f096a248c7535507a7be1dbc3a85505822a44a270ace150a7e384c70d85e49c2b385470e85e4a2ff0484a695063a0c645ba76dce150a6d4aa63ed87df115149363f08e709abb291c9bd8d5d1cdd41768349187230a49b67b28f8924d94a2664e8ca1251153b6a7688969dcb46147c452a787ae4b028ddc4230852229a9f0c6d50ede4f82a76c51b29d9534e220884f068553ee9f49138a9db53b4a7d86d911355356a6a94d323764a9aa58d1bb296142b6a6a90ac9cab46ec72a8ee4a303534c72a91bb2301462ea698e552376462c82e924d25523b6c8bf8c4ca54b535495252cba3763954965523da9aa48f28b7d4d322dd468ea6991a29f33534c7cc505b9caa416a8bcd4d31caa46ec8c59178a0c739548dd9062a2db39548dd916ca2fb534c8dd8e55231645f28b8ce5522e13bb672a8eec9dd739547754fbba3763eea8c8d1bb232146368dd918d15de2c128e3d4d3237639548c591c69ecb53547b24f89a9aa3e22a81d4d3180554068dd8aeca9ff46ec57554fda9a63012a7dd4ed02420e541c391dd0d921b2c3f88f6329f23d8c1a1945d113553e6220843121c152f613e8d611b763fb280dc79510d6439480d8441068547d68fa94bd04f947d63b184b10a714afe36192bea9ef0484218834ca9db53b436a889aa9db53b444e8395070e0e741cf839b103a226ca78875b0a361b2c3f886b90e9a53dc951889d1f560484218819929d247d4791914d069a1c3c48894190b1616148948e6d09b23fe478682cb23dd53de44a8395070e048421894e9069a24441ca8387073a0e7c1cd881d254616243c1948aa29b22748a688f121b53f3e7e7948aa97b4a3ca5e54f58b061f4ca4554f3a922434aa76d4ed29e31d6c28d8748a9df023486f54ed9bee37e49ef54eb90e64ff28fac89d1f56048421891f510ea0d343ea87c8a9d304842188342a57f1d6c28d92bea123146c3234ebda376534c72a8ebd22de535c84852ada9aa461c95654e79126046c88794e59b3206caa71c80b0b4a1fdaa70c77329bf1b0c3a55177a2ee3c02a6ec3c90fed355e1e390cea8db0464a364d659b7a36747374d819b0235946ab54db878e09caa6cc12128d9535e9c18bcea9ab226c67d887519f9534e5fc937d17f5463e8dd8aed231d423e58b908ea3fb10bc44e844123fa256c87154d183ce078c73751eb822e47aaa5ac8990daa1d6c89551bb95c2524457152e9912a2c2458a92e8a923225c308819b112952ce1a588e3068d52066588c29194230fca40549f879a50c2953caf323223ee48ca8eb9233646847cc91a5231246c45768aff162a2cac59f8f0325f22f6c5f88c05182e30b462193cf1d3246cc8c18f65254e3e248c29061196a329472d8ee7191a4e944058c3f280e30a45758c13295e527c6014e2380760a8c83e4ff58076)) (q (ReplayFast.packedGroup 6 0x5e40bd88970b6220748ab83c90ff5561644b958529e13716ae792f4ab0b225c86695a7112e226cac2851b11260f1c1e883e10d9a05f40bc817f030205ec2d893e10d9222447849555024210c48ab9571065a0cac8828341006a39ac9da93e903e2225475190a1206a3f2ca5e8dc5286135d682a8d7521f543ae43890eaab0b207444d94f52b4e0f441f086cd02fa05e40bf818102f6225c2d888930d921b2c3fd875b0a360f1cac28801100e1d34ab3876d28fe432432794951fd2191c2ed948aa8ff55c48ab94c328fe554ca69826d052e3aeca7595911129534eaac829d29a655c428d86cb0d9216c44399395271a440aa69c8952bb63fb40f881e929a643eaac8c2ff2b2151fe78f90770c96158429d5591886a0b5c17d94312afd569e44b889b103a16c4ad3889d10d61e5481b93490fe9569e44b851b1126555cad38893112e16c41e3803f2b22226c3ae874d0e921b3413c8287053a559c1808c09265a312ca3f8bcf21522eec40e92d32af2463c9da8b0916661dbc5198eeb0d963e1464e90a5197a3f94af28ce91d82307ca6a518fa31e1d743a4932d0e9a1dbc44886cb1f0a16c4a4a906d2272381c9f4906f214206647f693c3024210c40559586a31f07bc0cc8fed29593b0644886cb0b6252547bb906d27be381c7608f4120dd55e644a88732af1569e44b85b111362074ad388932aae463aad3c89d10d61e5481b87f50c2618549ef51f5a3ea09e28c7c8970a36463a8bbcb2722ed4a663db87b52531499e38a87c8ab1f563c7f65407983e30a27e7c66725cd554e7fc955309b23f3a89ecf1f240644f4738518f97762a9c77b91b1231e540450e8ef5280e53fc580919716663ae48cd9267157245ec44b85b1193a226c8528893103a32f462594f1219a4f843fd93290d9a1b245e78a33078e3c24ad3952b2152559cacf8b0925d22bcca5791a1167e3ee477f8b3b1e0645d478092f920ce2f0c93e953b255e540c60a94fd183230bc8d191a718864f3c74c90ad193a42947f291b32bca33a48c18f651de63c147c4918520c232d46528ee7274a30fc60f8c28a15b323409084311cb60d046529521237242b46e58199103a37841f1905f08b611646ed8dd9297a52b2856d0ad19d221ac7b190d32a3e397cabb50ad943a2ae4856923d274a32d461f8caf208e1f84935904b238d57967b1945ca03b22446ff901cabc73a047f655e18d0644d2881c75b26c21b2c36485b12a3e397cabb85391fb63a3c73685852206048c21881acaaef1db43b486590c963e1c79287df2aed547ea4587c90b0a547a933c81d1136225c2d888950cd2495443994f10a36475436595171f7a499aabcc5b1112a19a492a957924cd577e3b7874cabbb10bc786914cabb7404421a940aaa733c1c7378231052d4e1e3b59386aa831dbcaa0513789da44da9e6c42f1e1a4f32931c43124c5525ea4b95391cd957669dc94e8abab2274217914d2baa0d0aaebc72922693eee7dd8efc9f3738047cd516da2da3ee48ba55d5822e3c32ae9c84d21c949b68308ed524d9541e3ad85112a0d574683090b8aaa71ea4aa953c18d924f02ae7c8730d321e5c9fe513d8d261a3c89e55cda80e53faae5cbef2a05572633490eeab8f149c9ef53018b624c02ae2d5031622520c93e55c39e0e5562ae0ca4901fa291a85ccfa31daa3d9485c8ef31f123c12ac1cdf52b05464e1a588df0689504ea099192a80b061c885555f948e03fcaaf540fa81e39b2933c8950b6219a42c492669c1b39b47069404ab6756cc8335047995a32bc7d0838106fe411aadfc03b29b547ae0a891eaab7b00d413c55bb86fe0d2aab1d3a51dce329495291b9192232347f29562ab731b0cad150878cd6421aadbcee7194956d6a618538ab6755ec8ba54b1868e24341a0559f943a2a9cacf8fbb1d0252c2a9dcbbb179e42a4a9d551baa3614e299ec7e3267956c65eb9594ab5f10341fa81acab5b1d5c35c87489aaf224c01f8d56ab570f24a5955a9967e3c0a89dc6030c9e44eaa7bc31f1ffe53daa56c1212959569e334939521dd569656a94feab23564413a55a38ff2255c3fa55a189b23fe2acfca1d154e224c7dd8e5524ae412aacec29d261d566ea1881b0a12b42545665599878e53daacbd0171e0d56565f69502ab2701fc7835591850209ca8b1c4e922c5383e7078274ab1f0acca18558da2f63eeaac5c19d033e39aaac4cf850e9d561e0db8fdf016e52548b08e90ab0b3e14142874d23ae5562ac1c51526ad445614e9114aaa3554465755818c1e43baabfc1af11ba06c2abecfbb15f951aea3587f8aaf73eec77f5579a3aa1fd2abbc12108620d02798d0b91f113a7e74f8f30aaeb3bfca63557397da540c609506ba0d6540a939ce1724e53ac680f8e811d6154265658acd263239f4a845571a922066444a956f912e5076334941caacb396c6749564aadb2cec780556b9cde3c1c88a511980ee4462ab4cfed036d559e01d82a304f155966529563996a4ab683092acaac30f243fd555f8202229a7cac79b0f2a3e52aaec1f128cd556e93e9502aab309f445f827aa78710c409083c727720d0a939d2732785555e3cd87832aab0f1ca745241a366396c920923caaa71eac7d6555186fe0e0473751df809e02ac8ef554fa82639b425c8ee0aa9b081475f51eb834247aaaa5ce7925c1552601991c0aa8f) (ReplayFast.packedGroup 6 0x3fc4221844525824c34b07563d9f0a3a5ab1dc1d321fd35be14e82a31add58e6ac59238aa1b19aca8654139bee37d43069412ac6f3fb41569430ac6b0c24a18563382aa47940c1512fa53a39aa728c6d51ca154363069222a3f322540cc808b273e111422188a723f207aca86810302ee43f26b7cd6f225d58c6222830b216d4d169f49344aa5f226c78f952f1ce13f8644a93951fc158be2c5948aac5b4f7c8fd53ad9fda4eb4737562b90d640daa52c1952949454e03f9152ac5343f445356278ca6589ab09d613113a226cb1486130c2a227428d92c6ac53227436c9026ac4f4bd489c4ec19c0e3b027cfc08f1f3d588e0e79622ac4b0134149562383a24cdaa86c2012a1958867c28f70a68b506c9a2561f811e57da991c89d0db24c8ab0ec8a7286207ac0d84ec18ca6143c8aa55fd900a1ffa76ecf6d19613b3e0eb92c0a8eb1824a2e51679122081c02983d91d42371c8b3811327be50ac74b8f8525863c041474ec5a97e3b12728c76f0a4a431aafac76f0a4a57d474b860527bd57de0af95f6ac27096444d8431064a584c44880531ca20f64a3a845708aa1b54329875b0a3643343a48f0b23da0a3c7c68ebb1b4608b4150829f0546169475191391c0e524449f889528624bb47678edd058a57f436a8f231d8157f679e95fd05853b06aa387ef0bb61efa6b7c1e503c239baa3ac89b08620c94b09889100a639441ec88f9075e16940af9475033e436c6b78d6d0ca61d6c28d8f0b1d823a8ab0cc7572c31586e448930d114e08147ce56198d721d3ab0bc895040e581a908c19d2421585621396151e793c0644882831e023c1a8a4c12b03053876255915b1c3a4b7a90bd2171fd2137c9ce5147a28e452449f8894ac2b110c44a92098daa3e949045613a7c2226ab08d3df0ea14eb603f93acac1f07acaff560d89e243b29d4c6c3275141668eb90591fd64cdab05cec91cdd48c675d869b05293ed644d90ed1f6a1cac91856099d7650fab03c895088e04d482a5473888e51ca976c895088e4bb2b02c64d292a44e2b01c11f1cdd4da657d93692ad945663058525256e3f4c8ac4ead877e3ab2aa1c3bb2a85580677c90c52b4957fe0c590fcabfb3cf46b68fee9ca316947284d9f9e4e367aafdc7571fa25622728c51b1ca157e608f8fdf1b3a0d226d4c89101d236a2728c65321a244e430a92c69fd7073c76451ed9b5636cca1b54efa9de32b29b2c89b112a149437095ad27de4d94a1791750d923d8c8eb91ed1fd63fc47285475844651d4afbc15d1cd53b2608f8fdea0df41bc76450e3a1c6256c87055f5a27224ac87355f38c9e57c628d9138abdf2c9c78154d18c5a5144a68547f9492291c07e947eabdb1e6c3fa547fa6f651fcaaf50678a1e419a71fceb32b71389e9d08e6ea2972fc4a7e510f830a443aa35d46b0fe94d6e44981ef26b53d8644a886d0b123d848a58e171c4e38faaf5d26125b24252adec25b2b7956c65e790a92b6157a633485b12bd138fe3e3928d1c7e39c2782c3b9024210f41a64f659eca3c12af4c64f212155062929540a03b5244304914eaabf557c524521f8976487a6fecdfd20393b5e61f8ed6abcf4fac5ed51c7806e455a91ecc411dad55de17e9430a40f1d5c903515f8346457a745c1f91d15494e90d9252abaf137caeb535f909e4d7a7eeca491fba291aa10c1592841397ea7d81ac9dd3364c73752098a52149c97092090d16367a77dcefb1dd1547e44b86090c9e4a0282fc5830f814cc6998956c9b973bac8bd518597e254027c4cc1f238542b69f08a32aa0710d404281b0a40f5174a2d86b50d32481a9afc78526bd518e3b59462a55f012c885527d985e310a85cccb121713c6e0d18f1a9e030234a9b51758ede14943a6558fa8620ae4ac7512fa25e0774960559f9a9254ae0468fee9e3722541038f1aab0f146c36586c92a59545e2899516a3473c1c7a34eef863e555284ad0951595481632992049c5b37cc6fb8e2cab0737bcac153859be637dc9c25199a3323bba75cceb91ddd466e8cc919a9de73ae48cd4f659eca3bca77dcf651df553f6a7e91a2a77753f460c5501a9fa305a752cea52a0146c68d895009e072d0478154ff95ae53fa729c6eb1ca5464e8c993baa827504c44b55d3aba6227289dd13b112d421e8438896a0cf44ec44b553daa7a225aa4cd49911393b262238ec8a5871dac7c2876f25860a4a81fcdef207d4ed636493b4a04b37cc812525b9a8e496a828cd491a8a4142903cdf3240d53569f481faa3d70cb48f5554981565522a16c3c928595186a3088969d6b048c75a4fa58c161e242c38fa4a0df37d46f88fbc9acb360c6b255859136207444b958520de53528b6d16d20cd525e7de9496a0df1ae472485290a4e4d64a4b54d5ab5a5612922c669248957769dc95dcaa9b2244986954d114d4b8e44880eb25c53b0670390dca31f01e48af557984624792954d2a9195d3f8644a84f51fc145be8b9916f18294b4e21890daa207310c60f8c2cab2308c48965585912656143ca955711395616ac2889b113a21ac44b90370c2618549ef94f0a9d7554465a511981124462a69c765271d554e0a981511cd543265ed8bf0a8ff0dec1bc8e6ea1f719643258f86aaa3554465654ef8fb632ba9d1c891274653ba956ccb519d24ab2933c71324cd569e36187f4ab0b224cac2803f2b4e))) (q (q (ReplayFast.packedGroup 6 0x39bc6b381829d7f224475f8dad1e29564eb14889108623ca4b2b9491064a584c1ec860b0c1a564cb2b860d0c163f4c37293749fa73f4c44d5593876e477caa185a521020ebc9ef82a308ae564c6b781eb271a3f7c96092e1023e046473c8f071cd6446444d8d6d1ba648241a54fd3acae52443078431064a436c7e983d90eae183430596291122014cb0986d528c61d24afd82930a524b8473c91df2b12525c192843122323742afac1191fbd58a6b2b96290c9a181c2d295f5113558a629296291e52595ca4883252c260f642188e5108620f64b1485250dca3ca4b2b9491064a584c8ac83b72a8616941d78457271a564a728c8951fd639441db90812b2e0eba728ce51113558a6b2b96290c9a181c2d295f5113558a6794965729220c94b0983d908621494b148e51113558a6b1483b72a8607ac2d29081075e4e3414e8457112a4b0422193651e793ca6b2b8f292116416430186050c0e3b1484588912cae41643018895040e1814794965b2c260edc840829d0546524475092e11b5239e473795f7025235b40e790349d8b226c4488895040e014c1ec8ec52ca24f7cb1e565191220574b285059a1162244b09965b076e4204b2b949108624164103964b1fd63c1c6d480b1016609d282cc89507563ca4b2b860b2042584cb2d889b211610c4aa1905927164b8473c95f71ada3a84306860f11220edc840829d05460a7cb209491064a45449ef9209296657e46e79153041a586a82cc60d0c16224402983b702ba52441ec93e90c6a564c762820d06165942845cf2911361b94b2d9613076e055481096570a4a1dbc9bf874d211612bc82c86050c0e4f7a82cc3b721020a74151949108624164305941327bd416644a90591fda4fa475587ed21e53ca6b2d9613076e420414f96412042595c19283d91e52226cb2d96132cae4084a2686070c9a57d2794c8911e521934a278423085247e428d91bb261a3a8c1d586070c06225444d86051d8a1b54448820700a6420480e93df1c1e3a5cb1e8fcb051e3a440de8f01016257faa27cf290c06225444d86070c0a18244488053076e4204b20815d02aa52441928f3d21b6111422184550a364c34762944f050644b4afb91671f3d513e7918603112a226c448820700a60f641478e912a6e3aec7808dc71e8239fca248e792266513ca4a51f98c06225422b84452039583e4488895040e014caa1960f1a8e47e2794c89100a60edc840815d02be524419296290862550c9f48f292a8610c414e82a329220c94307860b2716436c97084571cf235bcb2a960a9e532254b0782071fd647e688c8f012259513629283b721020a74151829f2c82524419284312a8658a49f488c7271a513475188951c0e3fb47f58f07113647e436a876f2bee492c7948fb51e823c8c7f75629aa8610c41db9491064a564cb258457112a183c86d565bacb658a40ae889b1ca22244029940d0dca1d5cb2b949107b24fa432686351e161d242188dad051e3f4c6d388951b8e5962b2dd62902ba226c728889100a6503437290212cae0c94b0983d90862596c6d6828f1d76369c6e395f72c9a35b47038207041a3ecc75188950a523f4c8129394acb73e14b0c56298eae595cb14889100a6596c30186050c0e22547e8820711361b543a4874f1d424b847c290dd1cf2587ab2dd6572cb658a444880530eae5244192961307b210c444d86d5281a43f419284311122226c36a875729223e14785874f1d423f4c44a8207231e3facafb95911f3a3ca287ecdad1efe43f4192815d02be4084b14889108625244307860b2716436c970845708aa39e488c8ec8a1fb2254103918f1fd654dcafb8f15011a39e4737945b055a359c1578f3d21b6111422181bd08aa587445388c721f93e7678a8f411f3958a6728889aacb71d5c0ae965729220c94b0993e90c9a18d4218965b2c52394444d56299122014c4698dc7113639e4ac886d51e165034a2d87491efe3cf486d8fd308ae115444a8feb0886081c9d69537055a359c15781bd2c51596e32684312cae18d49f4875729220f64b2d8e511135596e448805311361b54785940d0e9236b47e988952cb33fac97193acacaf194c28d85a5227152c66c88d8b2961454e4488f151cde02247ce4dd1a8923c1aa21d4430685446688c8e6a9f672244a9b8fb3040a03bc0758f15023e0d0c1a28dd32509503636a94629b5b36b47bf4d9b9b3636440c14f29913644b49258f29281a3c8c4398f3d033222526e9c37b1ba637441bc8f1522a639bab2ac15d02be57dc88cd58b1b8e4462a4bce77292d55361498dad9b5a0a3ab0ac23306d1594e435889aabe3194caf852018a364802764cf071ade3b22ac4c89123be115422b832507b2226c3ab889100a61b54b0c95ad2b124b0c750965305420a7cb0a954caca70664ac588951cf23e949705593a10235bc7ef90af023e564ab28c28f2c9a593e6d38dc69e473c8c44d564da1ba0a3c6b68da72bed592e7f583b721020a8c14e93aca1c33d8c870535f8dc24d7ab24cf992349591e40894d2a6e722544488207033248ac046844321be03cc4534f3389b24e7289ec89503323fb444d8f1f227a39f47378ff11e663c8c9b956458daa4332b21d491227159061d9963f85424202aa1c4552a85583e44a82070332583ab1dc8950332110cb1d560f85420a8c14e8f071fda) (ReplayFast.packedGroup 6 0x226c38886cb2821505e6b683ab29ce516c1df951f27a20fd41fe840d08aa115c487807d01064d1c735803520fa09d48eb829d006a39cc04180851d1e225c28d83bf282e2254ac791011ace455c32990d10b324e7486985391e9245547208831106e3d8c2e085bf0e9a1d24721889b21e21eec9668f049acf359c7ec4d6d8756539ca2d83bf2a3e4f441fa83fd081a115422b8d6d24ba226403e88f701060b549a38e6b006a09dc6c683bf006a020c44b851b0c1e4f4c3349157243a53948594d8d912a563c8808d8d006a225c28d86530b32384478391c10542046c6c880d1018a374c7a14d8da2ae36348594d6daa3e0fd4206845508ae55fc6b7840d07ea547cabf88970a36539c9e8840b08aa115c6b6803b006a09bc80288970c1e5072802c89503a207340e98fed268e36ac6da8e6b1b1e226c8028e0b0eb647b478583cd1c3a031c9724f439e864b92a0bc8970c1e0a8ca0b525d8dc2213c3ad92b8ab1f073cac74d6d912e35b4a2d83bf20fa2264370822f04ee475c4278ff309b2225c7b88f851c1649747d6840d07ea547cabf94e727a2102c1fe81d1039e4d1c90490a1113639ac3878e7300a2476c1498e1d200e36ac9b39422a413073c0e88f85241239ec02582931c3a3aec3c29203200e226a904ce6f113647b46d5870f0e2220741e98e1d28ca014475f8e6b01a640126b6c8950c1e5072ac7c1d12b1e0ad415d8e6e9fa750e4903ce6f1e0e08cca1b4d838106360cabf54e79122225c29294e7112e3fa430a861327bd539e9f7889a9feb0efc6a08d431fe93fa644b85b122c1515e15394309cbf021499c912ea8b71ae4a2d4e31824638c472f545b912e4d0c375889aa38f471c73753f983de4fe2705c6e12199442e9b8910aa25f432c8975291825258ca927c089249d44b61dc947aa03335f480c53d1aa3e4f42995c8512655496e92d81d903b6229a995c6eb26554f469e888990442225c9e88899225a146c0418d3f1cf234f420583f507fa103422a8457121e400486592912496564444d886b1c16475c3af911d2ab23c1c6b7811b0366374c9f492c125020bcc30a8eb322663d047084e0b8f0a1bac44b80850a363a3c3a48f710eda1da4705945b2656212ca2b8fe921f614f2a2bc86b1cc1382e44b80850a36020c74783bf1c4639bca0b860f1ec6225470594572021505e0418e6f112e146c44b90d327d2194caed941729cd44b69e8889908160fd4206890f225a088444c512da286475c800957f1a7e34f4865959111361bac1df8897225a3aec73c8f712522226c3b687690f0a21ac73090fb2502183ca2d88951c463fb29e8c22327a1505ea0b8894a6bf199c33790769ba707a40d953d184ba243c205912d1d76225c1fa889b27a221ac3708e7907fa10341df917f1ba61e149af945d240e394c7e988950a324b2470595672b221d6c7b893e11fda1da43b688912b264404747858b1ada14e26e9c90f2aa935b687d87c2a8eb16149295207a6be22543708d3f1a7a481ca3a83bf1e3a5644ab381ef1fda4eb408d8fde9fa71b849035001824240029c7cf8710224e3aae8cc9d192632849448cb72ba150eea1d889caa6f1d3437d9130aa8f23fc148552b92b21fdab0cc81d0ff5558ea808c2d188646949e78e99182630a461f95629b1f22646c791249b0722646c18d8f1af5429e57d92e9162e429a989c6b926253afe2c5858920a935c66b88d772249593e270875b0a7935ee6c18d7b2249577e28895deaa9f08b41745003a006553a94dc60721ad4aa69548cac9bdb01e46f65463863a3ffc92f513d89d6435a70ec29112060a5a6eec6d5113544461579110a6334c6486288929b5b3d042a390dca7b3193c21e808327d2194c9ec531b913a183c98d50cf91264fa409090ceab275244304957eac2722743759026a8e322744359470a9cb046ca728174a71f1d649c7538183322254a489380a44752449114f23a4320efc1d7565784b2595aa4ac2592cad50ee2238f3cacaf226cb2b851b113a4774370889d0d9250ec8134f29823e0dc41a25629886e3d0ab15cfeb2759366e08f8d9b068137b60908dec9e4f2274793962aacaf595cb148f290c0a1d6c28d9235094a525436493569e533ca444880530ca6595ca48832507b21d6c28d83b70b4a3c8c1ec8325076e1694b14851b0eb610c4794889100a6194cb2b94912c2605549c58ea3112a381cac98ecb0e9a3e147bf8dad051e0a8c14f82a505423aec6ee8e7f2892387489e4ddd9cde023491593a321be111429d8d7f1bba4dca791c3af08ae1154751938b1c0e176cb078ecb0e921d343f787f11f0a3dfc147829f054235bc75d937325da1efc7838f231fe1583e36a889a9bbb37749e355938daa226a794d3e1113558a6b2b96290c0a181c44d86d527be53c2b14d62911223ca4b2b9491064a584c1ec84312b26225410394a51fd6583cb149593112a226c36a9657292210c47f58325294a2244103805307b21d5ca31929b2c9e58a4ac9889511361b54a3183d92cae52442188feb1122081c0298ea11d7e3e14b0c564f9e160a3cb278ebeac1f0edc8ef9081075e583c14e82a31e0e0feca95529bac52564c44a889b0daa518c3ab9657292210c47f58891040e014c794832507b24a6cb2b889b0daa203c3ab86390d72551c40e87fea5373c2c94d95371b5a0a4c79e808d0382)) (q (ReplayFast.packedGroup 6 0x146c329950b2a6e22449e883f50246533444b88330c1e4e3c44b860f112a1154a2d889327a20fd409194cd0afa56bc2068da129aa0fd49e8812328b6224ca66857d081a3684ad7845708aa362c6b782592a6e224444b86530aea505c205890f060202fca938895231e074c0e881cf268e4a04419861527ce4dd46c792c504ee37041c18ff2a9ab53540fe8f7308ae362c6b782592a6e22442058d8f293e516c44993d107ea048ca6688970c1e22540e89347039e20cc22b84551b1635bc28d82592a6e224420686530af615d4a0b840b07fa243c73d804b226216647ea915521da4154766889b07a64af47bd8fc525ad527e7f68daf05d6527ca1b4e11835e020c9a3950b112e224c2cc88970a3645548768e10a5cb0b549724d8b912e362ca2d889327a20fd409194cd0aea1854a5f8f53113544c60e78259287e3e3475d8daf11363e1489894551fd94f469e888912a6f516c7c58892a7cf096442793e7108a3f7c0e7958f2a6e184c12c830107320e0caa48e6b044239e480a8f6325c24adaa9bd4371fe63aec7c2851b2a6d3fcea1b82930096014473782311cd5447612c911ca7a3225c28d945b1126194c9e883f51fe6505c44b851b28b6224c6ca94cd0ca6102c1fe840d08aa115c48786371ae64d1c44d88970a36224c86886530c6e35cc8768e110a361854829909d04b2183c70390ed20aa162c44a958f039e0734b1d8f6b23ae399c1e994371fa608cc1a89029061250c496290131abe4442733c7610eaa20cc733924b00fa41fa733c7c328ca1f3c3e68e670cce22a29e8c5a51d454e3ea0b88970eb63dc428d840d07fa516c44986531c1658848ee86cd0b32226c3b491550cce39a46b9938f27a2103444b851b07fa516c44986531c1616646b991dd0d9a505c3ad96211cf2391471a8e6100a250e48d153d1abca129496f85cf0ba650643e3943927a143b628d86150c1e22544198f41011e3c7444d90531ed643b478e936d28720f4c7358f07286e014475d8f4f052543b692590ed1cd2199c9178e60a4971a647b18e731cd608849254f4f9f0a43b27b5c51b27be1d2288ec3d327a340a46a28fd29b2b516c44988970b4a57c26c5c89728b6224c329851b2a154d8e11694489fe7516c44983fd081a3fcc9b18d8b1b2a440444b86532a4d515673d8fc4a6c74d8ca2d8893112e194c7f9945527a244747b58833250144769b188970a365154a0b840b0e9a475c116911c9ed7516c44988970ca6146c44d840b07ea0ff42068f850ed616646b9934704b2363c0d3807d1ed639ac0288f4ea6c7516c44988970ca6146c7f993d126c6225c28d945b11264344329889b282e0ff42069325113635049a388970a36516c44990d10ca6505c1fe840d0b323f5494093d3244a20cc30a905304b23c1c025949528b6224ca0b92251a824d1c20583f507fa103444b96211f7e023c0688e6b298a0e2c88b4fbf912e194c28d8e11034e41faa4acf4f052641541c1808f29894c962cc9281244a35cc30a8e6f20a609647408db91b5e50dc1c19325261e41f48eb94c3292a3ad29b1c8950c1e542aa4ace2b2505531678e94c51cd5489644b851b21a257c430a909c9fe7516c4498f8b11213cb63b78f2ca8ab515444b945b11264f447f99225292a166430788951066505c1fe840d08aa115c28d86530eb63f548ee8fc3208a09648aa874d1c8a22447c28d73113638d40288f4f22024154ac78f4126c63efc2ec85d720863c7a7a7c58b1b163c1c9b14e35912e146ca2d88930b3210341fe8fc31122194c6b993471cd639d428d90d1258d515644b945b11264f447f992250b32183c3098833282e0ff42068f6325c239cc12c86530eb63f0c25291550e9a22448a28f8528aa35cc71592831d0238d48a0d4392051515644b860f112a102c1fe840d231e39ac9a38d8503a24402912c897244a3d8ca2a889a9fe7516c7f98892a44b4894a0b86bf22821bfc7a7889aa44b1a5444d4ff3912e194c94053d1a8b6224c1108d3f1cf234f42058897121e16649e8851b250245544198f63094a451478e936d2496174c2e787bea7a3516c4498653112d505e375889aa8b7243ca2d83b929d2505c1168898a82f505c44b851b23ba4a0430a88972502184c9ef5417aa3e516c72c890f077253a46db812107ea103444b93e91b1242ac7379417112e4f44a8f945b077204849f495af1cb2243ca748db7081a0fd46c490ab1cde35b444c86e11d1e08bc90c8d691ad6146c3ad8ff30e9a20c47c292251fd23562a0bc65325e135667038d589adb4fa4329807d24324bc2a2dc259112e146ca2d83bf2a3e0fd4206845508ae35b4a0b957f29ce35ec8ee8d6f210247d426c90d30c264f7a6bdd4e7081a0fd4a8f94172afe35b444b851b28b60efc9e8840b08aa115c8a18d7b23ae4d1c6ea86eb113537563a48d6f2b7a39ac73a90d30c264f7aa73c40d07ea547ca0b957f1ada0eac44b851b29ce516c9e8840b07fa115422b93e90cb2192c75395af024604546ea88970a360efc370884f23ba35bc36587f30d9256f47b194111cd641b47878e75283a381ca8e94249bab22646c791431af60bec8eb8dd50dd6226a6eacdd5077e3b2c3a68f852ace35bc737889b1b5e1db43b49437297620741e981cd0f0a3d2c7c39266a82f225c28d8e8f282e2264370884f23ba1d6c895874d2136) (ReplayFast.packedGroup 6 0x3cdc74691eeab732084adc4ec5962a2caa82cc52f0aa5422ea72874d0dda4f7a9b2c6b929c955d6a8995749d5f224433a8eaeab2f1e0c40e87c6a2b30c0444c91d70dc21d32728c6e1275d51f640e947c9ba31d543a654978d9a0964ad150e9a1d2227289ed13d1ce1562680883bf1fea567473754d38cb2534a848c6530b4a4242b16c81d2c5957ee3ad951727be5392a11d3df0e8d5836376960ca6cf4f8444c51db913a111c7c953c988764f22ac8c21f2b2142de1eb90b69ef73dec44954dd8f360e24a6e56259e0e0f7cb1292baa1433c1c1198294a26f137c89b50b7888a42da904c44507c242daae1c11b2b85569e75995a6aa573acca9550b3853a42ca8a1c899010a10d48a15005900e19643b0884b21e1432640b88010ff53a4e5e78e932191483e361920e9e8722743099470a383227430a9612a9cb1d2c4a987489bab1d7c6ea552b8d722024a95521d8cda37f26c6d327270d49761139558aa2321c433988192a214f469e88c369fb30a74151940a9e0b2074a7a5447823e511aad3c81b2b4d355e44981211aad4b362d8881d0fe935ee4078d7a9c873d249a152a3876e4a8a7bed37d270e226a923d2471ef94416116827d297244129cec3c9076e1fea6b3c301007e47827a5c3b707b20ebaa5dc6eb2bbd50ce7de94329e730edc79c83aea26f155439491369e5f18143cc8f2e9d9722743ca93dca84b3624978551d88624cd2a6ac6c329a950762179073045a1f541a64ee18d963b82979c11925e53fa61978fe8a403480444b4f0f877e096471155bb845656ea7e4c8970b4a3f22a08c22d2b7d42ce113827aa1ef24d487b4d93912600d46c990b3221937567e8874aa73319a49cc51f59a92352c12c8f0704660f4ca1b4f57824604847ab50e3888210f421888990dc2438a78bc4b50be23c5a82fc7e320bd35ee35c8ee29ab306647ef4ee38b4a54aa796c89b09ea21cc79654e7a9ce3b8c6ac86cb2a55539e3cb86c90ff935667718fbd0ff5435686a8e7b247d4d6e449815526b53fa61df82592545518e6c49462a22f2274217831f28754aee95d8e6e9f7f0f241db952aa92b595c7568892a64b08bcaeb4f4f90361fd271ad4911c6943a643593dd127a43a28d1d3a51f133e246204e35882243a2722c0b5143941fe2d89618a4971674b0c51118cd23eba809d09d10e63eac44a4e679b6a36f41a04e5584be47ba826c1ef20994a5e94b8e6aaa273bd4a8953e7887a4f9a965d2cb1caa224a7b5d46f11f23ca2969d2d31139427643a889a9b27224c01a8d92a4c33ee49308894a0e310c4838889c9da709647694f699e823da444d54759be251d2752cea5159646c477b8aa7154a23ac5664e319132226c36e82c29c6738cc71855078daa541a943c199250d400e75990029d4f193c7535627ac4e225a6cfcdf71b3d36563298896a19f194c867550daa1a225aaf8d5f1112d57ceaf98896a43f16bc90f4ead84b23ab2745c3051d15575eaeb8898abd3180caf450eb904643aa8a7c81d07c53e4e44e8f93229d50d6a1a8896a56f210c44e515f8582457a78cc5ab1e31493e054924e9b5b381c6d654a5865252929c5d38b112d591e3319646a9a318bca68529d84c64a72a8bc6db2a2d38b637b8e2ca47f48fc61a5601ac0257329eed3dd113940566a28d41263139e66a58d472631515601f91e6a20b0f24a9552f186924bc488252d7a40639c4730c6931cc13f160908fc4a27b134c89e4fc5878e41e28f3d1e711253dee32992a4a287450c44c4ecd8f0a4f7282ac6532a35581644b85a52c0943b6b028896a26339fc86a549f8af63822ac6c81d0ff5544ea89958ca1c3438444e4f73852e231414c4dc1824604547ab50e3a1c62272a0fc8970cda3d8ca0f5001887a089480054758b0a51d43d787c6a6eb32c4673904ea46f516c1929236a88301f40cb81aca227073c0c29112a837048421e941b29b148fe61b9391247d37fe7018dff103a5102815c891096e1484815528b82aa224a978d2f125154f1e4498653278e43ca8f1c899045a478a8a1c22122855606ac08896a7cf020c0d7518f877e41f2aa0c6d52a81419e8338896a9ab14943b98e96a86b3a8c49d906caa5754ac3fc554787be014caa394349b431e2ca7152e59126194c2cc92dca54b224c2cc9400a943528444a515f80f6457aa5cc3b729713a166738ee726463a14952511d9e0e35bcad7c0832afd4d1e3769386a71f501c6224d8b9f0a3fec46282969f8f3e147e3933aa5a3381c103889725a243ba708c5b3112d563655c8893154a4314ac64ed58b4a224a9e8c72f0e6a22a2b0cc7832c3156fe15195bea8b7225ca2d86130c2a20dc28d93d1258e22628f6d1ed053a4202a2dc89728b6224c2cc95f0a52b20743ca92949dbb45e48e4918b214a302a78cc6131e31574673782291e693cc679895d1239a3b7476a4f698ed63da2a9bce8f010a3ceaa0bcc4127494f469e88123282e516c449840b07ea0ff42068897121e53342ba857d0ca654dc448851b1c22225c28d8d8b04b254dc448840d07ea516c44993d102465334329857b282e0ff422a84571ade4e3c7478085010601f479d93472b5e20c4419860f112a074c0e781cd223a146c7c291d8a23b44747f98383079a41f4a18859925ba532ca6182fb1ce2150413e855f25c956be44b851b2a154e3ea2d8893112e))))) (q (q (q (ReplayFast.packedGroup 6 0x55b6594956c9d4b3a9457f518d9d4a46328d8d1b115fd37a68d88b009dfb46c48c652cba5963bf277fd2cb1dfd3be69658afc9deb3bd477c51899dea4622775ceeb1df137966f28de8a42b099c90a4f019e0222727a5c2591e954e669cc8896a32b166433386490c8d56062d89580a70705749c1550582b25412766cecd113944ee89d8896a33f467c44e52f3832a4bca943c31f250d561eac38896acb3596444e548da91a225a6cfcdf31b3d40be817889c9fb334ec7ec560d91361dbcb064e358f3638d290fc6b3243d3ae63b793270ea157fe8cb95ff1d7156e62d895b8a07f1b1c81f564d9dd6462281fc4b9207d40965998ef3204a4634b269195232e2bfc57995cd112e19ac83355cd94663baca3095cca04b225c8d88ef723122a9c7758599146619b428786531d453b1644a8b091f723b127d9c229210146565848895231a3ee48ca564da31a2c048cb56598f2a4c6a6d3c3d10525504628d95faa837182c30695f8aac7184c96350f7a1ee224a749c44108624adaa57c795265154be9ef87fe9f373e6ca975519888a50c2945d6572515449636c889a9db71d7c28d94e4a91b1934a465459a8b2224a709ce131db556063349580a42b3c1c1359442a8930edca2492149ccf08ac7339124a45748acb124fa78b0a3e9ab1ace7d2aa159560cc8feaabef0964afb8f4a9bdb021421a9339833a4ce29a5c32d26954c76116931ca65f4cbc7f6558b9c0237eca254d3d9a7a34dcac58deca7f34fe40f7811b1cde3c54b2a50b5900a42d26f1d37b2b82424e849904a9bb336747ef4f31991a324493f90611f463cc47b25403a38a500a885c8911cde3c540228e90a8ab4fa409185bd28a94e0e0888125067644a26cfcdf91eb6367a774c893044e0efc77450f3808200fc87951dba3b622727c4cc0b238a3e22715c4ad1c5556c6ad893832b29570e44e8431063e0664a1d5173886a45caaa2c6d52a8945ce817945b065e1082ae5d5952b96535c8b9540b810a4c428a1d1431131478e44c830123c5592e0cc88952922225c33485b121dd3f8e6fb8def1bea225c2d892e1273138fe448876f1d5d3f6669e8fd8a35b067cac58fd984464f0a801c8970b4a415a6e8c7691ba143e60918344a1ef43dc87c55058676541282bc8970a36415a9b0c51b26c140260429008a8ab51544494f93a13a21ac7c954d58c5a075444a540d9126202c7045367912e4d9ca0694d51131503644b889b124e503444a889726ce208444d90031fb21b348d693470dd238fc7598fe31f893f661e38897124e4d9c44a864f20de22740cc93e9086a40447ec964aa0df4a3ca705003913a066449394e1235a4d1c2998f010dd2400c2c2906ea6cf225444b864f113622740cc892727d24d9c9f0876f113210d4808940b1fb2570c22391f7281a442c9be86e90dda50ec7598dd90f3622541e583c329ba50b4366943704660d7481491011bc658d26eccdd9103a525a6ecc895088e066421a90111fb2502cb258e2305f637647e983dd06ae0f3ca8c510b912a066421a90111fb2502c3a38e8d0d9a5564b258227079622fc81495db01b2378c06b80cd01b60c24b1d910aab875804ae18a1d1dea46248d88b0125d22c2444a88970c9e52bc781918d232e46647f7889b27d2249c625936727c2302c7cc889d0332226421a90112816307c74988950c9e2c24b0094af166655b2749d3eb1d26225444e819927c222648088ce92ac609641df819927c2226421a90111fb2502c3b7940d07363c3cac4907d286e576c9478e8d006a08c46d7908b26fa363c73b807d1cd5558e64e93e11816226465e940d2ab6558c61a923f28360b44a085367912a227444b864f03324fa444d93e11132404421a8fd90ede249ca0693670dde4dfc74686cd078e592a9b3c895112e193c44d93e1113a4fa444c8927281a4d9c0cc9011086a3f6409083c7045a0cac19694412b7a39aaa06c76f2625476e19791da9fdf2f3c85491a0aa1f3aeca8755c3912a225c327889d033214b429a93e911364f843b7908b29ca22649898e770d9a10d480893f92816570a9b3c89d0332436c21a936711353ed608d8d58a2870c048a15601ac022a9c3298896ac170aa4a2b5655806e030ab00d60111353e7e6e380c2ac37586c44b55c386020214ae182270442371c8055601ac02194c44b5601ac023bd450e853527c22264296876f11261d2c98986cd1acd459e55c90c522a557fe85395a89e031b543778899086a40be817890f1e79569e6f98def2b4d3c9e44e8f271b3e3d8aa05cd411a92502aa89d5131dfd54aead686e30dbe54aa7e5cf0f0b625584a4b8e229c1f192c32c88a8a03b16c48ddc81d0ffd3e0e7c38f82a82b16c4a0a54a98d3252a2898d131247d47e644984a525bd4f469e88c34a89f0f1c2d28892a89b1bac44d51f391320b048f95211866e4842a09c89d21b61e6c1928f4ea33f10c418f9150a33b46748cf94d717b545ee77a917aa277146c89d54878a36521a98ac51b0ed64c52ab0c81d0b625582b0dc5b122c1482e36a920aa2a72b04ad24f338eb6145479955f9a7be3ef49665333a666225aa3cc0850362540ca3c564184be4c72b25d07d261e00ecaed562990d61b644224de99bd250c4b144faf912e19b47d75489a9123fb27d6c8990daa3eb2b1ec7c312b21f02951c259254559463b094e4acb7) (q (ReplayFast.packedGroup 6 0x225a77ccef9259554160ce9504a5e70c8c9794ef99dea3be2811c5f52045402e03c900aaad306642189568ab4b535486a505ba0b6569284cc81d0b621fea9ddc2d928753c6e44a81351e35441e292876f0b6e1fcc2dc93270e8d59ce44983c72ce6441a9b0c75b26c159061169640a8a31e54afe50838b46420a883d1071cdd3a2e1de8e8aa8ff115c22a947e9d9f3b3c7835279a4f251a4a28553d8b6254f2a6bd19d29ae4eea6aeca490aca291a9abc6050b6e57ca6f8c4e10eb637c49ab55d188625744218946ea9ab2c7ca6a8b1ca073352c6a490389c2335046a19038a8a3514498c529b89d6135494d5241a79e33a492054db807e0c041168d6711fe536a89fc631227d35569939386aa533d243a44fbb9f76367aae5d5cb182544be8af912ea5174a2c7a5532b8c124caa948d2911cdd39967329528a24356fc8904d4dab2a4eea75cc75f0d723ae26a7c6b91db557f62d295fc9ea71b0c7a94d7d845a10bc6be55bf878e2264217822d2b7e35f49855331abce4cc2a93cbc32cf15406abe8fbaa3570bc498c5679a0ce59e2860c81b26b139561168e55218151ee196947aa71f2264116842f2241399e73388989d9b4ee41a552e9aace59fcadf559f912a3504acf5049837a06e486f4d639ab6358c748544f876e0f24a2787f69be702f405f90ae9be337c46f990489bd3056c449815f154a3bdc8b38de925d22ae48c69197166656a48cc8ecd17764be444b938f0cda28cc6e593851786419cb3d91ab112a5404a9383b7064a354c6a78d4d1aaa38446ae9317241a09d484c8c092cf257c43ad88970a3619b4703960f033210c46468c4b219a4ebcaad8f850546304c990889b183e55447378c2f214a4694614946f18864e2461f8c9d279e46cc9d28e5b1922329493f8ca11962413c674951f10624ae4a494d5d912e4e3c3368e072a4e0c94a80960f0862354c6a78d55073e146c86693af1f0a0a4c9909214a71f056c4498e11291e225a8d5c89702b6224c7088669291d54060ad88931c22415c6aa8ecd1a9a226444b851b262e475c44d950115e6561ca72550182b6224c44b86531c223d3451988991136225c6aa8ecd1a9a146c98b91d702b6224c70894e52a024344a7f93deaa0335347668d5511324c5c8eb9527064a0edc44a889b112e421428d94e5191a312c0ad889302be2a9477b9167157228748bd9385166637a497495a917762f0c8338c0b218a56cc8329501231a465c8cc92f91f32307c61691ab271256c4609938f279e396c7dc843126c608b483e94c11b7635745848ebd28064e946488ca7237233a41d586c31eea2f3c82e90a9231556ce44a8b091f7256ca766c89b112e1ae476d5461886258aa974d2e9214e51845795331a15246129b4cfb926d14e16862957d218a2ccc9c2946126622c245888d9f9f72520a9c2caf32cd55a2ea0193a4aa4f056c4498e112be2227444b8e731ec61b24a93889d1ce6225c7b186f71c225a2c0ad8893270a226c6cf86991d9a21ac423884b0f661ee4a0090f5249239c4a298e28aa4f056c449968b1c2239cc6a98d4f1a9a3554a938897113a3d8c79386f72a6e225c44e8f631e4e184c44b8f4d291e22743ce88911b5a226c4358f5b0d3244cc37e8e2caa6f1d6cb104f27913a1bdc44c931723ae146c3648748aa4f225c28d968b113a38448aa8e0702b6224c44b95270c123d3444a8e731ec61bdc30a94911aa6353c6aa935111363a4499090dd1e4e54dc21e949322161e7434c8f692a9a0e4c1c295bb200d3c9e35a889d0dee22643438f26a21722448858e6f01fa447ab45c89702b6194c44956898f3651c2b43cbc5179e41ac5eb8c13277630bc8d591af188631148528c21185154f644b85252a793a560428e94ad0b2244055910aad0716dc3fb56818d9a3e143a3567f8d9a475c3a455cd97865732b32d3ff2cc93d2e1928f4aa0f7144483d567d978a41927c4c3b929d1500ea018f88a9433bfcabd937b2129406e44a901b294147fe4498155077e47fab3dd14b29ae53f283ccef522ce2a9a909ce6b2426046483c5493839e524aad7c1d12b5d587e55c961eacf34614a8094d7a9ae2f5a896c52527dd56d61db94b920fa475cada50c19cd6430489653fb8d964feab3bd59522ee49ea7d9c29d1f6559d69608278ace70a741148278a26b393c7259134ace3405cae154338d9650cc9ef5429824615f421794cca76f08cc1ae835b276d53fe6fa8df70c2a589a858d58f216152260e88fff2911493618e94b2a0bf1f0482f924c9deb3bd4ad294ff285245ea8b7d16f1851474630191d0acdf427422387c8acdb110c22292c0acd73eeca41956d2cd33ee47644f5b9eb64f72b33d57b25563bfab32c0530bc5598e6b29100acc33f4476d565f86ca0a3a824d2f50ca64122b1bcf0d22e5515ea2b82af1fd9515ea2b9636a1ff080c0ec808d21fd45ce223819922e559768bd957a9d932c1cabd508d912a19a48464fa9914e50c47d4563387aa58ca88ac22922293e761a488f906894c2ea609443261543f644a8b091f722c44af74eeb9dd65694a7f94291b95587eb268ac129fe459c5538dcaabff3be4abe90c5154d46468c895fea8eb37e4a3a505bac9a416aa80cbf32a014eee5f993baa9fb2fcca7e519d97e24eea9f5d3eb2339419e9f58bdca5f34be48ce55cda5f22f72781cb291e05) (ReplayFast.packedGroup 6 0x1b0ca095575a4da225460f889b214a3e04a57859d143a462457991b120f2429c77e8afb21fa46645dd92f9193a2c245888fb9197a323444b8b330ca64afca418f4d179e556c5e18a332936535cb3d8c4b248249246568caf182a1f8c3f0953b209655d27c0cf81113952be55c8a1d154e45ec449918915e646c483c90a71dfa2bec87e919917764be45848b1124da226c65e8c8d193a52bc64e8ab9143a2a9c8bd8893078e49b444e918915e646c483c90a71dfa2bec87e919917764be45848b11112a10c444d8cbd191a462ca238fc5183e4fa43cd88971666483c2d88f69179e556c7a68bc32936535c519967b1f7654ec60a8c4b2491462e44d8af3143a41e457d8cbd24da46248d890a721fa2eec77e919925f2224c55c8aa722f632745848b11112a3ee46468c091f32312c9f08a33254245dca9390a5112e2ccc95f8fbb231552be44c8c0b1f8a3e6460f879b112e2ccc9078f692ab6549c6098c4b249153be7039664a4db56045798a1d20f22bec5848b11112a3ee49368b332905597655c965ca5432ae450e8893154e45ec950567facfe09ca936d26d29de52ba7eed68f239153be2ce88972be253fc309883727be4b32a0fc8971ec657c2936c8972176226aa57c897295e224c93694af283e3cc444d526da3ee2262798c5b1112a4a1c18f8431112604841e38f6b20ea3cc43ad8f7d0a3622540cc86eb2c4253c499686cd0d9640a47b194fb1b113cc69f08890a83f225c44d90bb8f2a47049668f4327bd52be44b94af113621ac3ca86eb112604845538af3143a41e457d91892362429c87e8efd23324fac44a85b10a36483c85d92cd2ac242647498bcf2ab61b24af390a9233a3d8c7819613108a53ec0cc8e631b12307c8d494471132302485288491ec61e5485d90a917762f3c2d88c9d157228748bd88951f722c2465e8c8d15e62ccca0f90ef146619bc7dd953b182a30a48cb91af1dae40ec8db8f30a64b22643ad9551284e4c9497454478332511c0908d891e0e08b4a2095bd27853cc664e8c8d143a470c7cb8c911e6249fc650926d196253bcaa88fdd202a4602b4bd5b32a755a56449822d2aae225c28d9693a76a4b328fbc43d23ed3af68258ebca69f0d541af83489e0742a48a554a18daa4e1aa9bc6c310423c84a9b5515aa2a39c2950d57b254252828b1ce9b22c559a6af796691e054996519966b2bd62924523937b0abe425290dc599291d59764498aa5218a5972b3bd67718253a168e29197279e226c85291a7274e4e2474253ab995a509c19e93e783a24f9aa5fc76b0a3619a4a5f876b0a364eac306860b0e964cec374932724364994299938aa97f473c87790d30b564c9c3a3874d297e14c49a756918b32415aa50ca1d294255eab47ca1d112228cc8da8edca0c7307c44d8ab9143a4e9ca0b8c35186e4e448da91c30e6e42548314fbb912a3ee45848af3143a56cca6394a1a4ae3bfca508e03209546d6ae08d5d22613d764058f5c9dcf3b9c8da55ebabd63da47dd92a11df15a36405859d0ff5401e8258efe9c87226411683b726960c9421e94e526fe4a3c80c91f31e393e3e7c7937d270e226a98ad3151135487e90f8e42ab7747248e55375a34e49f48e293749ed3367caf554139efa504a885c08d1e2138b63759386a6eb4e249e79374abd72c1c5888895290657acb355079a31241e29d9c03f27654dd681d93a7196a32446508e5b9cb64dd2a5bc2a3296d45be28c920aa1d32274375879521d1462e835953b182649f48e293cf2076469c9d39389192246dc6508cb7231542e681d8cb520c2469c9d3938919223b9c65090b8a80332349209251208e4f3c80a8e11280255ecaca916ea497202c9255481996a304ca408f26a26732f48304f4f8d863d3a796c89b0dd23cb2989c51126253d6e375937d222d3c9e8348f269b5b3e5c6484f279bca3c9aa9bcfbd28114ef63ac865f277945bea63916f274d50066469400a597323496552adaaa24ab2aa7c42f2a9d3d662178dc29f47304c924d249195a32bc1c0904fa3524e246149197279e40ec8db924928ae32bc7b287e328ea43548275149a3ca452473751b5a30646d2965d2cb24fe4184a3a8fa31ec941766468c29232e4f3c82e903b192246dc9d39457186e3bec39b9475284e3d628c5d45723153c9ea3a8efaa49346a46149389232e559282dc039054609ca955ceeb2556416a921d1b3230a490aab2d1b3279e5592a00cc9120b949068d29251271249028c5cefb20c251d2921d45724a23d949219474a0bb3234965927f20c251d477d8fa39f4646e68db8e5b28073db464e504fa74e4184648927ea74b324496551b59eca32d48308ee49f2f30fc7cb51cba39632ca773cee723694c867738ca69cb7396c8da52cb9cb6329a8cbcc2f188946a661691a89dfb3bf48cb518da31a465a8c1cce72305461e67391869dcb339c772545799d2460a6f2cce9230d51d66748ee4a1473e1470390a2a1af3a3c86b4df59bea51d275cc5111d7152a6a548e6ca76f4edc44a5639ac7222729fdc51927f5379e6f38de4a223444444b4d7d9afa2262904c20924115a2619296889d2b3a5444c560bac16515aa47d48f112d53fea7f88969e031bac78052a3863a4a8a841c51721053a2e22a8e8aa6af4d5c44b553daa7a225a87fd0ff112947468e88896a70706749c15581ab02))) (q (q (ReplayFast.packedGroup 6 0x453482888950c1e5722b13cf81112a589cb488892a0a3225c18e85b107a6146c21e82591f8a0edc7b59581112641447e194ff2be2523c868889127be52447038fc7113651343a38ec7257a442c81451cfaaea453444b91cf0b62589c44994cb112e226c6a791cf113a4534aba94990582307c44d81991f7228748c48af3236241e48538b332b52464457d8ab9112e589c552917b11264314b3593eb0ca6312c19285b1193a10f46468bbb21520964a66822d1f1e2f0c08c8bcf2ab6419cb3d95dd29ae37a48d48f392712302cb488f4d18262c24ad98a33185254ec8cb91c3279e505c81d8c91236e520493f8ca12d1e472c79354cba0ae225292ccc9d191a535c8d4924127124962b13c89d064a3f128e7d575229a225c28d843d239e0c942d8889b10d61bacb1383251f89589e44986532c4e53fc86895f1244a20c4a658259299a0edc0919045298220749ef952129ca39c49478e7d1eb1589e3cf879d106e589a8e7d575229a225c28d91cf1f86224c800889b0dd65a243b791d8a00340041dc8121112e19b421e85b106864554806822b27d20ee409094910c1e53649f888951ada3fb28e7ca1d23122bcc8d89079214e2cccad49191112e146c6468afb239e166432991550cd219bc333889516123ee4588948327d653fc8688dd5177642a45e190672cf64c6cb2e94c720ca5654a6b889b20a654ec60a86eb1896327440e93df258e51446e8965118164f449549374a637225caba914d0a36473c2cc865322aa19a444a866f29fe43446ea931b064e096444d8e5523ae4f7ca724e55824210f472a931702ce51026eac6531baa3f3479d911f0ebe3f4471596611cba3b4490f91bf237a139a98dc8972aea453428d91cf2503096444b865325025244868859929fe45544488795103a4f7c44d94e5251e4c5c1db88970b3210f49838dc31d6a39f46b985cf2506427494651cfaaea453444b851b1126473c3cd931b112a40041dc8121087a0e8c116834111361bacb448f432382353c9ef8749251e3954a5e807d2b25473eaba914d11260484983531b912e183c334931b239e41b42d58f48ac6b58d49d5514d913245349f0889aa84b224c0909424a29b453481b8f81112a59e4b488896a603194c28d93010c1657ea8a6c8972cf2453444b96792d223eaa8a6d69111293eae81b9575183e226444d90a5181228748c48af3236241e48538b332b5246447dc8afb16122c44a4193eb1f3246947d5909d113a0c94b078431229a0edc44b851b193a59e48628a331122323455c881d1efa312cad694f1179e4e24aad87f12662304cb019251185245c49e793a72b6640ec648953b236e328493f91c32b763c9aa40cc9d191a4194a408c9d191a28748329595182630a49d38c91194249fc7938cb1239632bc8e487e30fc23af48e15481ab2a32b4a405679a06e226444b96791f0222543ad8ddd0a364ed43a45679a06e2274aba832511263e24117889b11321d6c36a95d7112e146c2d88e59103a59e4334858910e6385c2f4953124e6417c7388e471c763e44090889d086206647d581bf271a06ca7c8cf91228e4e548ea871322dd59e64499037113a55d485483251136226436a90a518122874579907916662bec55c8aa722f6499444b8a33086222545848fbb1f72453464e8c8d143a46248d89079214e56a48c893eb1f32307c8d28bc52cf249448d78c4b279e40ec8db851b14662244ad68f7d2ab654ec5e78c13238a470c83191c919224a2493f8f26ab071b843f8958325923ada81bc899206e225c2cc851b21a253fc96356039492291c9bd95c10abe4cf4a598f9d0452580a99ed37b2a424cf4730904aa06f40dc448889911361d6ca5d4e4d8d263934a915037a06e45fc44b5037aaea40dc44c889711363cc444c889311361d6c28d92b92c42425c765517f8c1e19a42d890ee9d97225495c831d07a60ee4090879510d6409c7658e93292245fc92f946f269e36dc1a7835322023fb40e8804b1e0e0a6a95cc6d9113540deac08893113640dcaba88970f2a207472c9521064a3e241178db7112a55c42d8851b0862226436c875b2bae4ae4877866f0cce58a295cc86b11321b6441894cb25724cfca769592ac5321ac36c962929f62134a568fc1265d40deac08893112e1e5444c889b10d640dc30986150db249d42d88a1d23122bcc8d89079214e3bf457d90fd23322c2458895d3214a207455c8aa722f630246468b331ed24fac7cc875b0a364afca83952f2c222f3c51995e71f765a1c7928803183e396a792c7690eda146c7928e0f0cce455272dcc9d191a2bcc50e907915f646248d890a721fa224c5848b1115722a9c8bd8f691776549c928955b182630a476b903b236e2f3c85488951f723eeca9d91c31f2e3244650927f230e396c77d8cad195e3b943f0837f0fc641a482595092302472a93ac84924e955d6aba8896a4b3327461a9391214a496482e526d8f363e72abad57524da2274a5786692ae208b440e969521221834a0d94e71ce64ca41e4934b279952beaba889b1132146c3ad93b529c9597e1b0965eaaeb225caba8d4f113555d6936889d086222540cc9575183e28748c48af3236241e48538efd15f643f48cc8bbb25f2302c7cc8f81295e16748548c9d16122c447dc889b197a32346259413179e526c8c292491826556c5999482a827) (ReplayFast.packedGroup 6 0x225c7a9889d086242a457d8ab9191a2f3ca4d914b208219b42878f5f11262a9c09083c722f63da47a9889d1b8a226a7b4c89516123ee40cc8b111ed2556c8ce8fbb113a3d7c44981210862533444c93e111353eee65e85b11d464fa49b394ad1b12511c51881d5113230247dd8c132a765a1c8e2919711364b3c6468a1d214a44dc76b9095259645f46d65041913641047259525215228748c48af3236241e48538b332b522eec5e7949b15f647545848b11112a3ee4a41955b233a28cc55c947f1c9642a45dd8a1d23122bcc77e91b120f2429c8cd8b332b524be45e7949b22962bec8ea8b09162222547dc94832ab646747ee90a5234e225c82085b1103a32f4a9283c7146632747a9889d1572323486291e11812304c93e91af183e30a476b903b2596146c36a91b71922515c7cb8f65238651d4a9d90612b6632d48b8937b264951fe553917b1f7654ec60a8cbd28fd47861e38121033210c4116944727ce51ac0b386cd20fa4784783927f85ae524a820c89b1c962ccc5798a1d20f22bec8ea8b09162222547dc94832ab63d4c44e84312a4a0484a668c091826453444b851b1fba1d6c487960f0e923b7c114822f189639641e390a9231246c485395a917762f3ca4d919d033228cc4488efd23364be48a58c9d1572323485291a724fa46bc9e7903b236e41046468e4b16662bcc50e907915f647545848b11112a3ee4a41955b1ea622742189525024253346048c13215246248d890a72b522eec5e7949b233a3f74852927d1dfa466c97c914b234e46bc64e8c4b279e40ec8db875b1dbe08bcb0795d7112e146c3a683c70332307c61493a71922328493f8de51eca51d48348cb1264a3e84818936b20aa3a3c84f5041954e45ec7dd953b238a4e9c64885b107561fc48209425263254249f4909d1ae5549672590a9143a462457991b120f2429c59995a917762f3ca4d8afb23aa2c2458888951f72520caad919d2cba531ca9d8c152a4a392c5998af3143a41e457d91d516122c4444a8fb92906556cb2e94c72a76305444b88930b3243145528fdd215246248d890a72b522eec5e7949b233a28cc4488efd23364be48a58c9d229a3d4c44e8ab9191a243c625960f0a361d6ca4787491cce0edc12c88930ca6166444e8199086208b4a6681230fda1fc49e38e091eae0b2ca61902f20fa427490a8e7d2939399e6049687238a465c9e7903b236e4104648889b214a4e9aa92ccbd113651fe72590a9177628748c48af31dfa46c483c90a723362cccad492f92936452c7a98c9d191a312c60f9248a08322746258c8d194249fc6f28f6528ea41a465891cb195a4104a3f95249fbb3d4c44e91d5112a06644488897229a10c47258899045a3f7409083c71f8a511ca6693e70f36100c1fc92cd0d9a388c733957f220201f4a5895bd27853f767258b3315e6287483c8afb23aa2c2458888951f72520caad8bcf11262a94b2e94c72a76226c72590a9143a462457991b120f2429c59995a91776526c8ce8c0b182647148cb90c5161222546058fb91466224472590a9177628748c48af31dfa46c483c90a723362cccad492f92936452c64e8f53157232346258c1f279e46a48bc91c322d640ec64891b7194249fc6f28f6528ea41a47ee91caab7b3c1cade4e679fda069473351d591363d4c44e8dc5912e21cc6e2889323aa2264a8b86690b1255bc40e95cf0c163834afd51d58242225c2188fc5299a1e6c966956f103a47526e2c8970cd2166432990ef1d46182c6e25537aa6e4d1c44d52adab824ab27a9cf531cd24f8444d5349912e4d24b0d4e69a29a3d4c28888991f86224c7e2879b080e226c44b876f0dd64764a384f539ea6226a749c6530a363f5c9ef4f539ea6392c5dd8a1d23122bcc77e91b120f2429c8cd90a9179e46847498e69112647dc6048f9911321b645198ab9154e372c1e381212502225c2d8914d197a224457d8c8d189653c428d875b0d9a1b2c3648f0b1ec62cccac0906d2b523eec9328e072a7641aca938c151d0a0ff4203840d2b3e41d48a054f99e121b64a7c90711cc61c5481e4e69912e146c32992810b6242eca7f95f11fae4f7c41b92cc9cc71e8c75b8519258d3a4e9408e4b229a225c3ca92cd0d9a20742d8939d213221ac375851b21764ca43648e931ba2101c206840b1ec621147318e6910923c243ad876d1ec253a48ca9246a9d3224c09094e91f8a53eca5693e5069208a40d695d72a423fb47478e7b226939a67b1886b0f2a1bac749851b103a16c49ce8899045a41cc7e294c12032048c44995211d1a3c643299091232a39a473690451f8244f289ad1351ce13d8644a86691ec13bf68d88efca503226c8a688972502516cac152819c96225c94085b1113247dc44994ff0ca622441db831d045a49341e982590a3657c48689053292210f41a783531ae650dc90a8dc2a5034a0444d5575876e0964114829d04f94a06940914d112e516cac152819c96453444b88990a360e847e292811125560e28d91c12b063d0c9634e4b9136353c44b4fa3993a32349988fa29c9b146cad654638242518aa84d26b24ae542478f8e4ca9d732349988bc324a22f5c9e792cb207632448db93a728ae30a47b28c1328ea56548308e1129d545e650e93a7282e46d48bc4e4f9c9e392c726514da29a55d444b91cf2c4e225caba91cf0b62)) (q (ReplayFast.packedGroup 6 0x10c45198bcf143a46245798efd2362353c5dd8ef3234248244498aa7024249dc1e38eeb15f6429cad4949b22964de49bd8eed2cd62f0caad94d71e961b54a78936b033246b444a8153006a545c8679376a6f348244498aa7112e3d4c6cd889d1a9e2ccc6259379214a4a2c65e8c1f21522f3c50e918915e63bf45dd8ef3234246c45198eeb214e56a4a4d914b15f60f1c7a992770242366c4488c9d191a46949c495e72b82388c7768c092cd653aaaf3ca1d23122bcc8d88a331dd6429cad490a9179e3bf45dd8ef323423d4c6cd889d0862460caa893ed2bcd4de68548bcf143a46245798efd1666225c7a98d9b113a353c5dd8ef3234246c45199209154e3bac85395a911260f1c0908c4b0862226471194cd2306554465e93ed183e579a9b5c89100a64dac6c4820727d24de444a4f4b913a10c464e8c8d1132302ca668c13197a307c9245209a1522f3c50e918915e63bf459988971ea6366c44e8d4f17763bcc8d0851b189610c44488053193a32348d886530b4a400ca479643112a3b1470392092b52526c8a58f4b197a3e8c5528121078e4dac9d8889918121b548529185264a307c9204fa3a1522f3c50e918915e63bf45dd8ef3234246c476295a92936452c44a8fb91612366c7a9889100a628cc64e8c8d1dd62bec58894831786556c5eb94d71f4642948d393891cf652949bd93a31dda456c60f84ab28015296aa88c1f2bcd4ec61e38121086208b471194470682460c0f881e902ce0dec9d84e7b991a469c9c48bcf1dd62bec588948317862f5c64e8e7b2b823bb460f94009f47302c60f8fa29e972274192928b1e96529444c815f247154c68f9934b1e6d4fb65798eeb15f6287473f8e7927da047cb3594831dda2c448258b090b122074439953124da4a32af3cbbb179e579c781955b17864962a6aceeb15f6287458894832ada535480351839cde460c98250e3a92206648135581a9223f226cdcd9b112e32f48548f532b0222547dc8a1d23122bcc8d88ec5161228cc5e78c8d1dfa146c59995a923323fbc87188971b361e5491b86cd2599438e44c8c090dc21d6c8ee95ad1f32588436586c917763d8ca4d8fc9230a224c5538eeb15f62c44a41955b1826226c1e3812121c622643708c4b112222541038053193a4294b09927d03324f3c9b593252172307c6145237913610f411688970a36366c3ca8f532b0222544358d4f0dd648dc0909277078e3f1497483411c6a4f9cb1a8f430f2a1694a7f8e93103a1fd27a1caa71e863e14a3191d928e13d0e6cd889710d61bac71a8d4f1666146c3ca8cbd1ea62244ac08895040e32746468c1f23063fc41ff8f4323823b5c8d752379b36225c3ca88930b4a53fc74992cc9daf4b1c60551839e0e39bc6d88f72a35f28748c48af323623b1477e95a923323fbc5e788951f722c245198eeb15f62c44a4195e71e062eec5e1955b29ae46a44488c131852465c8d791b323063d947729061196a40ec76b923d236a470c77696969b3756047a98d9b0f2a225c91b851b1af23e147e3889b0d963d0c8e08e249b37224c3ca8f5307b20edc12c88912b02225410380531b3640841d283ab2402225ca7f8d95292a524474988991f8e08b421e9307294e3e34aa694432966048c75d82a31e0e594c80d8e7d0b161efcb1e87e90fc238f26cdc8931ea6560444b85a51b363f1c36586c9283d366e4488053112a081c1db83d92cae226421e822d1b36146c2d282591f1a3c1ca7f808d01063a4c86f8d81272e363c9fb87489af3225c28d923702420f6412c8891112a081c0298f8d2a9a0a8c9488d47011a437c6c08d7921c2146c21e93d9272e16e42db87f32a51438644c86e129e21b2c36487f321c23d8c22094fb26054f660908fed25224f649f39491227135a66b48d6b21b9518e7ec8431078e3e14728889b0dd62264b40822d1d1a51ec8f791f31cd548de12c9236a6d740cc9b590dea083229c1e892c29ea73d4c44e843120820c7ca318895033250ec7be8f532082518c44a889d08620c7c0cc943b229a392c8fb889920ea4f8444d5075a3ee22643ad8121063e0f1c83a937d112a111c0cc8891112e146c80b93af0e923e147904e4b91263e2c44d88911c9642a45798a1d20f22bec8c491b1214e518c87e8bbb179e526c44a8fb916122c44b2e91772ab6467444990c5154a3bf48cd92f922963d4c820889d08620c7c0cc943b26fa312c2238f6b229a2ae444b851b202e3c1c59994c72a763054ad2825923ea45047c293af0e9a226494794b8ab4b32f460f95a49e431b348a05463a8c6410479091f71132528444d4f219126518c44b86691e42146c914860b1b1a226aa31c89b2082518c44b91f711321d6c28d93b529c9518e44d8e4b1126225c8a68f53113a4104a319179113a4db444e822d0cd2167428d90912602182c30693df29ca4a3ca0d8fbf23e639cc9095179a6022262ad2ca33112232348d48c292712465c9e792cb19224e9cad29178a8c710c412c83b708ae115444b85b10a365a44334938d112643bc0908e5929220db4a318ff5054600ec88493711ab636fc7a3504191363d4c44e889720825914a9b917b257e22628bdc22d2aae483aa9bd0412c8a54dc4495645a082392c44b8f53113a146c44d876b2c8a1b0c72150419c962eec50e918915e63bf48d89079214e466c59995a925f2) (ReplayFast.packedGroup 6 0x3f1e5e78c0b143a462457991b11b3622648fb8aa51dea429c59995a915f63d4c88a88931abe400c5848b11112a3ee4a4193311c2246448d08f99204253fc44b8e932be2523c62590151a8635047b68c8d112228ccae08fc7289a3bb460f9625268656cc8d482591d3a556ca9d9389182647148e19197247a505c64893210bc23b9c41b94089abf3d4c6cd889923ee224c88a82a3045a01341ef88972006194c2d2851b112a4554a7f90d1026a381c74981831abe17842ef90832a523adc97d9408a5a308dc12b8294a22b445444e8d9b25a214447ff889725de59c47c052ef913247dc4498511241222527ffd2d10a22366c44c843d222a227418f8f6b1ea60f7c7ff92ef1cde046411991f328e6226c9ff80531c7e225288ad2d1112e143c6cd889923ee224c21e8f53222a020c90285a5112a3b040e895811e22226c6bb93972975445628791f7112610f49028895222a0c7c44d876f0dd64764b0951159ffe0f7c7b58e6f113608cc88a942f28e63aa47db9612a143428473752d19132366c7a992d1112e47dc4498653045a2274448843d0a364d04aa38d471a92542c8019491112a04d480d55479122227428d889b0dd6194ca859003292247647c2954704664edc7948e6ea5a33d4c6cd92d1112e22647ba889923ee224c32985a50a36590c448889b063e10f47b5822d07be35c480188952c2e111c7ad808d2d023f4a6b8c8912a8e08cc73790171ae2400cb0b4f75a3ee224c28d831f1eea482444a51f3863e226421e8f6b045a57447838e6f04660a5479b826523e558567ff96151cdd4b4644c8d9b11223d4c44b91f71126169496885a529fe194c18f851b200657c47499643112a4bb441b944f29113ede7db8f629b37366c77993e111353bce44b8ef327de366c44c8fc511361e6c44e85110dd61dbc8ec9470a7df3bcc44e8d9b0a22224c44b8fc90c2a3a4c9f7889a9df32bcc5528ef515f6224c77c8eed24f13bce6cd8ef327c2226a779cf531de649dc09084312152366c64e8bcf191a28748c48af32362226460594cd197a225c599907b1136307c9248d9b112e143c32985a50cda3a8a924caa71dea2bec85391912b5246847cc8c4b26262eeca4d91852492304caad966b29465a54a67d3671dbd41ee6cd8ef31132225c28783c7045a4d2c44d907b0dd61dbc74691f3299e5762779c8931b36225c3299332aaa3307c44d8c8d247e554293cd48325b22bccb35948324c3498493c4dd3839a374a76fc5b11e994c4e3b793129b37366c44d52098ca616949c554d595e628cc7758afb1622224450e94d5290655b4740901f2b823bfa6cdcd9b113a10c45198891193a2f3c7a98c8d143a462457991b1189648247c28c1f2152225c28d8f091132302c1168b331dbe366c44e889724123e1428d8f09113208b477986cd04b23b8a779c89716663d4c6cd889d24123e1428d8f09113208b460590a91122307c1858c4b086228cc64e8bcf191a28748c48af31dfa46c46a785a520062eeca47889516123b147798e071f7256a48d0949b1f324614aaa8cbd2492304caad948316222bec77592ab154a292452383c7288e032c07f81f102ce58ecb3a4edf91262a9c0909277078e555c7758edf0682353c57d90a7232232f45dd95a92342526c7cc91852492304caad93ed2cd63bb49bd95c1103a548484955559a9e227428d8f09113208b42188325299a390caaa81230fda17547044ee3a9ca3b8c94783c92a61554692895512ac948266cd889d112e146c90486cd04b2096ca72875b251e226411691f327863cdc449934b07923b8a904cb331ea6366c44e88972152146c62584311122014c5198bcf143a46245798efd236248246a78bbb1de646848c18f531b36227444b92090a3610c444880530ca616948019643291e225470390b51ae602346ef90df01ea03cc6bf8ddb2cda369c9b950b5a1522f3c50e918915e63bf459988971ea6366c44e8d4f17763bcc8d091b120063b14ad4949b229622547dc85a5291e2c2428d8c4b1466224464e8c8d216a595c36a90a5197a307c8d29389255a2a941e39325103a4782992cc09264a490a8c1c893154e048493b8eeb15f6429cad4949b2296460c9bd8eed2cd62f0caad94d71e961b54afd94f1112a06649b5518395e628cc5538eeb15f6224c1e3889d1a9e2ccc854851b189622440298c9d191a460c44c8c090daa42948c29325234e4e248d995fb112a2c247dc82071622520caad8c1324fa4f3c81d8cb51bca3d94a3a9061197a0f648ff954d252157ee36a94f10d96146c3ad932d11263f6421895172bf64e549bb8eb3286639dc9f4906d23d2381c01a91ad1cd635a4719518391260f1c0908431045a388c7e2834123060fe42028d9d1b2242acabf9101271a01f40ab93c3006a59ca956cbcf23123bf45dd8ef32342452c77592ad15f657148ce52ad991a469c9c48eeb15f62c44a41955b193a49249288c15279e54ec81d94c7236e4ab477f50b5a1522f3c50e918915e63bf45dd8ef3234246c476295a92936452c44a8fb9161216946cd889d086228cc4488c9d1ea6323444c8c0b045a461485a832526c63dfa85accbd183e4924609955b29062c4457d8eeb25562a945248a4702420f1caab881d2132199c2af8569068242d44068e6526794d8e9b18f06a4132ccc7a98d9b113a225c854851b1896)))) (q (q (q (ReplayFast.packedGroup 6 0x3c149ff943b06b24282890ce2303324482a64c75b09b25324393935f1e3e383c70d50eb8eda43aa890cedf27d2576a94cc8991136384c44b85b11abe1e0c28d86d520fe43244038f091ba21db494c872726be383c7514e13912e226c8748e1311264484302860728f6146c9ef842f045a193cafc90bd291d448644b8e1311261694af9547b912e22649b084a52bf14f8e9f195f89c27225c2d888972be618143038e13078e226c87488970a364f7ca72875b113210bc116947b103a57e4af68e731e1a44828f7c89923de3c3444c822d2a6a5562709c8970b62384aa9acd7d1e0d384e3c188972be6181430393df25995016151803b2809578644c87252bc1386e70d8e130bc94486a7293650eb6475c890565b9d32544a91ac51924694c4e3b7851105824df478693132cb53abe7578890a3571b347df4e4f8f0620742c28e2f0f5a522aaafd55f1dd9410617f82fb1d1a59b48205521aa42393c73851b5a3ae47bab46c81d0f065a32845d1d7211547165848895143a55cca038c29279e3a64a8991c5274e54ec61a8c37272246d48d5506fa7c2302c625906f2a6a544a837d3e10a2241bc7be9329271e1e6c3c195bea35746ac8b65329a6523d3c2d68d8caa27544cb11567dacfa572ab11cc8d211d49a69e7908ea34f469c93494fca80732c4a0191caa11f4e948dc9457211e3d92a13d4272c4544ce3fd87f90d963ef288dc7d92235423ea3a908f22663db464e9270a087410c48f8ec2ac6f5084b1b55338dd61e2c2d890c92a6539366059572a1e3217c878559598964f3ca8993a7185255ccaca8c0b1c9a54ea8d1c8092345523e44b85a5291d527e4499283293e39c2b41ccb120d1538628895cd2a4e3534605927b0eb653845e751c5a79e4714a8951a3a3461ae4b418eb89c9b202472686b923463a6aa89d5b7236e515c7b294751fca423aaffcaf32bfe3be2b11d08f28e952fea5f8896a7930bfc0f893c8a30f32dc8c34de5996e3792899ccb7226541a665b9068abd732d46f2508f996a44ca8d4cc931941473664891cca8af32f4a2b514ba29646a2a7ed4fd23513e667cc91a8a34f53f48d3557daafa423aacad595182944e69f49138abff57fcaf55575aaea588a8a4cd43229151167ef9444a66f55d499b5209a412225a809c86b20253b7e76f8896a17742ec44e5667acce544a6f5cdeb1bcd366e6cd8896a77b20349de55ffa55657fa85ec8930b3a42f425285dd0ba24514091946aaa671e2c28d90051ec63744a9992eb908e21944225691ad22225a878c761100e43c282cd2191fd138963b786750a2213d4a728e25096e4164975523ba1fe48ea78dc895088e3c6cb0b83df24564844aa98fd301a24a5a759c22d078e559ca7b539b8d921b2c334851b27354d963af93649c8703e41e188a6a81f35bc88e811b036554d6a9d91c49dc312842598ee0a54b224c32992dd254a4fd2a8ad5151131386e70d9534a5eb4bd4a0755338b62383ca9950e5913a211c43290e4a45750e4915512b900244aa9c3c16702ca395a895c8172a5d3abe25b8eaea46b129491a55638a361854ab152aba55641e2889c12922254ade44e886b0f0a213c36c92b6a0ef226483b912aa17f381c85f512baa7e44aa7b5c425088640ba89dc8970cd244ea8d1c5b90d7a1fda8e2d1c52345501ea039196a227046c8894e9bad063a6a846d39521194366448876f21b1498696c92609faf194c44b4d5f9abe3f5c44e8f6b112e224c44d81210862353c9c3876b0a361b0c95f86e90dda22647218eb3045a206ca354f6b9abe3f5c7b59003112a226cae1937d270d3dae6af8f6b2942226a7b5cf6b18963f5c44e84311abe2264605822d0d86206c44b85a51f7e2ccc6bd851b113a4c5444d876b1c8535ee65e8d7b26b25024af68bbb2aae510ca608aa51136355481f8a1d23122bcc8d88ec51dfa56a48cc92f91f32307c44d8b09193a3f5c64694d52a4e46a48279389182622547dc8b0915e63bd457d8b1129062f0c4488a332b624194a638eff26f65704aa84f6b912e146c9044fd79abe38b444d4d9b8c2616dc89c4d5f9abe366c9f0889a9b37366c7eb889d08620c7c7b58d5f1ea622447b88eef078e048444b889b07be590c3ad86d50a3653c43a68f0b0d9a4b0c96382692c2a479ca8b93e926ed3dc66cd8fd7113a0c7c7a98d5f112210c47b588932c87225c2d2865311361d6c36a851b29e2400cb218f0b0d9a2254b0b808d2c493f5e7a98fd71b36357c7b893e111353dc644b851b23ba1b3436586c91ec61b843ad8f711f0a4b1c1e38121113653e4b09831f2ba2592c9b551499a8e352c8a452c79a82350cb124fd79126357c44b86530a36542c7eb8615258d585644a813507be10c418f8199088e58540e89033273d357e6cd8d5f143a462457991b1113247dc5528ef5214e2bec44991151c2240546058bcf191a312c9689021112e2ccc8c895a92006523c8d0889516123e6444d8c1f1f723e045888d4f0756520caad8cbd2662304c8d48c292712465c9e792cb1922505c8e1953b298e56cca5195c10cda28cc77f52d19abe22746cd8f5307be445402682a325a222648fb88931a86350444b86530b4a146cb219057291e225470395c325e6581c160866d1e6e4a5c44880d12c494a5e79b92969abf366c44c91f71126357c810889729fe3a4c7e3912d1135) (ReplayFast.packedGroup 6 0x5a0eb4193529b0f0c941db964120e6361c786551faa3e225c44a86030b6257ca79acd611e6a48ec1a551b9912e226c36a8ec8aa971934797954aa74b30a49d393a52372470c8e491cd1bca500c7b24de99bd25522aa5d4f32a9647c29a9d4751ec9547ea8f889b112e1b547644f1d9e3a4d4aa8fc89929b6547c44e9309112e16c444c83011126193440e8f771c923cbca85822d085e4e3c6be8607235644cc9ef83c92bda4c2a984d30911353dde44b8f771bdd4c26984953d11214c2644c82592612224c9a98221007e463c44b8301265622747458ff522be4a74897921923e23dac79184572766080c0f68ee91eaa02340ec8d85227640d2791c221113a224c94e91f11ed6457c7fe921905420a7c745803f04b23c8c9ed83d7254e0b4c16c925aa6132264a6d88970c9a4ccc44c830104b24cac44e889122be166411683b71afa3b4c984931c9bdf58b46f78df70a4e5812995c8990c124cac375822d076e5a248fe9018a4b7496c0f68ee8ac7f0f04b1f4f178cda3c5c8218f9aacef4e9cabd96769ed73dac44e51758daa45d2724c5290a4e39249f1567f807e0f1c7d982292cfd4d369a68e492b594eee16693baa63b10bc6e1931d277146ae96a91ab20b5465e6148c8d1f32465c9c49268a55f03ac95753919852302444c8c4b1f32465c9c493cf2cb640ec9d391b7186a30dc9c894570e86509c7b252af80720a8c95754a3a3ea40a2856d0ad1b9555b694c82591cfa137478395b4a1e3198487852f7a782226aa01d475280641a291ac75b24694e6e3c1939b25ed458e9ca91631cd93b26ac394f09fcb3f94646518d9d4a4632709c75b0daa1d326cfd5011b3d4a6644b851b2532384c6af87832d25367e6cf8ec92ad9407e81c8e11203d468eb498896a533384c6af924b1136225494c91a3040e528c7098d5f0f06224c716889d033210d4ad380531e36384c44b8d5f0f061b349664f1b9e36444c08d90111fe220746e78dd303e21114adc4f1b9c264a64a5191a3112638b444e8895033210d4ad795a71e36226c44b8d4f0a36357c8c486d512a647ac8f78e4f2115462660f8e132532528c8d188931c5a227444a8199086a56bcad38f1b193a3c1c7dc8a1d23122bcc8d88ec516122a9c77a8e372bde2f3c44d88971a9e2eeca4d8c4b21523bf48cc8fef0a3649dc6af87831666520c93d8d4d1c9a452c9e7916b045a04841e3955904f2559c17f91d71d1a530c91f95df288a4b0caca8a3303a60f441f0955f2b653c6e44a819926da3c6aad3c8971c26226c6af87830d86569c8608d8c9c5b226c44b90bb1c26357c44b90050a36468c94c88931c5a014c44a889b0dd6438c435820729461e0c21a93651ba2388c70988971abe1e0c36692cc9c47388c221844507fa4f24a02925d023620746e995b8a4bb384c44a889b21c6528c21a95af1e0e39bc92e8895088a110c223889b29464a647098d5f0f063a34820876d1b163a0c40e950e9c47224c7168e13112a226c37590e3294610d4ad792992346081c7f88f07112e146c9b28d5f0f06388c44a92992346081c709889b0dd6438c7f88f070a3621aca518d5f0f060bfc17d91d71d1a58849618d8b2c4a20741e883e11d761efca1890c29c4755641138e6f2ac2388aadcd5b92cda3aec918829707a23ec2a02c053280a03ec7218e229c5b38b444d5677acee30a28d1c8912346227428888971136584c3b786eb23b1468e7098d5f2496384c6af87831122225c44d91a3177622547dc8a1d23122bcc8d88ec5161228c496792ab1c6e57bc83f966722ee573477e919925f242a462593e129c2302c9079407279e544474c8c1f2295544644d88911126544444a819929464a64a638c9d24224c4c88b54c79666544444b889b11224f8460588931c262bcc5848a1d14624b3c9558e37112a3ee483f966722ee357c3c191a31776531cb3e906ea41f55cc93d920f179d54467098d5f1122225c44d876f0dd6544499d942f0d9254ca726d251280e42947264edd9dba470c80a946922624722adcc895033256e2a95c37b2581528ea5188991c26357c44b851b2a55528e44c8e131abe528c991889aa947226444b94a32152302470988951f7228748c48af323623b1458490c91c6e57bc5dd8bcf2936461460f889b214a494477e919b25f23e6428d875b22423c2c94c8d5f18964cb4a7293cf0d9a1b2c74c95e524563274a8993a7185255cc93d8b33290548ae44a8199088e48aab2dd3cf2cb5448644c889127c2226aa51d2bf113541fe7098d5f143a41fca5150c99c26357c50e8ef520ff5a3455355b99fe2444c3ea966ea533384c6af8897282a225c94c90bb11354a6694c8e13112a3ee450e918915e646c47628b0920f238dcaf78efd23322eec97c88970b6242a440e8ab91abe1e0c28d924b2b724b3436586c920fe43245538bcf100e526c890889b21d6312ca9994cf14664a848bb927b1a9a53f444b8e131abe225492585b12532224c40e9497033210d4ad78eb2a9fb32747828c1f29fa1edc3da8e4f27be4c9c6e894c918162ccc8e254cf912e384c6af8783259a1b24365924b1126448444d90eb2a66533a890ce13112a225c6af95b903324a6421a924b112656bc2d8881d292e1e0cab08e23259a1b24365851b112219b48908d4b1d020a7498791d7113645d4a5d90d91bfa4df43768e711d3e)) (q (ReplayFast.packedGroup 6 0x226c44b8f1526ba1bac28d90c70ed63e142188d5f2caa35046a2804b01d64b8cb428e1d0152368c735811921463c546af8431216257d40dd9505252a224a851d0a320da455441891d32689516678a91dd10d60c947da8e59252a224aa4ec0af03593ed621896550332225c28d8fb52c5639bc7f6889327d244e473e8eab22aa20dca4e94589e2b10c46af90b12caa225c0cc889b0a3609641db8fb30b623c548b08f850ede4e4c85f8f071cde42049718223015e02cc99a8dc6a727225c2d88d5f1bd20edc28d82592a8610c4858965503324cdcaba94ab27264e84afa889303d6415c200966d20b244628b0c8970b62357c28d889b086242c4b2a86eb0332456499b93932742476489c50bf811a4e4c9d093e9016642fc8aa5059844642028eed1dd113245cc9fb889b112e41643b785250b6247648b05059a0b2224282bc8970ca635ca82cd0b123ba22648b982c11b4a225c0cc9059086a397c449859920ae50e49fb8447275a194c9128d731e0e096418094b8a0b3477444c91731b4a516c1608d5f20b2224c44b85b10a3653fc8688fdea0af477444c91731b4a516c16090591126225c2d89056a3bb225c28d91dd1126111c0cc82591c15528e7c28259033250e4a51876b1135382e44b85991c163f0c32993d31ca222446b98f8523ea45028eec89723ba42c4a10912511224a749438da51a7a39aa943d45b250d477644d8d5f0a3647749e086cb2bc9449644b91250a4a16c48448ef123b142c69389360aaef55dc8585355a6aa22426b2c8990602096419283b7045a5304a5b8d65224d57d60ca95f4a75b146c44b544b8be217b4a25535581d64d527dacfed03de3ed49d65177ab5e56228ddc783237555761de955ca38f04840d5500f83de055480791c6a1b335046a38d492759487628d8d5f243a43628a1c8991e1a450a74ad09d1e0149beaf6926e9b6b36d474a4e298dd62272b04ce7d2c1238a2888d4910332444280fd527230a407c8bb4fe1a15255ca815c891112a13d48158fe0a5cb4b944498f7b21ea3c7c2ba8f132b4239b28ddc599101646eaa80d50124c1365e6cb811f1f3950e644a844728713f5e4498fd725b94b5e94c87ed103a357c44d929925ae3814a7a8fe90fe6527a96bcd5f2406226c73892d70d26111ca3e88949fbf1e1440e93df1eb936666cc8fde9dab07bc76a9138a3432eec85490252341498657995ef24c259a26ecc8970a36194ca855399912e16c49cc4d3d886234f26cbcd971bb1357e9b08d5e9cb339646db8f88a223444444a4e03a6c2357c44b85b111263e9ca7f962c9c0338047019514a1b3436496b55e3a6c222540cc8d5f1136480c73895e3291659bca1e5361a6c2225a81dd03b2bd54d8628d864f26c2593c44d93650a3616c4327964f1d46199cac39357103a226c875929b0f0643c4895952f1ece53943aa922f25ce399489f5365a6ca43a494c832528854d86b2784dd1cfa43a494c825911362264394875b0daa4d84a5a95d71ff2530c220822f0da60c94a245443a1d24a641db822d085e510cab6529b8dda4a6ab27d64f1132226c36a8ec8ac9f4a64b2783bf0a3643a412c889b2bd2243ca4386050c0e5984ac394e523ae1d6c839851b253243a4af4889b2b0e5394b2890eb0c9e16c475186670eaa521c30386052cc2593c8eb881d2276225422b84550f0648bc8958ee1115239942238e892a5a39ccb1b552d9c0e521c30386052922225428d929904b2226ca9694a90d3208bc3e595590b164bf46ba8ecea0e741cc08e811723dd57a6b279299077e146c32790e904b2226caf48895290a561caea851b0b62193c751866725325214af4889521d255c48ed94870c0e561c9ab889b21d61e0c8958ee129c95756192822d2baa353c8da94e49dc320743c1889b29ea43c43aa922f1cca1f2496b86991dc254b2b27c51b0c9e226c449964f253243a49de890f08ae1154449851b0c9e096444d94290b4a0e347e49209291e4d5c6a79491112a381cae38df129ca59448eb8755103a43ac7af8f770cce22448398f59045a10bc98b91051afa023476993c71d6a0a7c1fd8ebf1ede1fac9418f350fba522ab27c89909c21d6c36a964f246a4ebca8d876d0ed21664a43952d1d46578484d8e41250639c430e953f0c36160c88d53bd9126146c44d93bd21d2146c32795e9112a53cc44985a5253250a4822881d04b2226ca428f772b0e476c7df8325045a5394a608f9323ae54843f593c6a77b2264270875b0daa48d49de881d21d6523cac396050cce482c3cb87692bfa41da86cc89b112219b486c521d91362244287921ca5af4b5c44d50e9a1d2226a910c89303de00fc91052719136225c6a7951ea90f521c44b50b7841642dab18c45707ae58c2af5d5eb24e25a0aa8fc8972a3e46e48e8913b112946e644e860927ee409c44d51d1a3a2536c8dc8898ab8f225c36586c92b8e43b28e8c89b1126225c8e8864d1e5e16c4a8f8e49286a434c30395f927be43cc483822d217943ce8dc8898a3a3225ca8f91d10dca3b228e8c3b7064a0964449889723a2193440e85b12a3e22641808907045a50a484294b72c823b4c879954b1e1a54f47bb914523261fac44894cd1b0e3d642f88d851cfa0204a909127213a598a6c3c3b704b20c7c2238301057e241ca5c8d872982370c8f892a306da43fc8b25353abd6) (ReplayFast.packedGroup 6 0x36e46da82c1057e4ce436686b904f656747488033079239ac2d8958d0f3658647ce5339903a52341808085086a089c8938daf1b7a36e46da889b05820afc9bf876f2672224440e948d216210d40cc85b124de397c70e8387112601448dd8ecca6733a442d895a29aa30a4414c86cd1aa239ac99c8893103a16948fd95a3071e3b327cec1191f39568e3fc95a32bda56aa748c387073a5672937d26f0ff154e6a4686c30ed650aca6f937f1132475c21a80851b69362e2188d491a9622447c28d8b2a7236c46d78f9d0232371c748930d088637aa7f5c5b1291a42c47f68891033210c4a308feb2bea4fa40fa81eb1cde3a8c6b98e071b5202cc05480b11b8e5234b368f371a7e4834b0795aca7ab470c8e491a8a8c30664a30548daa3e224ca4693d5112a560485d93c52ac6207494a8899210a3d747d393df2382226a842c2591abe421418095751be542ee85d889aa44f00fc0f7815504b20efc913551faa3e42ec44d551faa3e1ae49a18e291135547ea8f8e291135547ea8f92712c26547c95b81ef24e201fc9e29659112a07448e3844127ba226ab09c8990106226c9e296592c264f7444a949108820744abf5271a4e2558c44c52719136584c44d8e29292249c48058d671e8a47649ef88950eda1da4a7291d7278a4f7480e84411a9e16c412c958922ee4fa46af8ea321ca3f3a8a9c5a503de224a9fcd3f911353b165798ef723623b1444d90a5183e312c44a8fb9161242b4b3b91532a0255ecb2d8e372936407c9284ee58a4a3a8a7c4c75d22e93ebe9f48fae9f3f00fc0f788991a7e02141808ded1f3d488644992211f114fe63ad9544a49f067c92780a900fa10d46da93f8a6a7429444d51a9a3524d4c7728fe5239641a28fcc89923f24b92b3fc29d2cfd485e90b8d5e9a7f34ec69f91429dcb3b946f29186a233371c88c5589aa3e5622adad5b52531403e8078892a5c34b848b14d839b0622626cbcd971abd37ee6fd8e00a437486c44b4de99bd2357a9cdd39b1abd3e567ca93c4aaaf555c9e2555d88aa5572b18c20b2c61534e40394d2a6c34d84a6a4f6584b24a6297bd2f71abd5236a46889ca4e349c49b0550195e65402affcab922e257fa772cee51ec9547ea8f93609dcb3b946d29474aac7558c44e503b9b4a40ea9d2cda527494d4e6d29352a32f36948cb53919b4a4e429ddcda52775596e6d2965a9bcb36946f2508f9b4a423a7c0cda51f0158e66d296389f4f3e9c44e53d5a7aa22728edcda523b54d9e6d29366a05f36948175295a52a22728cfcda5233d4b4e6d292d2a473369491c51d9a3b2227297fcda525fd3d466d28f50a2a336948a84d678c2a227286dcda521b53cf66d28f3ca017184c44e4f4dac3e28ccb008f4ca04f486495855639b4a1b8444d9563204d4e767d9881d27394ade44d92b71abd446673591192015389e448876f09e240b444b56779dee454c71b8c4b1136307c85290ad2ced4c469888e269b4b225c6d28d671e2a4a6495a91e327ee4d0a6d2cd6721623c5494c92b5113210c48f183011b4a103c20984010582226c826912d112622442d28da11b2e513c73586531e6e4b6c783851b1ae5513e78a90b1256a226494c91e3082608b46b3904d112636849a5944f106e37626b3d2b511323c5494c86b90d9a359c44985a50d921b2c7b195f0a56b225c28d92b5259a1b2c3648f630ca6542a891cf850e994b3678a8795259a225a95ad2b5112e146c78a8795224642c42189299112607bc090803f078e355c8849693259a225436681992caa4acc6ac8fb322d2498c73780af22b23e146b152b5912e146c95a5123a7c2226a6dacdb522453c5644b85b11e2a2254307866921dd3c5644b8f1511364d7444c956328b94d769ae8e0323ba225c9ae889b10d63c543c28f05243a401428d86eb1ba220742d8941521d642c421a82590332516c9e495af1b36516c858935d2792477444b889b10d63c543c28f05243a146c3758dd1103a16c487584350332475c74682fb29ca588499686cb216e3d8c72992eb21a653ec6fa90fb1c1e4f7c9338e8721ae566a6cdd58927d207a4a7d8d9b22aa18548958e070cce3e0cb188f8711521a64acb8e891ec6175c96093fb231d4d7644b85b126b945de1809176a6bb225c44d935d269244b29aec89b0dd621ac85888970a36066478a878528b622449ae84352d0a3e14185830926a25a043a691d72a8651e48ec9138ad0b22449ae915f216210d40cc968529fe37b40f78e5f2bb64a748658f0d06725642a3cd4792012073496293bf0072089c7f6517783de45daa7fcf15112e224c7d394ff2c595a16a2d889721624d74448915f010a10d40cc8f151a82350c6a2804b01d65a147fe90491a8235146a19685112242c49ae915f086a066478a8da51e1a397c73b93d71125412621090491d5655fc78c889327af225cb1686151bb14d7678a889711362264ab1945c9e2b3c5444888970cda4d746a48d411abe146c03f85b122aa4fa432993d72ad14d7678a88911136357c44b851b26ba42c43b791590862595499b4f15912e16c478a832528b23e2494a8892a8b3226c44b8f1526ba42c4a2d86eb23ba146c8638f85216e10c46af819910d651646d98fb525c60ab46d181192bea07340e9960b250a07d4a4e94669b471bac6e382252b5a2262a2ccd5f2162226ca2c822f2162))) (q (q (ReplayFast.packedGroup 6 0x57e4a0d87f5234637e492990e70e8a5154ac585e924aa38e49f9542ba8561b347f5542b8b625234218942b179e1b54ad691a11776012c95782a3216200e46a28d431a8248348eb82fd060e3e24a72874d265a3c2c51986cb052e40a41498ebb1b9a4d5470883b707ae09e49cc8223112a50c46e34e11903a32748eb94e5060238443c1958d0f6e1ed43d68fad0e221f22708ce11060230245e78b3321622bccb2691b1253e391495590a72b52526c8c28431191a52740908ef924f6307c9c8549da16252740cc93b511294d569719355112a3d04439858921194e46ab99390a93b02cca4e4f9f8d9a00e435c82a324193fae36a94f09b6b36d47f5551f9a92350428d80e92a3e42c47cf93e11fd64e1c9da8894a70f1b54a78510f9126046c8874d61a9724c5c6b08dbb270d39660f781991cb20484218962b2c1e52b4a5592f1006e4d340ba81912aed3e666058c1f1f314da644a8b0926d13b6e71b95f4a9b7536c44988971db64a6444d91e326fa2264180822d2caa1dbc292937f210e1b3444a92d522a55956a6d8893112e1694599965524963b6c85d8c4b21624a6460f889b177640948f190a9113208b41808aa51dee2bcc8d88c0b14663bac85395a925f2549ca6d90031125549e44a8b091f7238dca4195271efa2f3c93d95731852465c9d391ab247d595685d92991132536c44990b1087a59548018894a17742ec44b4edb8d72226c76d8896a497536c9258892a10f1694843876f2a1a182ca1154db912e536c35c8edb1135493e44c8ded1e1a493c73550898b624222a6dc89929b64a628a9d1531b6a3fac44d876f1e11454e6da8feb291a42c47f681991132540c8a9931e9b6b36d4a9c889a9b6b36d444c889b0daa50b435c8db72cfe224a6dbcdb71d2250b435c8fb3103a0f24a738db51132226c36a967f0452169495d829d1d02523485893cb1d521ca484e8f89263e09ec020956b1b624a0aab5c2291a9210c46a581992ad60cfc05e81aca7973e1444d93cb213b22443ad8f0aa57736dca1686b9053a1b243658e911b6a302444c8bcf1a92352ca4692bb213a111c64e94dd26a63dcc75d8dab1b6208c484083c9103a5584a7384311cea58347ce88911fe639ac0bd9548a507492cab092830f3643dc21890f8a6a716949a991a1183e592444d86d5177640e4740948d21622ae4862881d1f6659fc1e48aa51c5e3b14334936f1c2e4b8473854dd9b6a2264a1686b911361b54b3f8892a57736dca1686b9053a1b2c7488db5181222645e78d491a964aec6da889911361b546db942d0d720a74748948d03322074a6e88fd1b560a346d88231210256141e48dc90b4a5634899879b0f063e5473a8431078a3d447ce8de11c6239ac16392db1db2475c7c4914f1b161d32a6ec81d183e226c6db942d0d720a745dd8e911b6a22649a98c09179e40e4740948d21623ee457982971ee64ffc55c8ea529ba51dca7780d51466587c853939d0cd22c2471b95ef293646149288b09218a4d4c8d08c1f2c92312c9e78e992d1a226c36a8bbb207242c45798c8d2cfe423c5529676a73b1ae414e829711363dcc9ff90c50b622ae444c935318122f3c8d08c1f2c921b545dd9039291a42c42f192452cfe4e7455287bd193a3b12a77d42d0d720a747488f73179e36d46db829729ba43142d88ab927fe207444c93531812468460f964911361b545dd9039291a42c40cc92452cfe4e745528ec5193a1ef4a77915ca5770a6495d954d1b5632748408ff7053a42049ff93532342307cb248bbb207252348589557053a420402993ff113655847138fbcaaaf2ae49229561218a555c5528ec49fef224caab9560a8ef224433694770ede3fdc94154dd91321ae444d86d52cfe224a922c5b1248957d65999482a86350c4afa4db79b6a22646db86d5113536dea1686b9053a3a446db94dd1b6a22647c293aea9bb0a646d583b7210136de35c83871f6550b66da8899285a1b5444d542d8eb61d22748cdb511321b34a7886d5113536d6a4690b1086a02141808db51d2250b46d88dbd1b6e36ec174937d058256b42d894dd112642cc36682591e6e492c7df50b3a91a4df4ad6889b21663feca1b829500663a5c44893ff1e1a39dc9ef84f1205950b66da8d4b06023524a169337291a42c46a583011b6a50b4113889b0b6253744498d492c7e523421a86cd04b6095c74b876f1122457c7358f9d29c61fdc1e48eccac7f42ccace8033079258fca468301086a02141138daf05d23c347ce9098ac7f55acb1f879b07924262b1fc227216258fc79e4fbf9f7e4d2aa6ec227053a021421a8ded007e556413986cd04b60f0ca6e8f0d1e7a0ba2a16d60f2b593a466da948d0602021421a8199103a3a446da948d060242c404284350d9a1ae4859959d006600fc1388dc911261694a16879b1e7a0ba47868085033202fca8e4e919d22523421a8dbd1b6e0ba49be94f09d233a449be94f09d233a442d8926f072a0e6c86d4e91903a3a4411385b12b453e763cd87831f393cf6042843503320bac17782c921b63cf46ef8dd72c3936d6a4683012162021421a81991b6a4df415f82c11136089c8938db91d5235447c296810e8e431c13d80331cd639dc9ef8f2b1c423b54a364d51a91a0c048588085086a089c8938daf1b7a36e46da82c1057e3544a468301010a10d411391271b7a) (ReplayFast.packedGroup 6 0x44cc44b803f03de0efc28d95711a9e226c6af90b108623ecca1594611cde22546cc8fa5282134fe85888991a7e493aa51c89b0daa146c70994f1276a528a775c2592265493e180924ea02b226ca8f8896ac03226c6af90b115e658044488a33202a224c55395711dd63e0444c86d51c6e2ccc6e590b115e658045199015154e3bac71b8b3326d2226c7c088990daa224c44891331abe49dc0aa91ff040e367c3ad8dfb1dda44ccb009015112e38dc28d91ff1b693bb650e93f91dda21cc2c4937b1aba096402992032292565a6e5cab91b96367c73c926b24ae57fc0f7875b1bf64fd484a844121b157fe50e8de32bfd38de7c088992c0228cc80a8aa71dd642c489988911126225c6a783bf11362bcc44a8b071c6e2cccafa948326c2372c96c803f157247940aa915702f24afc8f6c25923d93e06b008a33202a2a9c77590b11f022ae46e58edb27fa58045199015154e3e0455c8dcb112622448588d4f086a3bacab8913315e656bc5998d9f1cf2495c98c8de3044e57fc50e8ded22be3c729fecb07166657d276dcaf3112a2c247dc8eda9f0358045199015154e3bac8588af316664da480a889324ee58045198aa71dd642c45798b331b3e44cc44888972ae2226c7c093fd03de0c046f691df281658cc78686d526b643348fa9118ac6740544499601112244cc858830123be34fc9274f81943a405444992772c0228cc5538eeb112244cc8588af31b3e4ff49b08eed160e4dec1038f812c6e04d402891f52c654ff6899901511260554b008891112e146c5538a331136357c439825907b2014c2d8878327fa3c146ff938d2462412c8878eed1e0e547c50e5015ac024054899961f112e4444b2b8898a22342c421a88970a36194c888961f1666580451988912266353c44d8d5f15e6096478783d900a6400c90d889526d2381c2f095af21424a4450e8d4b25561e0c9d48de3240e53d2b0fd0b115e658045198b332c3e400c9b456018a2258047f1889aac0342c45798b332c024da27f1c8971fc642249da860b1c495806b008ede9f0352fc44d50a1a266353c12c90b1086a45da8a4c3df229242826a7c8971a9e226aa29c85728a5528e89994a31129403e89987ed29e153460ea9502a02b2ccc5528a331dd6224c8588af32d224da2afacaf31c6e57d46cf8b1d163e405493594d0a3cb224c8f2900e9abf42c46af8f81112634f4899832524413e0644d8f812a16528444c4f81a266225c7c08c9d21622bcca8588992cae2ae47528599218a42a45e7889b0daa429460f8c091abe3234625934d103a2eec8d096492712404c6468c4b2a16226444d90a5183e30246af8bcf2cae1b549a691a12c924e245dd90b115e62ae47528599218a09641db9543064a42a422b83ab16663d3485395a92936461488193cf2d2222549b48e5924f62a94ab990ad2d2e4e92809d0131e2e2244519961f214e3cfc44a8b070b1219a471b8fbd24aa17d49578eb1208e57bc8d9949b230a440c9e7903b2cee2a947ec8d3d204d3cfe1db82591abe542c44c889b0daa4d347d98f3f2162518428d942a9f03542c44c965704b20edc8588d5f2a860c9440e8f8108ae0eac77b8e59256222542fa85891f793bde5998c8d1896542c44c889b214a307c6048bcf2cae1b549a691a12c924e245dd90b115e62ae475290c521522a9477b90ad22ce55f4a80949b230a440c9e7938524f63f849d2953b2d2256ca7c0d50b1132595c40e825911361b547c09013112a162433492451f7a4ffca258f852cbe146c9114fe1aa1630247f04f1791361b542cc8f16aa17225c89983252a16357c85880851e7e10c41db9307060208b4a59811904b252dcaa78d5f22660edc44d96411bd25504448554f9e1a553c6de931128c2146c44a86692445542e44b851b0ca6542c6af90b1010a3cfc85794db08623592a85d4912a153cfe6af81ef11263cfc9f493809d433cb49ca4f3f9abe225c89982591e7e02c40598ea121620c942188d97076e07bc44993e922a24df48a88d5f112e07bc79f8ea111260fec8f185992cda583cad6537da05e4df480b8f07266e09fc1168229113239bc999875711221d242cc92af0da21b3c81151519abe44cc12c8f3f016202cc1db832503d607d421891512982357c44b9133064a4b4c9be85b1086245440f78f3f11264d34b3654c1913234fc983822d2982046413f8dcf2c724a9c6a983aeacdb357c8998259016202cc75083b703d607d413b966d271a225279fcd5f1e7e4b8c69f4f3f9abe225c8998325076e07bc971889923c60c04983822d0582048c08c8f3f1cd54b8e6af9133076e0c940f7889327d202fc060933325c608a4a598dbb04b209fa971d0b122660c942188d971abe225c28d875b03de224c90d9691112a583c89192e31c0e36a47374f3f84be00cc79f8274a207440c44d51b7a36e46a29ead1b727a94d6e111825d26b6595c44b535b91264d6c0aa83bf03de00fc08d910d112e48b48ba95451122014ca8f9579287d502e21a940aa2133c1c961889a9b33224c0f7811b1b324422881d0a5220544cea6d913311224f8444d5133913644cc28d8896a267225ca6d9133112a4a64a159152a33f1e0c3d8948aacbf597c8cf4fbd8b6219a42f45133912e19a42d88fe30b122074a6d929922660f2444d88730daa3ef436594db11361b549644fbd9f7a)) (q (ReplayFast.packedGroup 6 0x44cc6a7917729ca2244a488f8b1132226c3b790b12aea13d47578f2d0b1221cc9ca902b28be3ebca6855759a9e5394448949111323e2c180913321622254aba859929ca224433693e91dc955d6aba9502a2ef224c8bb889524663abc7504db584b244ca7c5d133064a3e2c44c8db522e65394448949111363e4ca72889b1abe1e0c782921d112d3e2e44c8db529ca2244a48889b0ede44cc22a890f08ae3e2caac8892a2e753944489491216210d444d876f2266353c197844722e6476c78082bf0582115422b90171f163d947468893077e58dc90c80351b2641f413a88dd2b1e4eec0d74db5a9ca224444d876f112a3cb42c488732056225aa72d4e5112e36d444990030ca64cca801d4e5200636d68998db5112e353c8ef889b1a7e547c1ec83bf2cae479491391ed23ae5512a72cdb52266226ca729639112e146c12c83d900a63ab422a845727f244cc6a78db51136357c85888970b62146cab8805307b209640aa83bf103a10d47878ea31136353c8998db502aa42c444b851b2ae20f64756843508ae115412c93e91d4e503c9618e131ef23df4a5f94df1b0622548eb95889ef3226c8589133112e146c6a7957104b236d41ec92c300a63ab4787843508ae11547bc90eb06ca40bc90350eb8a3655c4875955911293a8e751938b1c0e176c44a91fb2b5e1b0c94891491a960a74ace910924623a3474a9464a7f3226436a93f927c21d6ca788e132cae3c2c9da92c323fe553444a82a1053e081c9b99290ac73357c40e8db52266353c44d88930b3a58e422a8457071a5a441d48fd52ae2225ca47900f0ca617542ed940d25be530c83e8d6f25da467ab1cc8930b3a53946af87831b6a44cc44d96391cee34e40ce938302ba3f5c44b900f275246ecb168f9325fe1b3496b86ed07b2014c73e91092c1158e6b1c8d3b112e403cab89238ac7336d48998897201e58e469b95f6a05f405c81754e5864a44ca8fdc89b1abe146c6a79571103a44cc85891fb29ca47fc8eb875b113210d4ace906ca1d716c444d90eb0a36357c4398589276a4e2cacb94e50c9648ba836d5af252136d66da91331a9e357c85888970a3655c4836880b2736194c9d488952be2226490d9601065e4db48ed917307560e34160901707a609647839437240e0d9ca62907d2252530c6e05601a43658046a78bbb1abe225c6da906d27522f3c93d90b115e62ae48c68ea5143a41e4853919b166656a497c95cd215235348d38c4b2be2302cab99407279e3a649cd8c1f185243143c18fe31466226c64e8f051bc643548b893a72b6656dca9d93d4a43758046a78bbb1abe225c6da906d27522f3c93d90b115e62ae48c68ea5143a41e4853919b166656a497c95cd215235348d38c4b2be2302cab99407279e3a6444c921b1c0e4e6cab88783103a3f8c519913304b2226c73f8d43287232747dc8a49148e35748254fb9912a44cc8588c1f2c02353c5dd8bcf24f655cc21a8fb91612431444d8af3189645c4ad9953b2d16470cadb91b7064a0edc116811f29263b748e4834d154a30d41688d60a097412c2af86932bc557c66a78d5f112e36d483693a92162486c703939b112a16c4af886530a3655c444d90eb0f06207489982590daa1d6cb239123242e528c6a08894a947528c782948b0b1616142e7962d1cea3ccc7ed8e1f1c32530c78f8ff9086a49fc12c8f07231e41f47f3839107120e1c8948ff2a0db225c28d9571113643ac6af8783103a41b470386690cce2254b1886d529a637447c38d411a9e42c444b906d0cd222544498db52c62357ca698667113643ac28d86d51ba23e1c89994f10d964bdc3ad8e132ae21e0c40e825929463c14a4592670b0a4bd49ef86331fb6387ca61951b1e3e3fe421a918f24fe3c1a6a0cd411a8e3524acf901b088e58ba93fd27f262d58c66a790b1112e41b43348895112644ccb1883bf0a3655c42d88259113210d4aed93e911ba07c40f494fb2972225489990b1086a36d4ab895af2c62146c44d91d729ca353c47b8d5f0f0620747e590b1086a44cc1df957104b20c94a7b834d283a54aca4595b50b0a387c9ef54b9864a08b4a5c952b0699576e8588899086a56bc6a78d5f0f0620747e5913304b2576cac4822705f60bfc19281212b32374c7d4506d9126225c28d95710b62226c8758d5f0f0620748998259216241b475193e90c96498c43985890c1650449da96651132539421a91d7245e5574a0c947d25263aec918828f0616503a931c8970a3616c475193e9112655c46af8783103a44cc6a7825921622254b188431064a04849318dd31b12395c74788971b6a146c2d88ea327d255c46af8783103a44cc6a7825911361b543ad94a31c2a3c1478f8ff905ae562272bc8991f96395c11695892b320bec17f8fa986ea3ea27f1d1331136144444b866d1fc6441c772921b26ce224aaaccd4f22663c3c8588435077e096444d8121045a374c1a6952b231e5564a6191d705f63a34a228f011fda0dd4a8c552baa5644726dac8971b6a4a744498599202a19b43298ee4a53b44cc94e8d3ea923226ca488199246536d680a852511361b543b7875b0e99405680a9003912e146c4498d5f201e400c18088951b6a3e7c8dd51a7a34e3e62807c8930b32194c28d88990eb6226c36a8d5f1c26403ca69932d254a514c8fc5015a2664a7469f90151dd6) (ReplayFast.packedGroup 1 0x112e146ca46889b29ca22449f094e51122144444b94e5112252446da8f8b2162226421a889b0ede))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080000000000800020000000000000200440a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080000000000800020000000000000200440a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080000000000800020000000000000200440a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 90, 101, 157, 175, 219, 231, 235, 250] 0x4000880080000000000800020000000000000200440a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
