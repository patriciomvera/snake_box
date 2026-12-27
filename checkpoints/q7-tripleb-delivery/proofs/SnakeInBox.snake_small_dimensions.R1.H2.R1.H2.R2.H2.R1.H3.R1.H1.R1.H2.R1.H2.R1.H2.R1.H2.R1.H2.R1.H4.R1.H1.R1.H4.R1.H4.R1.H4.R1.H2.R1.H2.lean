import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b857)) (.fork (leaf 0xc217c2d81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12581a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf25dd256)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0xde1a433863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcb58f240)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021842f851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4e891) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb836e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde19c2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef25c)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb355f2bc)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2844e895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x105e04406)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434859) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12d82a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10e1dd)) (.fork (leaf 0x1ce19c31847) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda13425845) (leaf 0xcf597242)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0xd619c31843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844e899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe2dbe24e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c437851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f8ae)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee5d53a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde19c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c69857)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d80a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x72064)) (.fork (leaf 0x14224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf45e1258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5388)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcd593242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1025fd260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021842c851) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d877) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f88e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61b435863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb5563234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xecdd2254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd4da2246)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10760740c)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf8dea25a)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ce19c23827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1298a2)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd159b244)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xe61ac31843) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14622c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb956b236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf05d9256)) (leaf 0x10d1cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd85a9248)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d418)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe16c2b853)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbd5732e4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6704e)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12c8a8)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1a233c668cb)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61dc39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121812)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1308b0)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021842e859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4d82302)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x16a2744c895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf025c)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x104169) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4561234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10f18d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a824)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x123896)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2844e81d) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e06262)) (leaf 0x1111d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16625c49883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf7de825a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1962ac45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x122894)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762744d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235464859)) (.fork (leaf 0xe619c31843) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec578ab)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec35863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8569236)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12b826)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x109e0c416)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x17e27c4781f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x114a27)) (.fork (leaf 0xee19c2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbf57723a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf55e3258)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc638a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xce595242)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x102dfe260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822844f891) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12789e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10a16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfcdf23e2)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc35863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd4254)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x108e0a264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10aa13) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2644a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12e8ac)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0xe21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb255d2b8)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xffdf825e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba56d236)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x87)) (.fork (leaf 0x11018f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf15db256)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39857) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xee1cc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12589a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c828)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce1a433863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1288a0)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x130830)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021842f821) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfb5ef3dc)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102169) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11a804)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeb5cf252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x106605262)) (leaf 0x3a43c86d0d61a834c61052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 5 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xbe15c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xe21bc2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1a625449883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf75e725a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738e3)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122814)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a859)) (.fork (leaf 0xd619c31823) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1c22844e899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021c436851) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeedd63aa)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x124818)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xee19c2b847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x109e0c264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d88a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x79072)) (.fork (leaf 0x16224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf4de2258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0xee19c31847) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe6dc6250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213425845) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1025fd3f8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235c64859)) (.fork (leaf 0x1021842c821) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12781e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a473867)) (.fork (leaf 0x10116f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfcdf225c)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb5d64234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x20230440841)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1328b4)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe17c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe95cb252)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c244)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b23544c859)) (.fork (leaf 0xe61ac31823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da394668c5)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb9d6c236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7)) (.fork (leaf 0x10d18f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf0dda256)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe17c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbdd742e6)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf3de0258)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde19c31847) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b235c6a8d3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe65c5250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x101dfc260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842e821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x14227c4e821) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1141df)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb4d62234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x112a23)) (.fork (leaf 0x15e27c4888f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd45a1246)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x107607262)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12681c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da394628a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11e80c)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2744688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x129822)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd0d9a244)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a899)) (.fork (leaf 0xe619c31823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac578ab)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b8a6)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf21dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe21bc3384f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x610a212422843084)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf5de4258)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xce18c23827) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe75c7250)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc29833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xced96242)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x102dfe3fa)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c4c859)) (.fork (leaf 0xe61ac33863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe25bd24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb6d66234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e27c4780f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d5254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10960b264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021842f85d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xea5cd252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1622bc1882f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x103163) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcad8e240)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbbd702de)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4f01e)) (.fork (leaf 0x11218f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb215c2a853)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d127f7c321064e3d227f6ce231c653e5e7cb8c7a9fd73e5c63c4fe99f2e31da7f3cf9718e93f967cb8c729edb3db45c74fe39eda2e327f0cf6d17153f7e7b68b889fbb3db45c34f799ef22e027edcf7916fd3f667bc8b7c9faf3de45bd4fd59ef22de27b5cf6b16c53f4e7b58b609fa33dac5af4fcf9ed62d727e6cf6b16b53f2e7c78b529f933ddc57e4fc79eee2bea7e2cf7715f13f0e7bb8af69f833e0c56d4f7d9efa2b2a7dfcf7d15913dfe7bf8abc9ee73dfc55d4f89955a3e247b98a9e9f7b3e2454d4fbb92fa1d6a7dcc9790c893ede4be85789f6b25f42bb4fb392f215827d8c74913113ebe49e85a90d853eb64ab8fab8eae22d27d4c97f013a104c0824fa787ce0f527d2c35d1e893e8e4c284971f430a5c1894f9f8c5a18bc4cb4f9d821225fa7cdcc8f19223e663ac829913093e5e6378f5318e13e560cf89809f2725fc0828e5502153e4648088ff1302013c4c24ef5911622347a34e5f85da397c17a4f6f95a62b547b4c5ab0112261a7b5cb571ea22d627bccb7516ee3dd6328814f13013dc65b289d316cd3db65c18f5917093dee2ea89829f1b2d0c5a089cd162d3e1e59580e916593e3e7c78b3d16562cb47c08f8f1f0a3ddc59e8f8715da2bf45878f8f1eee3e0c59e8f87167e2c8c5928b1716162bec7c68aea9f032c044e58b029f0f2cb45958ae3137e2b927c7cf8f1f0e3ddc57f8f8515e23e045708f7d15a23dec7b68f711eea3de47b58f691c6238bc5304f699ed229ba7b5cf6b14f93de67bc8a869eeb3dd454a4f719ee22a927b6cf6d15693dee7bd8ac29f0f3ddc7c28f831efa3dfc5898b1516022c0c57e8aed15de2b8c5728add15962af47c38f731ede2a7454f8a99151a3bd45454f87955a2a9c55480f11f0d3e3e7bb8f851f062c9c5948b171f162c3c57e8aef1f1b2b6c56989b715a93e2e58b8b01138e2c0a7c4cf8915123d345454f899ede2a327c3c60312fd3dde5798f5715e93e167c18f8115bd3e0e7c18f851eee3dcc7b78aaf15622aa454e8a9f15322a347798a8a9f0b3dfc55f4f839efa2b327c0cf811efe3dec5604f819efa2b3a7bfcab71eaa2ae27becac51e9e2b1a7bdcf6d1eee2aca7b6cf711eda2a8a7b8cf751ee22a4a7bacf791eea2a127bccf791ef638bc7168a5e9ef73da45364f799ed629ea7bbcf6d1ee62a827b6cf711eda2a427b8cf751ee22a0a7bacf751eee38b47158a5c9eef3da45354f759ed629e27b9cf6d1ede2a3a7b6cf711eda2a027b8cf711ee638ac7148a5a9ee73da45344f719ed629da7b7cf6d14fe3dbc7b88e271c4a295a7b8cf6914c93dbe7b58a729edb3db47b78e291c4e29627b7cf6914cd3db653a8f6b92f629c27b4c97714c53d9e0048a1500153d960048a1300153d8e0048a1100153d860048a0f00153d7e0048a0900153d7600489eb00153d6e00289a7000d3d6600289a5000d3d5e00289a3000d3d5600289a1000d3d4e000899f00053d46000899d00053d3e000899b00053d36000899900053d2e4be897913253d264bd897713213d1e4bc897d131d3d164bb897b13193d0e4b9800a9e8325bc0054f3f90d6002a79ec86900153cee3b280069e731d8c0034f378ec2001a79ac75f000d3cce39b80029e631cd40014f2f8e66000a796c73100053cae39780029e531cb40014f278e56000a792c663000d3c8e33080069e43197c0034f1f8cba001a78ec65b000d3c6e32c80069e3317140034f178b86001a78ac5c1000d3c4e2df80069e23165c0014f0f8b2a000a786c59300053c2e2c880069e13163c0034f078b1a001a782c58b000d3c0e2c480069e03161c0034eff8b0a001a77ec583000d3bee2c080069df315540014ef78aa6000a77ac55100053bce2a780029de3001c2a680049ddf001c2a580049ddb001c2a480049dd7001c2a380049dd3001c2a280049dcf001c2a180049dcb000c2a080009dc7000c29f80009dc3000c29e80009dbf000c29d80009dbb000c29c80009db7000c29b80009db314cc0044ed78a62002276ac52f00113b4e29680089da314ac0044ecf8a520022766c52500113b2e28980089d9314440044ec789660022762c4b100113b0e25780089d8310ac0044ebf8852002275ec42700113aee21280089d73108c0044eb78842002275ac41f00113ace15480049d630a9c0024eaf854a0012756c2a300093aae15080049d530a7c0024ea7853a0012752c29b00093a8e13d80009d4309e40004e9f84ee000274ec27500013a6e13980009d3309bc0044e9784da002274ac15b00093a4e0ac80049d23055c0024e8f82aa0012746c15300093a2e0a880049d1304c40004e87825e0002742c12d00013a0e05980049d0302c40024e7f815e001273ec0ad000939ee05580049cf302a40024e77814e001273ac0a5000939ce05180049ce302840024e6f80e60002736c071000139ae03780009cd301b40004e6780d60002732c0670009398e03280049cc3018c0024e5f80c2001272ec05f0009396e02e80049cb3016c0024e5780b2001272ac0570009394e01580009ca300a40004e4f804e0002726c0250001392e0028023000d39260028021000d391e002801f000d3916002801d000d390e002801b000d39060028019000d38fe0008017000538f60008015000538ee0008013000538e60008011000538de000800f000538d6000800d0005) (ReplayFast.packedGroup 6 0x305460389e917fd45be67187c519c945b64198996a2d70f4c4e283dca2d30bd44d582f0a2cf42fc2b8897ea2cb261c80f898706860f9c1c05163834e26028b0c9351262265a8afc34307b145761ec89f707a540c64c282af081a40c28adc823103e265a807d00f13154566111821ca2af0f841ff83dc9f1312740b1847c9f9719ac3388f469f1725ac2b14f7793063ddc135872113013dde392897e9f0b16f4308506ba0d6262a7c1c13b04a605e27c7c3c1104e261a7e3c31913093f2634086831e8d3dae33e86751e8d3de64bf8f9d137a043a7b6c3a5074226527b8cf6313820e1428a5151a2a23dc47b68f791fa62dcc7b58fc91f8e3e3c7c18f851eee2d4c5a08b5516023e2c7e58b031686176c56a4fcb95b62bbc7e58b0316022d0c5a08ae315ca038c2fb897e9f972bf45758afb16222c8c7c38b389f8f3f1c5858fcb1f1a2c7a7e4cfcb1f1a3f245918b3b1f1e2d527b8d141173545465d68bab22a23dc45ce51519fa62dbc7ed8fe31eff45045cc4fd39fa63dfc7be8b3b22a23f245924f7f96a23df459a8b2b165a2d3c5a189cf16813df68a88b21163e3e2c8aacfc5160d45467e28fc716193f167e2915122aa3df47bf91531f1145567b78ad8a2a344e45745153a2a645444bf8aa70ae22aa28a9c98522a645444bf8aa90ade2a9a8a9c981155201545535151954e42fc554514f98c23d74631514d993a3d6c64f514b99560af46565149a29225fc6b184191ac145266b0906f1ac5451e6e3848b1b9145164c48df321ee37c27e0ce131eca38528a1ce1b1ece38727e4cfc716223f2489c8f8515d93f1e7e391431ede3f028a1d13915d545065c88685130544fe0a181ad034d44f64c081b10086407289dcc130496305289ccae3013e2b9289bcb41168618ec31a8f4aa26b33746788cf319c6339466b89fd199944ce03f8074a263261c1a28281070144be4c0819f1d1a068a896cf4b1eae3d22895c843107a265a893c7c7224d44a62d286c2a1430fc41f390a10bdd449e3e58f4aa24b0fbc88d51238fba16842cc51218bf617ba88fcf75013e1b6410a511d8b92172c7a3511b8eea0f5288cc5a71e9e1f742d69060a22f262444f8a3d114144563f88986a2270d0419b8f48a22300ec1a082eea21f3a3c886c0951e91442e0a290cca21334cc69a90871072261a883c98b124229244944fa586b23e92882ce711cea07e2881ca3711c5440687b8988a1ff137c4c55031930a3fbc7a48045206143f64c589571102248287dc3931d520e6287cc87910f63d1a87bc93b09e2262a87ac97f0c2a3c4c879c6211e9543c60e281c71e8943be49b8871125543b64ca82610446086a875c3ef07e217c2874c9b903f9439e0b190e5827206b40bf50e3844a04e40ff50e189e608a40fd50df838e01d286ec7710ee63d1a86dc0bb12fd42fe85f80511301436621d84391e89435e23f8481132943564c387f7147a1fe2789c97f0c2a3c4c30850d39fde0bba868c7f3130d433e44d8988a19b089410e4e8f842a086c74790cb844e3d22864c6370c72265a863c8c9118a230c4638f4b0c6218cc4cb50c59b4e232c6d450c3906a20ec7a550c183f226d40fe50bf80a615cc4c250558a0a415285ecc130476305285dc5a10bd542e64c0898520ea127482b8313033e3a9c85bce8d1e9142d683688bea16737e42878dfaa163260c38d86ab0dfd42be417882b1e9542b63328982a15727540d250a98b9a1bfa853c74d20c623344678996a14b410c49050a3910a220c7a350a18b4e261a84fc317130942765e48bdea137304c1158c14a133188c84bc62520d942562f085dd20ce424e50d861aa12304344bf508f8cca260a846c7fb130d422e4c0904113ae4072844c8b9148222f281dcddb1ec2377278acf152075421e69983a91a6942161a384dca1070f5c50083d2a103341c68d507f9ada3d7c6b750739bfa41ca83ec86f131141ee1ad83d2a0f310bc26c50779406138283ac985093a0c5a829d0531c0d41ce8298e04a0e323144618996a0df218c20a8984a0db254c4a58996a0d7138c4f184d8a0d3260422984490349419e2ee85e10c2d41964a9872312e9418e45b8a55117541862e48598a0bf18fc7a5505d89de416e0e484dea0b313bc26f50579302127480e505583921392829ce011ec6380a828ca0707b5412e825897ea09f25fc2b69048a09b1acc3588f46a0871f84821504b8c222894309504992fe1c7c2e68610a08f1abc3568f46a08b28141ea50438fbe3d1a820c1a9130140fe3df87c1132d40f6422884d130e0d3c1ea503b9e763d2a81ccc130462305281bc9850f6629143d8503586860f6a79ccf39130d40ce7978f46a063261481789f1062d40be18d8984a05b1aac4c5502b9ec61452814cfad1315409e26e898aa04b0acc1568f44a04726040a684991f2940860a0821ea037406c394501f874e0e8c7a4501d8346260280dc6ed0dd6405a80cc7b514821ee280bc7c30f7a3d2a80ac9850eea23fc3d8501392ae262a808c42f201f140c26c500990424022806c3ef07aa402e1b283671e893ce679c87f7201320947a550078a06025c10a5005822604547a4500393ce1b0a800c50509b13ffe3a288c711393ff63ea87d91e8d3fee26c8ff986c60d847a24ff78f6e261279cc9870fe63ce43fb4ff586a20d347a24ff385723e9a7f8c35706aa)) (q (ReplayFast.packedGroup 6 0x38d47a6804b204a00b2948d06f10c944b61a087c90fa60cdc896528f921a195a946c9670fc94a2e4b3875ca51325b42be528792d61a5a942c96b0c8d45164b588509f83107406451478a4611927e2c52108c53f4e7e98fc4a2733f4c5989139228e2d227eecfd31fba3f04599503ba0764512925d24b2289493e81d924ea507492c92752819b4a36da93fcda31b6d49f66d28db4a4f7368c6da52799b06365293bcd831b2549d66a88f72a4e734c46a252719a5e3512937cd311a8549b66978d42a4d7341c68e526999be33d2933cce119e949966708cf6a4c73f3c6644f9798763e5a930cc3d1f2d497e6088c24a4bb303c612525b9822309a92ccbe717f5495e5f48bfca2a345445eb5255a2a22f527e2cb311fb93f4e7e98fc516113f4e5828b1c9fdb382c7f64fd19c123fb27edce0b1c1d3f8e7048e0ea4a7494c5df4f7fa4a62ef28a8d25322a22f027efcfdf1749494e9298f7f1fc63f6c7e88fd316e1494e7ef8ba8a4a33f7c5d34fed9c1a3fb2829cdff20a545166f79144a49f37b48a251879bd6461a926cde9230d40ee6e2903aa497370c81d51539b82454a924cdbf22a53ef66de8fbca29336ec7de4f739abe3dca7dfcd5d1f7d41fe6ad907f2292359a83fd07f1ae5491e69092459a1a490e67e924199ce48fe668923da29632ea7e7cc8d1f9d3f5e6458fd69fb332247ec4f9b990e3f628a6cc831fc1452e7f2914b229a32047cd8c92a29b4534650514ba29632ba7cbcc4f1f2d48ee6288f969fd731347f54fe998963fa28b9cc491fd1453e6228fe69fcb48e47f2914f188645cc62b514fa29e319291ccc2d246f305c91acc0124672fb4918cbdd20372f1c7e6cbb31fab45045cf4fdd968e44e28a0d14722823f747ea8b69168a3f328a0d1411725451e5978fc1960a2c627e1ca991f85450e54b8fc29fdb3fb48a18fc11c31450e8a18e209fdb3fb48a38fc11c2d451e8a18e1ea07740ec6ec91471b9d40ee81d8de2a2a7454c6eb91471b99454e81d8de09f7b3ef46ea91471b953ef681d8dde9ee73dcc8a48d6a9ee741fc6bb4fbf9f7e45246b44fbfa0fe35d27b7cf6f229235927b7d07f1ae13f3e7e78f6f1f36326a7b7d14d19513f3e8a58cb69faf3f5c7e78f9b19313f3e8a68ca69faf452c65a4fd99fb23f5c7cd8c969faf45346524fd9a29632ca7f0cfe11fb23e6c64a4fd9a29a328a7f0d14b19613e5e7cb8fe122e6317a7f0d14f18d93fae7f58fe122e631727f0d14f18d53fa67f48fe122e6316a7f0d14f18d13f9e7f38fe122e631627f0d14f18cd3f7e7ef8fe11fa22db47ec4fdfa2822e5a89cd1391fbe3f5c7e78b6aa27345045ca4fc39f8644e47b78fbf1ee63ef48a9506fa0de10644bf4f5d9eba406a854cf7721513fee4c585011ff5437e7a7809721bd45b67a8816b028e04ca884cd331a6a44248b6522f9e9e16742cc522d86be10248ae4f659eca25c2915cf4f00f601d2914cf4f016e025c03a4f5f9ebe342468587e7107e21b2891cf4f2245489e7a785c9224543a6112813921d2438a863cf4f21bd43be877898aa19b050486650c99186231486490c6a44b3d7c418886ca1b7217442d90db07b53d9e7b38974a12b42544bf50bb8ba242ea830cf4f20c1419e833897ea0cb3d9c8325011a022262a911c39913e60e6a910c39d137a0e5a90fc5ed143e17ca90ec17b13a205f290dc98b09c2281c26e52199eae02d290bc4d913154856271898aa4273d74394521186f2261a907cf530e713d867b0890ea41b22744c4520b9ec625a2904cf5b0ecd481e3d88984a40b3d9429352038dfe260a900cf570b8d47fe3fa8986a3fb3dd44be8652a3f73d4c13e51f98fee261a8fbcf5f10d9406680c8984a3eb1eec4c251f38f7226128f8c7b3130947be3da8984a3db3d4409951eb86ee261a8f4c37b130d479e1be8986a3cb0e044c351e39ebe10b28f0c37f130d477e7a78074a3bb3d3401651db834a26028eccf5b0555475e7ac815ca3ab3d8425a51d3834226028e8cf5500d1473e7ae8270a39b0c544c251cb913e26228e4c8a11311471e4518988a38b3d944b851c3863a26128e0c313130946fe492898aa37b24a44c551bb9ece25d28dcc921131546de44c8988a36b24ac4c551b3924e262a8d8c923131546be083897ea35b04144bf51ab89b6262a8d4c61712fd469e7a78598a34b186c4bf51a38c2225fa8d0c61912fd3e06309897e9efb18544bf51559ece14d28c2c98911ea43dc8674fd19fa246145a58f8d16822d0c5a68627165a2cc458d915516023dec5815185a30a3df45968b2b1f023df459591852342455458e8b051f8644e47b78fbf1ee6454c7de8a97135a2a627c0cb1716363e048aa51a1960202f458150af9a6642bc69a519f930628d437f519d931625643559106a33703140618f44a3331c1c2d485eea32f26040b581471f2946564c08141035a41028c9c97f04c60124082519197861a4c5e2518f8686407c1c1518d821625fa8c5c831106e265a8c4c98506260c5c1458e631e91454e8a98aaa9efb3df459a5145a28a37da8c3d1451be946167be8b369edf3dbc56b5139a2722b9a8c1c03b1cca0bba8c0c09d04c608528bfcdd11206374a8becce306523392899cf4f06a244ca8bdcc130dc630528bccd33104e34d28bbc2ed1d560bba8bacf5b1e9145ce62a8f7718a545c66108c231826) (q (ReplayFast.packedGroup 6 0x4e52a07c97f01764632a06d4051d5a3d22a05d1d313b64102a04cce3225a3392a03c9850ada242c9035405875a0ed44ca5403864e00e41795401856a0aec7a253ff93161aac4ad91b8a2bf0fac8af505b9316141482d53fd9686189c5a053fb9602173c5815139930e342c8439138a7f314340a68216a7ef04ec32181fea7eb260c51890b0a7e721c497291c8a7e34ac49ea8f46a7df43146d853ed86460c944ca53eb9fde0a348e153e98102089c0ff53e7829a458a9f2c98522fa33c281ac3eb20694f8e8be8ceca7c3414c9269073279d4f7e47f88b50ea63f229eec3dd269e0afc99453db85720fbc822d04507ad4f66202834307254f5e47588e2a7ab262449b91518e82433a92acfc324aa45449c38baea2a33dfc8a853d39af2221c6bd4fc396ca04ec5b35143a28600fc7e153d19aae4e846aa53cf9c223fb29e6d19117393ad648d891711693aee75d8eb507314f2e04f85bd072d4f264ac888112594f1e251849911c54f1614793c38746488279acf3511794f0639f90cea77f00c48ee53bda3523bf48d153bb9ed216a48f053b98c42156c9a293b7943a17b29dac6230c4a265a9d9c97f0c3e16cc8d2508d943e42329d8c97f1e9615a487a4f6b9ed626029d7c97f0c3e16cc8d453ad805e01048ee53ab893211f29d4c5b720c14e9e3ab88c0a3e726149d28981029a47cc8fa916709463e527b2c8ef1ec94e964c289070ada481a9d1c29323f54e861fc8849130d4e7e01a91dca73b25fc2de904aa6cb023c9b24f359e6a22d29cdc62b0c52265a9ccc2c3272f10148b5535b9a3234ac9ad539590e246fa9c9c08d26c93d9e4aa8f66a7231cec90751399a263e366938d3a9fa73f4c7c69138a71f020c95f538d99da4e2e6608cd6a713369c4698da8a70f2f0c0da8bc4a70b34cc1dc8d34a707362c6cd538192fe4dfe04e91aca6fb3f8c7e8537b97d62fca9bcc88b26e5430e69990c31a694dde0948f489ecf24147b34f17a11a3c5c8685375931221dc3a388eb1e454dce39e920ea6e30b1415f8f44a3df26148f78a3f1fed4dbe4c2906f081240642b4897ea6b749cc95592751a9a49dc7df935aa6db190446491b6a6d71d4c45d5369836e47529b3cd2b1a7d4d9603b91dea6c710344bf536198fa3ec463f535f809a4b429aec3eb07a94d6e93d8d8126a64d666c793579b3e36c29aac40d22d53e3e7c78f48a6a74a0c9249053249a3f8c8398fd0a6a31b847a5534f87b227e41ea534d97e6301a9a5c5a3234d4d262cf91a69e47433c79191c6a68f46945118f7ca68b156c31085f0a6872624475886f25d54d064bf861f0b6a46a299fc4ef23554cf64c387471292434299dc5b9234d4ce68c09335266f3dd445a53358a1a05348c053338fa21f344cb53318c3e16942f752eb93124b94975532fa60a0e4a850c3ef0c3e4282996c505242d4cae3c58789238d4ca605f80c11e893ec67d88285130d4c9e47c88e511c54c96241803d05d94c8e10c89d504354c8605f80c125854c7e96a9162a63b24148dd531b91f24c6647388e2a62f06b48965315a2ee4afc0bd53139316141483553119316141482e51218b424484830530f926e262c88081c921fd4c365189202a617095c9015309844a050496c53078cee19cc7a35305813e02748d15303881202ec1ef53018cda19a47a352ff9e8a43c497c52fd9eee027c8d152fb826e05248f650c786ba02fc86352f9826e4bde0af91eca5eb089c979c09504314bc64c489490e8e4832977c5a70c3e17ba976cf4b202e1d348fa52eb9312471c8e4874325d319047a552e790e621d47a352e5918e23247a552e38b5a48ba87bc4bf21ed4b867bb9202a5bf06c496ec03b24394b6e4dc91e0a5b308744e0821ea1572604855901ca5af13bc87bd0f723614b5612f826513294b4e14091faa5a300c4060816123b94b3e14a91faa0bb41744c552cd83a607447a252cb8e2a1c0490152c9835a06c480f52c784ba480a962c14723d94b0e21b84351e894b060bb89d902f14afe0d681b11e91431e04d807b218d43de87b8988a57b095c85852bb807606c40be52b984a604dc0bc52b7931624dc43b91b0a56b175c8d352b3858e0b247a252b190fa21fc7a352af90fa4ab63a8920e9e633cac79888b4a55734fc6a090871a4e3424689514f8cca260a7f4d23924ba307c94b8f9718663fa48a692631816453c661929924d230847ec8cef253a420461b8d031a2a3fac7eb8cc519b633c46828d1724de34b493a8d3f24ee353493d8fbf250636048298d8f1fb6367c7f68db120e649249264fbd9b563ef2954cd891b394a9e6c48d989edf35f46ac8f6ea54b34dc6a452a3a48234a2950cd0f1a514a7e6878d22a53b33a467f529ba296334a94cccbd19a53f6665e8cd8a29f453c7ec514da29e453294bcc19185d4a5660c8c34a463406c601523997de300a7f2cbef18113f367e68bdea28345045dd4fe197422eea7f3d1411769490e5d08bb4a48f49149238d38a48b49049228d24a48349049218d10a48348fc9208d00a47f48f491f8ceaa47b452c91e8cd4a297452c7f38fe11fca32128a5d14b197d3f9e91b8fe72472311a91bd235246e30c291ad233246a306a919d01b2466301280dd01b24622fc280dcfcd20362f82876c9e309da13a48764fcd9faa3f345e54fd5a2823f545db51419fba45045d152939c6e) (ReplayFast.packedGroup 6 0x3ba4a8653a39c7a4e8aa73cee329cd534e77094d2aa633b9444590dd1f62483a9f9d3f313114fc69f88988aa2b2114a8a55099dc65422a4cd1012931506e774941aa6e71da49b9552f880a0abc1ed5395a72a262a9bcc76d26f14dbe202936ea65b1a8c4c586a526594b2e9658982a55f1f7c957552d8d42168c95a52fb82be4beaa95c98b126e21c44914fff9ffe26229dfc049277d531e21a94c6aa530adc218943eaa4f1f2488987d327a5502ea058980aa4b1a6c2cd85af234d3d9e42c8f66a61b4c344c155238d4216b42cd92b49fc349447f055218e36260aa8fc9572369547635191b0aa3747ec7a25519931643648d555158b525452a8bc937131554563a389490ff9544e6a68fbeaa2343744c2550daa1a2622a87c48924094e8e96193a2aa1b4b94320920caa1722044c555099dbe1f543aa94e6aa0f4fb417a4f6b930226147b593a4aa0b220447f8fac9ed71d447b55503928e4712a6ad4d51311540620683dea12325fc8c689b1212153fe93a9276a77f02e40b093bea9fb5394a748994a9f73f547e6909d270e2ebaa75cd8529d5459e8b3856f130153ae68a8d2d1a7e3534a7554f99ce239d40fd507f9a7650cea198d4b20fd53ae7df94311b1e4a04a19907f29d6352aa7bce491c82432c0489322a9eb0474313897ea9e739f474181fa9cf339e473f81faa9e31aa43538f46a7df2d0c5a0811d27fa25fa940c9891b0a362c6d092812506414c9e79073249a4fbc92454ef8e3625faa76c943238953ae69d92a1068e3422a74cce3067e3392a73d0f90e82483aa72cce50676338aa71cce313fa3392952d2a51edd53863c38cb8a9bf43146cd8d871b1553764c187130e06480a80ac9850eae4052a6dc181135e05faa6cc3e7130d535e34d85bb26913eae47f8faaa9ab190c47690cea9a73ff49a554d19d5e3d22a67c1f71cf607f2a66cc0718394d66924943126b150e66cf9438a26b44d49f2513fa27e2602865c2252195532e1a784ef09c953264c585030392486aa63c35505020ab49d154c590e2530e97288bc9f8f26147e389ef213d53064ab90eea97f0a0417b54bd826e060aa0ccc1328323052a5dc2f113da0bbaa5cc1bf03822652a5bc09923bd460e8bb91831e9152d669f94b39b6252c66a68d9f1f7e52bea188d8ea95b0274a4d54ab82ce5232a54c70911e64712a53c9ed23cd52962d38f4aa94746b44e191aea94304ec8db549f8d56256c496549d8e823d1aa4dc39913de0e5aa4cc98707ee021c8f353019dbe3b6c9808982a92f104c4c25495809e41d2a43d4871311524e45f8a2d1171524604e8398a173260485c89851302011c24e909f1cca415aa47c7070b5217aaa46c48328fd522e7aa8f48a9131a8c49e892ca90f483451491c6a90b1aac4ac892ca90720ec97294819eaa0ecc7a4547f807a05e2869c2b121a551f63aa920ea8f724e44965479843a26ec10c54779302476c4d89162a8eb04dc12981f6a173013c85c5471a8e23d22a39cfb10e824842a38c33d07ee00e41774ec79d7e3b1c4ca53c193123d1c95893c0a8df098c7ca546d90e2255c496545d90e25172a35d19f24063ddc8205469827605f2a33c7050e1605eaa32c09d235d518e1408f44a8c302148f34f9d9f3a39cc8d6545f8a3e3fcaa29d4531f2643ec7a4545d92ae410c496545b999a26146768cef22de32e494c54598cf22602a2bc03d090e0bb2a2ac9592371514e4bf811301264632a28c8452742261c1a183dca89f2f0c5e281bd03863d22a26c413226302741c952db868a0a0496d9130a1e7187c879544b92722622748c1791d2205eaa24c97f1efa28848d0544783ee3a4c0fd544585060bd2a21c56d1ef9510608b8119132950fe1a2829525a53ace7598f48a2cf01548b38984a87b3fd49ae51eb930e47ac4ff9210a87713bc90854399b624924926535b9302050c0d691daa7a73d647a5515fa06a27ec8af53d19082212c4cb508d930e42348ff4fdf9f862ec44c08b9d270e3f7c5dc8bcca2ff45fc9e893d326b54d4e8bf9352a49745fc9255275a7a249d27b7d3d327a23dba7ded17f1f7945268bf9148a0ff4f4483f52519f8649428a6d3612299452e7e193612286452c66c4f9ba6c23e6a91acfc3228648d461a4fd7a6c23f5a931d36124c53dfe7e18f7ea86f3f0c7ef5141a2863f0c8a052539f86494a920d14326c23f0c9208d22a47b3f0c9b0914324794a6e8a18fc326c24a6a918cfc3228648c2919cfc3228648ca922d14326c23f0c922523fa2863f0c9b0923f19fd3f9e8a18fc31fcd48de7e19143246d50d68a18fc3246a30ba7e6cfc322863f327eacfc322863f527eecfc322863f727e9cfc322863f4a7f4d3d326c245fc9e88fe8a0373f0c8a1901b1811496692a9258a4af495492b52a39f864d848a192a2a50745fc941503ba2fe40ea927d17f249d454e8bf9152a49345fc9245279a7a649e293bd3d324ed3efe9e88fbe9ee74f446a98f72a8674f4c6bf5431a7a63602a17c5d10ba63d1aa16c84b238950ae2848495081e099c28e9154a853052c8f654279e8a3e94a12c2950725508e33c89829cbb05e472e817ea843053410e541fa1363082a0ec8e511d2265aa0dc97f1dd6159c87a54198de61bc47a554179e964b943a688baa82b4fb48f18994a827211c8e253738ea64dcaa08c7db0fba3d1a9cac959126e)))) (q (q (ReplayFast.packedGroup 6 0x59fe01a95bca74b216c9d2567da3360f4ab3dc40920f559e64bf85cd10b64d049d84f1d9e3a3c9445d567787de4c92b3ad6472b16583491e929d2caa48fa9f0d0b3249e4f82b39d6472c1a2fac919909b25294bf609c94db1d2a07f28f5d1012cd247aa885c145044a442c97e8218ace342cc6c292a11a82544ca579559250159be4c5906b039a3fe2b36c13b241a293ca50566b891605eaa3fc48b11da51fab34c937010e261ab33d29522e55996440919cacc7262c49c951cacc346cc5289592acbf3a0473194d0acbb10448aa565b829a4b62b2cc87727ad595e09f813523d9595666694e3199d495eb238be524ad45c66069170a92b52544c256539eee480ab28c98b110246f2b27c5ef143217ca9b1cf7b0b9a4d8c841564d931646f48e2906cac9709241228f48ac9319fc0b28980ac8f2f640e58bdaa83f2ffc605941eac8b00ec1775605930e0f741f89604ac87048c8d74fddac1a4fecb208b171fb959061f79618ac7f122cb1b563d80760c9ca5d50d38076434ab1dc40912fd4d6669f9358ac7352bc6cf56379312231c8e3563187ee58c2b16d0e92c5958d694b914cac6700fc2f5563180720bdab17d29f254958b68658f49010a07fab15c39b13820e72b14d01f068e0e0a979c50525e5589e14891c0ac4b304c11a8c14ac472fac84d8bf32999588612993e8ac3f0f6c4fd83d8ac3b04e40c1561b881a02ec1eb5619881a47be05d83daaa2354448f756178a0a4602a6cc35f0fae53641ed5615a7420f72b09d60d12fe2cac9fe8fd4ac23432c10f560f9fba58365808f7b160556c65fa8c072b61582e9d085eeac1354d466d5607930e2114b02c5a922294d66a899358ac0702ec1ec56018eda1dbc7a355ff8a0a0d1c2779027141a4172afecf452bf7026c1c955f9931223ac8e355f78d3e1a847a355f59fde08fc9f655f38a3e558a7eecfdd1fa64ff459655f18b7a2072af7cf69010e47faaf6c77d0efe17aaaf5c8bb148622f2af4c13b219d579e0b48167201555361f1954ca7a70ecc41a93d2a263143489855e5852e1434a2655e393061c1c8cf55e193061a8c8cf55df99c6444c67255dda2e6307461955db99c6549c67255d99d2a3d22aebc347278957567438214aacb0e4c4ff8394a78b407c9e2839901263d227f5c30d06060bc2aa0cfd92a8139f69088e7d23c9573e4c385a92b9d45ce92991729f2f494c92f8c0d1f2e30849318c3724d23fac840953524da336ca7f8cf124f63414ab29352a29b494c8a655d3a4a63faa930d25324c157469298f96a47b494c91e529ba4a64a6a91fd253247d3fa69298fe8ab9f261c49e90d0ab9b24bc9da55cb930e3d2480f828323c1572632090f2ab8f143404a8396a7a74f4c7a455c5850e47eaae1c3f7130d570644088ff11c556fe1cc839720de3e648fa4e8b880604840884e8d9d1a3a2c0bf511b869e0f9c88d55bd818a01248ee538fa3ca479c141938eab77139c2759572ab73053422d4e6f9cd639bc1c955b7873a39dc1c951bf931624f43eb91bea26b337489a53cf9a2634b493994ff24f64a0c82993cf20e649349248db11b3e52bca898d3f255656d68bc8d1ea6f730848b8917b26f556ce67187d319c956c684d8c1cab5f13b490255ad916a293445b55ab888a365aad4c93728d95296a528986ab4f3d6c7a555a581020382ad1c1fd03f2095c7b485ea9e7316e48d154a5a94a3ce2aa7c9871042553aad0d2e50e9e22faacfc22904462652917c5b1245d5676112814528f1566e4c284a1009e4702accc69d2791565e06880cf05e556562508984ab270d7c8dc5591a5b208948875547aa8e285c977558f813a10241c952258c664892929cc4104ae30fa93cd27924a656345dc5253a4a62f42ac6cbc3178a2ec44ef8baeab1733ec1af8cf8aa6754cc47f8984a6bb0d3c9ae51b7a36e293486755899192261c97285a71e71561e880893723cd3a5e0fb8e9703f156162e6897eab07440425c91bcab0307142199428aaff19e44c1557d810e094c0fb89e103e955ee14491faaaf326249068a3b239155de2eb85d91e8d55d64c2804f081a4702ab9c1b3035e2652ab8c877209a24b2ab7c5a1234d55b683783dcaad73d2486580852ad339e4a7994f92431559e51988e29f2725fc2048f92aacb345c6d88d2b1b3e34fca8994aeaac70d0c202955eaac32e747f08bcd179e4e1c5d79242a3f30fc48fc555f855e552aaaec95f2375556e38d85cd23515566a1990bf9a7634f48bc8d1f253d459e8b390bf12fd555e3278901116955564bf87170c464692aa9cf911f29554604381f6aa9f1d148464fcb9dbe3f2aaa6c3ed1329552e1f383dcaa935044a7355478b4e187c2f855459b5a454a9cec97f10b64e72aa1c98723c226e48f2554199da45f4a2d5539926e54e292dc9412415497e92f925b1826305460589e917fd54fe4c48939219d54f68808937299154ee71c8e3f1f4a0a442028392aa73262c8d88a3923694fee4bf8b2b27f63f4a7cdcf091e02468298bc6430276190498b817ca63f26041d283a125924c7aa18c98920e2265c4a0920ca65f14149975275a4ea50c27b9cf73286149de7b99276a2e745cc7cd4f7f9efe2f4293cd25317a550c6a1892789f9f50c46c84fd79fae4d847e78ccaaa6f3f5c66355359fae33127dfcd4f1f7d54ce48084a713014bb69768984aa1b) (q (ReplayFast.packedGroup 6 0x26c7a25353a96a4d4abc0c67913055dfe9cf8f44aedb347c68c976caefb366c6898d8b2ef7349c83f510d873a0e64145910caef330cc8b957779cea08028eccf491fde4762bbac07923bd3ace1ce95b71d655dce1488392aee300ec19382f0aedf2c5c4bf8b2b27fa48c2bb6cd2b24e64aaca7f976baa2649ecbb4d4af1b3e36c4bb3d24927c15d964c2822721963fbcbb1c28b205d5d860e784cb1e8a5d7e14891faaebb5014047839a9d9313dc764839caeb721bc9eb5759855e55349f682f2aeaf13dc27490feaa0f0abca83575590de28bc4af974aab5f0954ad7575380760c9c1795751a71a5ab2ba7d3ed2e9b0bd44d782f2ae9723a4a0e907112a222f2ba4c4f72b6d5d1e91b914cae8b21bc4c45743818602648d65357a4f652bc9ab9352ae8321bc47f93d6ae7f369c4658da8ae7b02ec9ed4fc39a2a349c85f8fc31a755cee128817aae6721bcb995377824a4ddab9cc98912924d0ab9bc1cd25f15cd69448564ab3324f4acc5733926e5212b98c09d29455cbe7a3972d8b7254b2b95c74711d625248674f39a53645f494e4f6b92fe26044c28f6b0ada216c79c54899102255ca445729a9fa5c9e94c929cae4b1cf4a3e57238f925ac2b90c3ef05d95c7e3a288a4aa3b262c49e951cad2b4374b4a571da1ba5b62b8dc66f1305411e82393a8ae0b5c145028ebaae3325fc42d85bd2351562eac592451a3e45e49525717a612443ab8ac0911e914cce671933319c95c4e2ac8621243d4e463a59390a6070d6c1f79302ae231d343e491f0a0030d6c800570f8e8e4452b7fc6a92dfd5bb651796ecae1b30a4b1a570b9e0617bab84c19523595c1e87d8e8ea71b333c4c28cb922fa4e32b82d3a107a95c0e3ab9556ae03437495656ff8b7655bab7ed0170f2d5bee16c921c9d774e841eb52ad8e8221e495650ed8e824ab2b7cd15327c14cf62d4933caddf567c10e56bd93125af4b77835f06b64ada7b5cf6b13094f3e2d085b9256943ae999903f05ea43ac17856f790c2215c83856ef930619e4b5e96ef131224dc43796f71302126c24696bd2dde2624b78846d08e211bc9e796f912b2143c04e905521da3aecb4756f9aa561f743ed8fc8a79f2604b7796bd13124f3ca9587dd0fb63f22b7bc92d0fba1f6c7e45361a076461c9b056f59d023d22b73d3851e92494e69983b31a694f3e4bf96ef0a1e5af4236846f122e072482a94cb09da13a424e898512b2143c24d848d131224dc437846708e211cc237953311c2236434186810cde5b649e78f47119222b491396b1013e494c1119322a4a7494c42287472dcd4f3e246911702764f3ab79c1cd23d95bc63eb95a8addf11bc2369312a7c7333c4c28cc319ae4f8a8ddc85f23755bb67758eef2d8d4ec69d793b0add73bac9d856e98446087ab73cf17202d5b966d88d9b2a8a4f82a40cd331a6a4e14a4090c2adc73ba477696c6adc316849d456bdad7a260ab6fc74721a15b764c48ee91dda19049f956db93121d14b1b56d98e821d4c90756bdad7a19e44c054a5aa9e5292b6bc50f0a0a43bab6ac74121a15af6b5e8989093a261434196d38d621acc86e904d0ea65522ac0c1372b014abe3a092aeada325fc38f9678a5fb095c38692fcad9f1f4c9b756cd9dde3bb487991a514364ebab65cc132c963052a0dd0f32836159cb64ca2323495b1e97288bf21121d343258f4a9ed743747b551ed826e47b2b62c35b20d55b0e4b18faaad7b11bc23696bcad83192c84456bfab1222fa99fc98b069e4cfab5ec98b06b64c4a9bfc40926fd5aee0a291d69fe70d0c7f956b9a43e00fcb434f6b930a216c7b55687ac9e5a1c2f750eb807e43aa9e4c7db27915ade3eb875526f15ad694d929cad6734cc1d78d34ad2f5a5c7a356b1930a3fdc50d91f4ad5f1f247a55247a54a562c7e1d0871a11450e36586c911694d86829907326f93dbe9269072a4a753ecaa682f4a9f73b14aa689951d6e0f72b06c35b27314f3e24d96a32d4942ce85993ceac8f591cb0694faa9d742cca75558bab165834b2392531ede4d848a18fc3248e35227cbd58b21663e5a940d0b3250145fe859917ea6a742cc9a9529dab164a728a5d6472c1a494c8a55235ac1a591c91a526bab1649aa840d58b21014506b069140a483562cb06964724a6490291ed60d2c8e48f294dd60d2c8e4a6a918d60d2c8e48c2919d60d2c8e48ca922d58b2c8e58349299244a47f5834ac59647247d3f9eb068fe6a46f5834b239236a86b5834b2394349f9b5834b238fcc9fab58347ea4fd3ac1a3f4a7f4d0b32b163fa284ed6472139406eb23960d20354966b239258a4ab591c92a8be717f94a8eac596472c1a494c9515053a166414a839d0b320e55ab6ac58d02ad57591c5f256a9ac8e2f8ab53d58b1a095a96aa6899507fa0f72b51c24d035e05fab19c6b31f915a86b50963305e95a86422855f0bd55a7e86e94e6a67b211499e569d8b521c1cb448f030bd55a2638391992d12487ab4dc5fd0c02481ab4cc97f0e3643cc849d09323515a5e851864d11695a564c2885b0ad6481ab49c96310de5a463ab88bea42b262c90a89e523555a3e1ea89c907b958ce9d09632ad1b192446495eaaa0f5534a8353518dbe4d42949cf45233600d4949568b812246bab44c03f2d0f4e84176555792c6555ab42c035018a4a4ab41cf7b24055a0601a95bd12fd) (ReplayFast.packedGroup 6 0x473c313919917d63f9460e8c392ba654d49339081165656dcba28d4722fe0d6c282953327525c728bfcbff27fa124c1f183ed094a567c84d93a1131243146c28cb9270e2c5c6cb8d1f173a36e4aa6957325aa45fc12691cf22b2433409d8627033246645d88beb2ce648dc8b9914d19823f6489a8ced2d4e5ab468b8d131a56349c93992ab29fe544c93d94af1b3e36c4924903b20a64df48399187229236b46cd8d8b286634ec69a96e729064484bb857cb89d20edc86a8f690b525f260fc89d103f544862459116a2ff0f8c1f6954d2ae60934a6d5765931243146c2850506b6261415797bd080a0f741f6907b1ef65ed44d9976322fa12942498ccf2e8a32e49c389831a8e2e74a1b92792d562c5cb0795612d522fe46cb8db90cf259245d89243213a2fd48b8909b039230a4bb28c3717fe5e24bdc95d327fa0274a9a917f19b633c4b5357c7a13a2fd2bdec9832a665ef4be3976d13114cbe0c38214aedb262c341952b2eb61db482657c793065ef4be38989247b262c440952b0d665c72be3cb172c1e5ef44c197b51a8e41f65ce943724f2495cb5595612d522fe492f898b11024674a0f926117fe5474b118c392ba63f5c4c2917d199e49a465c953519b633c4b53926b21362fac6f293871b725eacb568679271a2ec48b992432f664a52bded5332f7a41f43b5975b131141f65ce8b172c1e5584b548c292f6a4e1cbde898306b60724282907d2a66145c7688d47130a124c4c28405199e50dc93c92572d562fe492f95d1162e583c33c8bb1248642745fa9171186e574c7eb86830d02426c4228db913125d6c3b69601285e16849d48bff2b6230cc8b9953719b649949f296a724d65f1c04f809d2ade5dbc82692971bce453491e57c7a6460e64111959f1eda0ebc86a57c5a57e410291ed7912f553a2e08f8994af7b262465c8c29173a50dc93c96ab162e583cab096a917f25ef4a0f8c372ba654d45ff8e8b0a0a072484d925724be574493197450a2e3b44bda93871306351c33c86832e3a2ec4921909d2b6230cc8b98cc1226a3374b53926524d648f499197c5173a2c5c6a389832f6a4e1c6148cb921363a2cbde8bff0d065d144c4971d0cf22ec4b0795612d52490c84e95b1186645cc660943724f25aac5fc941f186e574ca9a91352d4e495c92f95d124c63374932926b247a592428281c906b65f1c5ce943724f2495cb558b172c1e5584b548bf924be30a4ae88cb924c65ef4a0f8c372ba654d45ff97b5270e260c33c8bb124864274ad88c3322e6330466e9265226a5a9c93597451d162624b8e85d11dc61a0c8628d850a0a072484d851706b63b446a38d972a6636e4245848711c60af4bdc809f013a55bc4bf8b2b2ede5b4cafb93fd2eda174418187a72e9a4cbc9d086fb0dea4482bb6d2971bce2fac8a6976d2296516cb5657c7a5be5f0abe2c3cb078a0ff4ba68ec52b3d48f62e88ee3131243146c28d971b72027c04e956f12fe2cacb6995f727fa379c5f5976d2d5a452c91e8ceeaf874c8cbe0d0fb21955ee69918399044608a4bdc959eaf7f5534ba657bd9d161414ba2835b130654cc4c4971d275317442d086a9275255bc4bf86db0db2563c7cc88b49d173b44bda93871306351c58b960f2ac25aa45ce8db9130a26cc2498e8b0a0a0724ba2835b2ec93a2e33c8bb1131243146c2943724f2495cb558bf924be30a4ae88cb924c6333c4c2917d24d2507c61b95d32a6a336c67896a724d62ffc15784050a0a072484d851706b62c5cb078d971a3e490c84e95b1186645cc9c696ad1a325eac6958de724e64aac26694ff2a265d7c93d94af1b3e36c4924903b20a63f6c7f69073230e45246d68d9b1b1650cc7e1929d2532453494b976f04c6585c04e814726465c1c8cd8e8b2b3d5d964c28405055e5ed44d997652136260c6a38b172a662624b998de7173a50dc93c92572d56583cab096a917f2497c61495d11972498c667898522fa49a49c38db90cf259245d89243213a2fd48b88c372ba654d466d8cf12d4e49acbd596ad271a45cc6198c1d1fca2fac38386992f76098c04e958f208254ec7cc8f75028e22d48cd86d71f52173490157bb92fe2cac9fe901aaf73553475f974cae3b1a04b8e8fc8af6f36e44c497ab2e66379abdac9830cf22602bd9d09d24715ec61a197afa03e4432bd6cd331a6a4e149e957ab9b2e26246c290c52ed95996b32898aad9b16ccb6657a9a2925e9e8c39072af4b1eb48d257a3973a34cc69a938524a620eca27976f252e4534bd0d2992bb64a72bcfccc319ad4f4e41d93d2af3b027c8d2579ba866330469d979999ae5e5e693979599da5ab46895793840608141c94e5d9cba3d22bc8d3e32d595b7e49b96deaf1f44647a5578d8e8e57e2997c30f0f4a4cbabc5c03524395e2628281c912fe5e240a09616a2ff26148be8ccf19722e74a1b927924ae5aac58b960f2ac25aa45fc925f18525744931926924d6347c59596472b6230cc8b9938d2d5a34648bf8d2b1bce49cc95594ff2a2649eca578d9f1b62492481d905326fa41cc8c391491b5a366c6c594331f864a7494c914d252e48e4bb78beb17621c1caf0578992fe098c04e910f043646bc96f822304520484bc3c48913295d960c59764aec726141458321205d5d964c289b30362061c0d69765044202547f797631e915e1609c8feeaf07))) (q (ReplayFast.packedGroup 6 0x47ec1ad92d1277e03048b3819b032a25fc1ed85d720de0ff40e485052b3e088496c9521260947ee7648c372ba654d466d926523f632e49878c29173a50dc93c92572d56260ca999745057a5ed401e83ef05da19e47ef96a917f2497cae892630ee21dcc4c4971d176226049c38ec9186e574ca9a974d0606333466d926528ae3b4425484ab1f8a145c1ad8d470362062c0c381ad035e50e425b84e92ae63b1c1fe83330732025495f5439adce26248628d850a2e365c68f8db92ce6342428290812eba49b467894ff2d4e49ec68b8d2b1a7e544ca578d9f1b6249249f08de709a65ccc88791d9043947ee0c0813b027204dc88b8f4511925024a408cf12d4e49ac93694ff24f607248fd84ef097a50e28fdd4570a0a32e46148b9d286e49e492b96ab17f2497cae89263270e3b2461b95d32a6a336c9328cf12d4e49ac4c4851706b6351c6dc91fb286e49e492b96ab17f2497cae892631d9230dcae9953519b6499467896a724d62624a7897332f6e53ec81396ad24863a7c676909d19ae2fd466091731866426cac78c1d12fe3f942db952d17d547ee8fd8bff18520d6c2668e9f1bce563cbd593fb2d5a490c676909d19ae56c4bd251fba43647ecb6997d107fa0e34a7b57d187b65ee47bd809f22455f3e471848b2f9b4ae44c4971d1e9e5004b9054f7ab3e4c8a8ecc3332b3d3b26a1b92792d562fe4a0f917129e22fd4a7d9749a4864272baec98919ca5024a7e9113066e232412383b508c240aab39c087231d4c3eb24930f2a6659cc15e975b131140960e681cf1e8959ce4c297b526c24c3cbda9673130553ee7e996e116595dde73a8e83293559ce768898504a654cc01e867913021a044d9849313125d6cb008f4f06b64b4420285172ce65d8c0e6813729b6061c0d792bf25f2501404084bb098a5ddc1cc530fa61e5ed44c282af130a4d861ad9396a61f592476897452f6a00f44c2898304a654cc987849326c253ec15e830705f20c2c471848b21ca4ae490e92df05d63fe481281af07f60fd44ca975d2e923b241d891d8a9f74d844c297612f6a260c9879361130a26cc768803d04a60d6c1f784050a2e5d34bb182fb06465d240c08139026e3fbc9b29672aec307342679760a6cb02fc9b25749a57e5d24ab95361930a0accbda8983261e26cc96854399a12379c68b92831a56414c69f8fdb2a263fb4a57943920e559cebb189851e8a3fe4baf8291098a40bcadb92bf1fde04e40c0530f8cf226027e0c4ef1a115ef66998d352dce0edc1d794b8af6b260cbda97bd1f824c3aa87c09907255e9661991731981451e35496e09f8354cc4c48fc12ed94de678c87fc9f830d6c4c49741130a129424989b3080a2114ab182af2ec60f741f682db07c60ba4173902f1f320a442828fc12dbe4de42d08fc89f830d6c7e0906b131221bc0d69573257e13a4bab83b5048e0734815843d119610fc8a384609f83592490e57418ed65d02987d7b51306351c58b960f261e41f29bec9e1042d4ea60e29765828e460283ec989247a41f2be5c40923364572987d6492f7a14141ad8989261e0724be58d852eca5d14bda89831a8e54cc9d4937d13065ed4bde97452eca4ea40e4835b07ce3f0420496172d1e45740a382b523353f064c1835b2f7a4c4427797b52e8a5d94be593a90a0a07244c4897f0b9a3f04341971d2da63d3c9139401013e04dc0a382151eee062c98594da9f8332e45ce943724f2495cb558b172c1e5584b548bf924be507c930926317fe4e1cb09909d2b6230e4ae99535199a336c932897f27fa2cac1f39087213626248628d851a8e365c68f95331b720f74ba6906f1db20ff476284a9095a12ac7e08fc52f4a274409c950f2b3e4c8c04f8095070a413c8898383176233940f88cf117d659ccb53923722e649ac8a68cc124da3f6494c94ff19da4a7493d96ad1a2a3f0c68c8d27286634ac6a09360af4b0f9c1ee8ed907fa3b14bd2904512fe1734988898929b6095c126825529f63db4acf902b0706232c758807f08c2031c9848f4d2da64b829becd0926fa10241319617013a563ca7b90cd1eea051cbe183991f323d5445d948325ca169c8ae919b23f20ad4b47537d99722e74a1b927924ae5aac58b960f2ac25aa45fc925f283e49849318bff2136333486293871b2e347c6dc9613213a56c461c95d32a6a336c932908126fa30a4619537da2e6330489a8cd72d4e345c695927329fe49ec614867917625dbc6668cb91a3e4a5c8a6945b2d5a344c9558d272a2652bc6cf8db1249240ec829937d20e6461c8a48dad1b36362ca198d3b2f463f0a9b0cd8b2a26366ca578dad1b3e45246d8924926c15e961f381b10316061c0d6918f25b2076ca87959ea75314144c4835b2a664ea4b8e517fa33652daaa6cce328120b3416781ad02f94d4e68f9409290233c493696a729fe345c93d8d2b26a55f2e4c4976506b65ef4bda8983080a124c252830f061a558c83d83dd1ef64e841f683e303921414acf958f2c560e4c4bf809f2f965534ab992d5049a473c313917f031e4b6438d97a52ab545febde95631a1232e45ce943724f2495cb558b172c1e5584b548bf924be5ed49c3835b2eca0c3c282958f2c2642745fa917124c2498ca71909b061a101483d8f7b13060f749d0897f07da12941f189890392124cacf962b2f9655ccaa6824d25aa) (q (ReplayFast.packedGroup 6 0x2652b62c98b0a025b12b9bc3431eda0e7294dcf591e915ee601b81809d9b5d6c4c45147a7ae26228acc25f22b140ae8cd967aa08b0fbc99090449f2f30dcae952ddaf7a4b74b73510b810a463a830c98920c2442c4c58983261e4adc49b88770d6646d43418fc91166539aa90cda7119636a2830c9891306442c4c5930f256e1acc35890dd130a128433c8980a217442cad78983261e26248309521094226147cb902b10f25b627cbc983261e442c4c490610d065924a9089d7094214047cb835b199a26144c48d47228e21e4b6c51478b9a4ff45ce943724f2495cb5586791fbe5aa45fc925f2c924b7c5d88683270e140465c8d1f1b723f24764914724c22ffc931909b03924cd497a97c316564fec04f92431b0a55bca96909d209a2facb118c291bce48e461c8c33252e574c8b9914d2a6a330494c8cdb226a335c93296a719de49acb568d191a5649cc95594ff2a2652bc94094331f864a7491f8ce319ca2c5c7e291129f2f25fc7cb8f5329ce3e6476697b92cfe4a6cb9b8f449f2f3e5c340964913ae3f24a178f4f2f723b1a91ec6990e0e480a9e9c3b927a540ae204897f0b9a0ff4341849f092214047e491470392567c991965b013e0e1496a956f09d240ac826844124353e5e0e49334af73275c15d940125365cda7e2c25321c9418698795210942261424f89d7092214048858983057a1dc41ad906108120ff44bf8fc5039256bcbdc959f0136596c0c592d509d23dc422092cf25fe064cbc555af8a2e0fb4ad74fc5a28e3f22bd1d2c329914a6e28084471d9a4b0a830ccb9173a50dc93c92572d56442c15e930f2a4212844c293f3162e583cab096a917f2497c4c18c292ba2498c1ad8d470ee61dc4666938713ae140468f8db90cf259243408fc917624b7ca1785a11d92490c61b909d2ba654d466d92651d8e2ffc84d81c92c2e56c4be1897f165630cc04f93fd2a5a41848b98d8517d64134660929b226a335c67796a72d5a49ac68c8d2b24e64aac22494ff2a2652bcbd14ec79e9e14048a386a912fe55bcb3f809f25865cdca135521930619e44c053f3807a5c82885c983261e54cc2458989221659249f9510b93164adc43b86b30d6219e447190dd2b2b56544c0559dab3a442a9f9d30f0a0226244d784891d86122c4c1953327e60d6ca90825307de3b1c86381c91f8a275c7cb849f13ae0724863835b0a020af491e849f13ae0724863835b0a024c8496196ef23b948f691e92cf25fe4ca4b7792d09f2f238c4438877247a5324a0092cf25fe4b440cd818d043a07840c04fc58cf22602a90c48b2a6654840e4898327e61dc47e485a10ba2351c15e8b9d286e49e492b96ab162e583cab096a917f2497c1ad930f0a0236142448ec31972347c6dc8449259e3f145ff941f213649849318f970942275c9c3849f266a33344bf8b2b2c2630a49fe909d186e56c4ae98c332a6a45cc66d8cc124ca44d466b96a724d65ee404f952d234e2fac35992391bce421494b8d09229a345ca2d8d2b2d5a49cc68994ff2ce248fc33c8bb0aa435d1447156ef87b6066c1fe96ee9d8f0d6c4c4848b2a6619e44c08ec70cf226041ad8771057a3f24a9092cf28720734b404ec791c6221c43c8fc91e9e3b1c0e69401259e5a02763c35b25f6500496794399f923f14a90c437086a5a028fdc40907b55ee6bdc821907fa567abd1ccb91a3e379c84292811a1250cc6898fc31a4e5e8c69d4f978cf226027e2cfc90cf2260497d96819e9e451cb408f44a84b14047a28ff928494fce9878983130a128433c8980aebb56dc76cce6529a15f3e5e696a8af9b5f34176507da8024b3aafecfa52bf954e64c588772a715b5ea40907e9d9b0d8ca87523d826e50a2bdacd3b295e50cc940508589de4212afdc3632bf54e8e7fc93a31e894c3e98797b5130648f44c45303857a5c82bb6cced2d595ed6987953313065ed4bb689889f53098c7d457b5a61e260c4c297b526065ed401e930f131622044c1919d130a3b4415783ef2e42515cba68ecd064626246a3959f0cf254acb6b8981039641f4be79322a607351c15783ef2c364fec83e9458af9f02749fd57cd85f20baa987d30f2f9a5d044c457cda61e260cbda97452f9a592465c930f2f6a5f3c15e83ef208a30a45ce943724f2495cb55930327f65584b548bf924be5744931803d05da2624862835b22d641bc6c2897f13063dec2459361199a5d346a387730ee25d141298d972a6636e433c8fc913022ec49c38ec9186e574ca9a8cdb24ca3b640c0813b0272445c4649409225a33c4b53926b03921414bae911713125b4c49b92e3125a4fcc4568fc4aebb379c87f8fc126a55f36a9988e3091600f4b2497cc9f3f3e7c9724fc58ad247c276cd7cf2f6a0af4987930327f65584b548981270e2e745d89243213a2fd41f7945726c254cc1ad916b1db212a42558fc5286e49e4b558bf9007a0bb44c490c507fa30a46c28489199a5d346a38cb91306365c68f92571b7206c40c58187035a06bcab996e709ee44ec274975d20aa59cc6848f971bce135cb9996eeaf9f5924ba297b5007a4c3c4c195332f9e3b44ba297b5007a32e4987898304a6365c68f8b9d286e49e4b5592571b721dc43b982bd07de351c17694572e9a145c2458303185226246c28ccd0cf25c74862898117623f7c7a793872d522fe492f95d124c6) (ReplayFast.packedGroup 6 0x5cce0429218b0af4c3c4c2984d30ae611424984a52e660abc4d989832a6636e4b2486810d062354bc490c51b2e45e4667898522fa32e45ce943724f2495cb558fdf2d522fe492f8b172c1e5d245fa917124c2498c9348beb1fca50e461c95d32a6a336c67896a724d6124c252903917fe48e494a9173271a5ab468c926f2e1a34fc6a395131ee649ec0e49387246e3e2c4c28beb1fbe5aa458b960f2e922fd47f2943917fe48e48bc917d199e32e45ce943724f25aac5fc91711872574ca9a8cdb19e25a9c8628d9724ae497c930926324d249ac464976b1bce255cb78893730721acc7988f2723fa57a432a92851f724fc2bb5c9850926129481c8d852ed53e2eaf58f752c2d5e264bf840d2f1148de9fe8d4717fe431458b8bb11b2e45e45ce8b2b246e34eca198fcf1b3e5d9c6d8875524924f846f389572de224dc45f8f310dee1beca0988c91186231446391bb23fa5b249da8655243e3e2c01f8efb1f655ccea99930f13066114c268bb1130a12942498b172c1e5d24c2b8fdf2d522fd45f58fe5287245f46678cb9173a50dc93c96ab17f245c461c95d32a6a336c67896a724ae497c930926324d249acb995237930a45f46678cb9246e4534a7d8d1518524a8ab99d7331bce5bfc4b190c517d6261458b93871b2e45e45ce8db91f921d5479888bf0c96231c89b975912c65bfc7e48755117e1c6c8dd86cd0b7a1c6c461896324065374387950722b66152baccb2d24665d64ad7913b1b0a5daac2ac8551039541e387870320e144ee6098c1522760904a835759930a12244d78d852ed6304c60a913b04825d62c2bc985130616a4157868130ae3dec2e6942f12fe3c9c206983d1d7643444a48988b0af262446a89830d061a04b248985261e0abcc228493094a26cca9998570e0e2524a09896329ae3d1c3aa8f27117e230c46286990e0e16a490194dd0e3a61544cb5857b0ae3c9cc2c89492bd2072438382af30b625240e48707055e58fc8e390cf11921af487992e123320fc4ba68327064260aac2dd6892b5e5a8c310861f2a0e4b9411484f92bd622947ba86bd25c20872c2cc97f081a5e22c2bd649130a0abc7e4972d12fe1034bc4576b9a8e4a548b9938d2d5a3464937970d29fe34fcbb55503908e540ab45c97f29ea5a2ab86cd2d1a2a5c34a7d5855a2b620fc3fe5853adfe5a5ac28c985308a124c25289b313064c3cb248fc92dfe5e22bb3d0c5307236c46f39766b09f0c3418183ef2e99613633c8982b0975b4cb7858499c223fb2c23c2151cea0872828d05107ad5bee16b96fa9d770fc48288ebab08b260c33c8980b0870d6cb015841b072379cbb456a1ad420bc27f5c3032d423faac1fcc1d2ccd60f61a797fcb00b6014ad8583b9a5a60ea8ecd1d9219560ee69f95131ee64d5ac0bd00925ca605c7a55839a09a5bc2c1bcf070be53dae4c0897f0e3e3daac1ac13b03ed506e4bf8eeb28353e9e1a78fa6a46b48d48b95833931223ac3a390ceb0634b9445f5695930a1d5cb4a582f92fe16f44b193af23524ef497295eb117e192c3a790f2b05b43a4277956ab0571414b8b5789aec65e22c14cf772d9325fc87996c921e9609ea8993579b2e26246c290c526ad6096b0097251e8d607e42288ef303d608e84e8fe4b04348c484d9296aed3365c862927b1b0a5da2c0fc7112a0560766f38d971312431493d928320a63f6c7f69073249a49246d88d9f1b0a52bac0dc34f2abd4e964c290dd2749461ea578d8b1b3e366c6d88dad2492461ac0cc86f1311605e3a792098e8a48229d2c9850eae4e927c6cf8d1f7d60560bf89a902f9604e7ef96a8b0235584b54580f99de5ab2b77c8eb0d021a0cb0096eeb01b173438d923cb0170abc9cb5809a2265ac2c03c50106b625fcac7829508120274b0b81d103a6466c8c99426ad3f1a0cb4f8fc89deb262c77a951cb00b545460e580387de0bdac00c98117624e1cb3a575daeba0e72bffc3432ffb0f9c1ed57fb91de1c44a1657f9a8024e7abfbc28f24414476879911d0be15fd67f7974cafe72d0c0918b40a30f40ec8a49053230e3f6c8398feca47f48fc94e8b4316824fbc6718ce50c6a549abf8c03d07f61224be657ef82764722a5cd4b91e915fb638a9202afd74dc49b057e9a2ce4b42bf3c1b123a13cd69a886c70d8a3cd2bf2d56f1e8d3ea67d4897eaa2b45ec5ff4f1993125ce478c9514af575eac8a657e3afc225244c457e1830204ec86757dfa94625fab98d73112fd5c8e3a69722afbb231c3a688beafb721bcb8e52e9a5d2445a8f7c40923dd5f562049490a17b098c8d65039855e40e485e97d52f7d528e04e82632945505e7788eeb1dde505abecc641222d5f5e6098c15283208e411a9174afab304c60a8239046a3fbab01c4092c055f4e3a98fc8ae7706bcb9d54f79f9e367abe8cf7b0b9a58ec8ae4fb7a2ce3edabd2cce30f9a3392bd5d7b3252d53ee65c8985199e45f4b9356af99c63394ad996aeaa8332e4aa057b78ad25122b94cccd2e515c2eb8585ea9d9b13dc813545b93022ec49c39232ae932e744c08bb1270e5d22a71d6ad29c6516a830ccd72ed94c3e9879061130654cc33c8981094226143b58ecca28f221c8a356818ed60af49cb8984a873426c60e559589a612f40fb53d7aa6621dc9eb86790ed65652b77d0f911c5543e204950e9d8f34cc69a83af076e))))) (q (q (q (ReplayFast.packedGroup 6 0x453494b92392e92610c9fd5541a2f25504b568d1930755c76b8e87570ee61dc4c29571d931200f4471848b2e425424a008f4f2fb554260af92b8ae1325fc131809d2e12585a7f5cfeb13113c0e061977581165dd2c1dd26f30753fae7f58ccd19722e74a1b927924ae5aacc268fdf2d522fe492f8b172c1e5d245fa917124c2498c4c1930f30ae351c5d89845270e365c8bc95331b7243147818beb1fca50e461c95d32a6a336c932950919722e74a1b927924ae5aacc268fdf2d522fe492f8b172c1e5d245fa917124c2498c7818beb1fca50e461c95d32a6a3fac6668cdb24ca260c98798571a8e1d5cc2291792a661dcc3b8984b30a62ffc84d9239252a5f648b9914d1982550494c91352d5a5a9c68c926b24de60ec768971d1f92351c3b9984b0eae1dc4c29983b1852281c28b8b17176236e48fb88d520955c764c198572a664c3cc228f030ee6612c3ab877130a6072465c8feb199a613458b8bff2136583cba48beb24725f648a692991fbe5aa45fa8fe528724a548b98cc12a825ab45ce943724f25aac5fc91711872574ca9a91352d4e34648bc925724be49849318cdb24ca49ac937971d1a8e1d5c8bc8db92ade4f3c2d8897f04c6447c46496af253a34546968d3f2a263dccc0e550991c6542424588e511d26144ad48f4f1db65bfc78786fb0dee072cb698bff1852426c91c97d9186645348b98cc32a824a6489a96ad2d4e3464935926f2d7250040a38d8529fe49ecbb38d9f295e544c69f8d2d1a2a585c595923ead731684b7f8b170eae47dcb5c92010c4643ac45f55a997d6351c9c38cb922f22e746dc98512b525bfc9e78de717fe2cb484d9239252a5f646149173229a3304aa092991b0a44d4b56923f2d4e346468a926b24de34b4a7f8d3f2a265da2825cf0f0eae1dcc3b898532c921bec37b94ed03920af43ab92012bd622fc7ba896512ba253c825826328f2085411480fb01ea03fc82083db07c655ca825c85b268246a482593bd276a1e6c7b08f1b302d47de84d8bff270e45e4596923f1a2a34b469f95131ee66072900c85b0b42072446488c721e659e430e856925ca402490085050456027499154ed908e53b2c1dd1791b7260ec6898d09069e141482e50eb90b625744a7915b132e4ed441f90eb23ed447eaf588bf12ca447ac29c96330a53c0e4c1930f30ae6114a998f032d3a61043509850b08352940e487570e0e16a4471894930a24b847a7934b2802027c0a39840ad3b54cc987898330ae1d5c7f58f0311c65424245969d0e0e16a4c228e5f2d423b5c35098509daf5294383953311c6122cc2892e12696592404f8ed6b077379cc1d5841843e08548018507112622fab4ec9490e0e16a41f889f707ce523c86a90d12d3a402444b88911e3a22fc36187ff2bee3bcc9034f03b0ae1dcc4c187712bee0af4a99930f294a1c1c3ab984525c23f249a59649013e3c0cba69841013e59243b887732bee1c1c9709038b083397c76b532f82c2057c7a24ed79d8a56bc0e496bf03be078c8ec94db1dae4cbaa1ad435229940e64d784891d860724b5f81df03c606040d8818723b23b5c10a56bf8a0a086a781c9490b520fc41f3948f2332435478188032d7d5296a6b971c9fd726244c19857061a0c0cba683e71a1232e45ce943724f2495cb55984d1fbe5aa45fc925f162e583cba48bf522e24984931917d261e3fac5f58fe5287230e4ae9953524ce4204c228493094a351c8bc94a517fe40e491c929522e6330489a96a71a2e49bcbec914d2a825ab46898d2d1a7e544c7b9984130ae1dc43d387a5261e260c18683032e9a0f9cc22953307e252940e487571f92168486a8505100e201499c95892add6106a848db930a23b6cc2057d998524a5aac4c6fb23455296b7f971c9fd70c34181974d07ce0fc4a4785a90e0e46647f58f03091626244a494a52b125f62c2bc98530ae0fbc157974d05fe5f347bd9050af9b615c01e898507de5f344c490c52a66260c24588e3055e5d34190940322fa61146678b9d286e49e492b96ab309a3f7cb548bf924be32e46cb930f1b725b2cc2b898507de26248628d85055e5d34a0197f122fa611424984a5199e2e74a1b927924ae5aacc268fdf2d522fe492f8cb91306365c98791791b7252246f38d472c824fecba48bf522e2498493192692b622614c2b930f13062624b20897f0d32258ca99972d0e3616f48dd8fc90eaa22fc46192cb24061c248ad985520e156c65ff95b1185230e461995d322e654d4660938d226a5ab4b538d1924d649bca7f927b2506414cc249073249a49246d88d9f295e544c69f8d2d1a26342404384ef04a607248ec961b2ce55b2e5f582532d962fcc8b8926124c649a4b2093fb2e923f9460e8c392ba654d466d8cf12d4e49acbb896490d06379cb78893730724f540e58f2702765f84b1092beaee3351c1298d85130a0abc1f7974d0642500c0e4982d185234246198d1722e64e34b5690b2ac3704e41005641855e0fbcb208a072c356146a848fc8b0af2624c2b8983261e5424c288681285d61464c29845094a124ca99898330ae238c245930f2a120abc7e498512dfe07242d089852b5e0abcbb893cf0dee5a84b5c832923b2188430f92e5302e57ac7ac8f7525e63fbac28c97f081a6142b3fc1612cfd615e4c2898330ae3dec2e6984513663ea2c2bd8571311) (q (ReplayFast.packedGroup 6 0xf441e48d471dc65bfc764974d17fe3e5c28181c921364764b11953522b24c8ca3c821d2ef2336c04f897f16563ddc66092652ade216c9fe8fd3226a335c82693412e925a9c91c8d852c6a4a64c0793e524de53fc94e8ce529fa549c27494f913a2441294ecd851bce4a7468a94eb1a5a4c8469f8b172a264a8cbda51d9ab3e0ce48ec55f5abea08f49f657018d025c047e4500784c6401ac28d3cf30a2140c503851713064c3c768898903923f049fd867913054fee4c089d70922456434086832c924ab485e93fb2b3e265443b932328f208747b1809f12fe3ddc42d85cd1ece46a43118625283a4f1c3b890dd209a55ba956c2bd05760ad49568fc91e9e4a5e96192fea7f7140c4eb81c922b2124485e959f132a4c8c10e84e9033653249cf809b258542f61f183db1d6e5d327e0d3cf130626142508679130161464c1930f2dfe2624c288fc10ee23f22c28d3cf13062614250867913015bfe2e896fe9f831a049568fc9285e5bfaa75cde71a2a53ac6968fc1204d41ee202907aa4d7402c8ae4fd79db63f229c7c98707ee4e3ab66d6cd12fd411e7718edb208d552676f8ee52a9149869308fd6aba357447eb5263a4c2498a7edd5d124c5414e8298fda9fc7414c7f156a7ad4e49aa9f2d6a71a315aaeb538d169eff3dfcb555279a4f25aaaae9cc392ba55aa65e796a8ace70facb39523b86b65f42adfd49b2b7d48f691e8982ae475c8c4c256dfadbe261aba1d74312fd5d5ebab898aa6071dac9815085a10a262a8b9d23d13053f7e3518982adb321ccb6c50ed8faa43b2b30d661131557feaff898aaab7556c4bf4fcb9db63f2aa86ceed2a19495e1d3850d0686101404a8297073d539e76f94e6a9a73b6ca6955319dc654c296dd2db130d43de44390f6b0af0af43bb55038e22540ac06d80d130556be24495aea67b4cf44c3566dacda2622b29cf7b2ca5489641f92249f6b459c7da514da2ce25f42ba4fb982763ee27ddcf991f753f0e7e19138ae8b52bc9405671afde50a27e0cfc12ce14f3e9e789830ba65d12c10d82122995d1698789832e8a615c4c185d1279d615e8519856a81f50cc9508d3ab04b428cc1253cfae8a4f3cba08988a79f4f3c4378988a88325fca20940ea32713bcabe56b7839e01ec0fb53cfa61e260cba293cf2d6d43be09d9832ad6f262cb5b90ef21f94f3e9e781cb2a664c3c4c19745232626146678d97173a50dc93c96ab24ae36e433c898117623f7c3419857270e26cc25284932d5230a477196ff0d423b245fc8c3717fe497cae99173187648ea8b9d6231fae30cc8b9953719b649949f296a724d661449b08d471fbe5aa4b118c3322e6094c84d8beb130a45e428b8a07217a281c28b8fdf2d52588c619917304a6426c5f5898122f2271405d80d5019a034c9fd974924724a5c8a693e32d5a3464937976721c613bc1c181fb29e6567c75f83bb2ad64afc8e857679a12344c6968d3f2a263dccbb350bda17a342468b926f2ac25ab49f1914d252e48e47ee9748aac3351c1299179217a34246898d2d1a7e544c7b99766b0a30af4bad8988a17b0fac277808707b607ec1ff959ea79f4c3c4c197452326261433c898130ae26ccab793cf013e25fc05d840d21794d3e1a783eb269d53be05d94ef2405615e34086833049464eba28983261e464c2e885d321461a04c125193ae8a464cba08988a3275d144c18d97261e54cc8c9985730a255844378988aac32e74a1b927924ae5aac58b960f2ac25aa45fc925f1e322fac5f9917124c2351c3b7876d199e21148bc8db90cf25d247e48fe52dfe50e45ff8c392136072491c95d3252a5f647eb9173229a54dc66193e319b644d4b5692652d4e3464935926f308a333c4c28d2d1a2a1414b8e86f7217645f47f5571dadfe55bc9e7881910364ce44bf58459a7e544c7b99766b0a35d6c4c45857931643f4b5b90eea327260c33c8980a1df1acc7e457679312361486294af24f6367cbb34feba9c25c9a78cc845291e46642ad8f18ae8b5d149878feb1316255c8778988acff0aecb3f570992fe102404e970923264b327f5cfeb13061744987985730a2262286fc07f21bd61361ad97cab0af4c3cc2b89831fd6174486e984d308a3dec2e681c92e1325fc2049708b09b1934b61584f83a2074ca0051fb86b647ea7f5cfeb261e260cc2b984f199a00f43ab8b9d286e49e4b55984d1fbe5aa45fc9845197254cc4c4971d308a3fac4c4898330ae00f4a9994a5057a238c245950928023d3cbed54a59306615ca998feb261e4fcc24588e30ee61dc4afb8707308a2624a5292031eee0fbcba697db2c924d2c04f9038ae3b2fac5f991712e3a2ffcb118c29187230ccae991732a6a5c8415e93030ee6447c2458489309655047688a072fb6412c1f7897f017610241ed511f97d626243b9984b1bce351c01e930309120fbc15e974d28ae5c746148fdf2d522fcc5ff8c070392426c8628d850eae2e74a1b92792d562fe465c8d9722f2495c6dc97db2ade4f3c04f85b112fe2cb405d82631fa6447cb5f974911924b94b578f551fd24764684851b22355c860e4825307de00f4471848b2e420baca8482bb056a5004805932900f648ac070922921c639ccc04897eaa83351c65c8b9d286e49e492b96ab1fbe5aa45fc925f17e645c4930926319b6499466091352d4e49ac84d83ef2a82) (ReplayFast.packedGroup 6 0x48cca8a543597fe50d28eac33123a962e671a8ff1316f01fc8ef51ad813e18248d658b59e8a43c40a5821ca30305048c0545593161aaca2a58b38a1e027487d58b1a6520fac1a183d4b15f0e648379206b15b06c402390aa9ecb1c3c4998f64b15726143ab885b240d58fe1a79592a2c34584b1f536385864d8aa1cc4092c3d4276b07925117725f3c921909d28722fac919909b2ccd40c67208e431c8a40c2c54c503204d4ac64c5893725614936984987d2499629e0c8909ea5634ac48d858a5a7425a3ac12cffd3049628ea7d929eb1430efc1c1585b9eee616ac4fd00b2cf962761f793292a5d626e82691b0aebf0d64baf589981365c32c3ec32130f962064c488ed10de6202c4bd08124d962560e49322b127051c8cd5891a19644eac47d0d9262562360e484f90452086aafac321064e57d2c45c28d06420c7ac44c1411e91621e865832f2b3d62160b192bf0355620e99483d4b103262431f88c9222d61fe132965cabeb6164afa587d8516470a8cbc263232d55ae439956ab0f742b45d8515b8e2a456ac3ccf752b5961de7cc87572ae961d6850906f07b9417e4c492e523925b6c82f5873880a013c04e826323360442c38c98b0d4624f4bf85569a19655a47a450eb92fe5a2c875586f8a1a61ba7c0d1a1144e3e02c37c2972b7161b6865812b2b3d61ae023909eadd3097cb745869824e04ac7a45867a3360f6ac32d32907b553064c587d72981618e4ca959f049e07eac30c22d27d9617e7a48fef008e0c7ac2ec263204558fe9058996ae5f3ff4b97585b9eea1a2c7ca5859848e090c7a4513b82820882a6ec2632e194bee0e692faaeb34e1cbe7577192fe013c1319770a7e31eac3d48ed6a457073c915535585864d52ab4c0812ad13cc675690caaed713f44ca4f8b82564742ba2cd151b0a3f0c69394331a82544c93b97449f3f230c4628f9eacbb13f4b2e5237a2ce013c8d1570d8a06053410a57898a0656e2a10c50328414bce5f994cda99a5de27c4c4831f113e1638d8f84a7ab3a9475591ccaee325fc2099730ac37503488651879a3e3f0c95594331f7e461a926d10f20e7011c1938fc6b09325fc02785051f520274a9d919aacfb1034b3e538d90ee527ac2ac35f272d56c63e1936ea6e722249b957f1a36629548d856cb915a5ac2a29c97f017625fc131809d0812514a828c97f23365c22799cf331e5e238ab25cc1d2ba5569e37395a72c955f36245981911c541f683e8f44ab133f4cc068b2c9d9b13a47664ed7917e28bc45d57bfaa6a5efa72fd7351f6d3afe77486411d7d6106475876b11c55a7643796ec9e37156c31085eca7c7174c9f150eb82463d22900c5cd22e548fe4bf871b27615ae61f283fd2c3d5b4e81f96b09e1f262c35589592ca1581e5239606ab5333c4b53582fb05e25fac0ed63522f6588a923c48b219d49069209246a79f5af49e7516fa2de32e28fbc1ad29b5614e3ca88e2b077094ca46575f857e5d7ac04c3ef2d1d3fa6a179172a0973b9c861554187de54bac25d7431e8941864c28ccf22fa418288fc40922bd5c86bba8f44a07350bcaf1579999825e627f6c8452b9d414e8298fecb05f216cc1752ed86b64bb291ac5b72345532e0e494cab007120cc015515acce545491a5803807a600a7e0d6bd1f814d2e7cc87572b1d4bb62049490a8373ba4a0d54b9876652e280bc985202e4bb42b49018afb734ec7df54a591e2230c8e34feb8e0617ba92dc94f24b542eea9b8cdaae3b00dc90e58458c523d2abeccd3d1f7d48a60e99228a96f3fe4a5b505992ae141c82c52958b4e20943fe558182ce560278cc4ef068e4152c13d4ff304d524628294909fbb3d1c973863d219d5d9628281d12ec955867488f48aad71d04a3e5677857259da75fc69926a21b0abb3c7072bc13f464ac96ed0e365b8c9d8569192ae5a427f1cfe31fa15bb6b769416ae0f098c04e84092e0d5ab601a90d8abf71414afd4ffb8b424342b37c5012cde3fea9f1c8450aae523a9e3c4550892485a7b1ca0b235554061579500a52f0ad415d9296a1db21e487653fb9fa6490abdfccdb255b33c4b55551ba016546a8a3c34f255f0f9cb4757b586b65ed282cc34f20b14f5e277808703f53f069e798511f824f5c4c14fc1a79e4c3c7e08983255e260c9e78985094219e44c053d7a7ae54cc42287472dde19e42d08981094207244c2876b228e4cfca9e90d0a55f4abc49b8877293e140cad781c90d021a0c33c8fc9285e41344c091230922127c4eb9159255a027c991822923b25efa957c771255d3f069e78449279e6144b6257b58a02485aa75d76d301e56cc94c94192c694e764bf856d0e4e4e72a5cc3b9075e52e2c28c46f30a155669509558a20b0d1c7b68398a53b258c3ab95aca8732fac5f98fe5287151e612981f329193b166968d3ea123102404e9090b0a326249e7898330a219e44c084a12e822612b11cbeb2466426cb1a5135acfe3d14764c1d3200d4c764b0931ca99313bca645851839261444c1930f279e3b2433c89810942261489a86791302275c25089852c46140c1e883c92e9a3b1428b8ed123b251e289ac97f2e5a5c044c45623adfe5c044c44ec9b0a230a44c18f7b19724c3c8bc93cf1b723b445ce943724f249545f5898917ee497c7ed86830cf226045d889d709424e1c2488bb9130a3334be797010a2e))) (q (ReplayFast.packedGroup 6 0x43ec8d791e91e91668628785012b594716422894311e61c3c8e2582b839260aaccfc6a30e0e4b82ccec50d2bf941964849064b337262c217851f2d8966668b3856d26b5664628e9990b32f167cb27506590c241929f3c98109324f9accacf990eae58aab1dcf7b0b9a58ecb0f5993807e17cac87c5cd2c76643acc8c40722a9393690e8e4d21555dae27b976ab31f1414886598d93165044a8e50fd9316410c87e4fa382c64eaac90d9211f45662e7d297cab31300d474859878aba1c342fa5985915a229c81b57678b9a5d9a7bfcf7f178649e4a1b8b9d13ba2f12cc1c981036a1a52cc0c98707ce213acbfc98706961f8a7d9c03f1f6549369268984b06b0dbcc1a5297829a4a5aba5ca4f2e956226c448980aa2b545484e50eb8c4e43aa83ecfa520f93f767ee8988a03719e44c14fcd9f9a406a97ec70725f95de67e69778b2fb4c1c4c1597b9f92260a7f4cfe913053afe7788ebea07340e44c1566facde262aa77cf7b29dd3f5e76f8fd6ad2b3b6cb4a59799db63f22c86d90d130d62ce4ab98b29d1f3924747585db0ba2602c56d8ad130162e60e798b8b1cf639c4c058f990e663e2c6cc8ff31b13d964258f64b0df1284c37587db0fa2612766cecd13153e167c2897e9f130ac47c457cd89065f32839d07313095296a528988a6db4db44c458038572600abdad7b513153fb67f68986ae235c444c259778cf2260aa64d4c913155c963ea9724a9131f5ca445217886e0744a145077931641dc90b5975931646f452591b0b2e724ac4c5522986ae48a28d6cf7723593e067c0897ea6bf0b149af55a78dd2569a9b9c7db26e55fee49a97faadff1f64b7f572d8fb25cb27c7cf8f1a6565c604294a6aa3f547c4c5596f8a3e0ae48a350a59dbe3b944c58957214965b67228e41289d65ae7258e47289d65a68789610a57300f495c59679eee1c6c10a5965930e0a0c1d19542aa9322044c4975b126e1a0cbc688a711525524ab84feb8c463faa98cc8f72631658e0218115022165664bf826332b1658688089392cd251d2be0d7c10441657e28584fb2ae5657680f962ab2b721dc8814e59a38639648e0595992fe02747c959579cd239b4be4595590ee598aca9c1cb220224548d555d5931221c449c92eab247648c4c34e899d125752ca8c1cb0a1e246490b594f8cde260aca6cf59215d573649995ccb29724fc4a18996b27f64fc4c359499d3e6512ca3cfef3289626ec4d898aabb3458c72b95d8b28b261481789b32385650e476905eafe35fc44c558359f620db4c1a90ceb28309fcae2593f89de07244c380872422479ca238ead2ad1578e4c186a32bc55be66d68de52df164f64c38087242264ee4c4887732015b964c48d852dc964e635d86b92c9d64de777992a9ce339ec73882169cef3a0c73b8216b26b3ec49085933844a06b48eb59319f6257a27c7cd35270a3e3ac97d573203964b628e840b07b953167ba94c4adcb362cb7255a19dde3bac48095a0b25725fc8798f4b0b6a4682c94c6a3127246f2c93c281233564967579542adcb365c86296e4b2470a04908592185862612c8fcfc9130555d64c282c32ae96476023901caaeb1274aba52058a324812a30c98709e60f0ca305695930a23fcb4a591b890652eac8cc98709de0d3c9085201a402260ac8bc1c922b164560e4959f03f9619e2069866b11342ac8b180473111559e47f886f2acd395e8b18e571f29616ec2d991393b2474ac88c7070bda17bc2ad85a525c9643e7bd83dab21b02148c2c3a723cd58661f59618a39b2614250804f239a566a9fbd3f723093b6673e8ed923c948a603e92289f4726142028fa2b2173fbcafa9909810a5f22c83cd2d24e653fc93d928320a63dbc9248db11b3e52bca899905a10e34fac81c987068a0a048f05901a20213bc8de58ff9c7e38e47fc85050725485688089392429440e4759102b1fb260c2e695e2b1f719ec4c152bba5763d22c7cc73f28f963de7cc8757072d51167539444b1eb25fc08c8403231955ee13f957a9f7b4a9c7de5779a0365de2c79cd3d28653a560a091631d2a4b6285bc28305ed51ee351947aa277089489d56a18eae2612747ce411cee3a3a8b4d1692d41399673290b6a3b3089411391d9066a0cf47a458d3810a634cbe450d38906390472190d2b1e30cacacf571dae3a3d22aa8c2532aa163be4c092bf1e92050ca3b58ed829a098c11058eb9cf6634aa5cc3b7297163a6964938eb10b0504c4258e7835a05048b158e58282407a98fc981263e407ac71c1630cf6260298fc141263d63864c08163093a62b2c6fc253219655a409c90c0b1bb0a0cb1458a9b152262a8cbc981093a013c8cb58db8a0a5132c6cc9852a663e448e091cd93ea47328f4ce811ce60e62a53c987294e47a2c69c9871d06529cc6958d7a4a226045d88bb92eb14dee5f9941f181a4deac6ace471c82024c80f8398b1a73a0c73d91e8b1a314341cf56bb9e92432cb5d58cf880a633614b95b6af1b5e344c458cb811e3d12c02d3ef2fe63d2280dd60f24a22ee4be78bf52036601484e58c9886610c49945131852a44c2a1cc35f01760fbca1c58c79b62631692493e0b187147c88358c18282089410c821703964b8294ac845252962fe4578d96b17b06c401b97e09f3f25fc9728f9f0ad23df2c5dd2e31e954de62d393790bdd580e1a19602aa2b) (q (ReplayFast.packedGroup 6 0x261414882c12381637672298dcb51326045d7919134a56a1e9bd8f96b1f31db4c7c5a85ae822612d41c62510ae4682d40c985080a4932d3fd0ff141a409ad3ed2cd201d69e688084ef1e1d61e680f97af0a1e61e29dcd3b92bb165c680f99711e91504ed3a9412a24326246998d35270a5b9ca418f5522416866d0c850534f15976252965cb4f7025473a821ab4f30d1cbd75a77b4322602c3cd10d2c5627047cc828b30f25842751c2911d4658aa9e4c93727913a5674a8980b4eb1c0c3878996a16b41c485a5a738f4a5702d38c989108a1d1c9778f1b1f1f3c8c7a5594db29a3e3aa3dc87128f54bee21b92faa4cf0facc415265a4ca499cb2a8cdaabaf1404aeb5443a88625fad36c51f34d969beb7f9824aee7013c24e91c09ff33d147fc9772b4db41bc1ad9a54b1ff104c04e829131fd490eb079242b4d73acc22d5a698b7a216c30e5a67829a682a75fc7070b52252475f5a6581ba3de2d31c1cb2405698628b851b132949aeb3f926ab4bf0d6cac75a5d930e020c1de83f323c151be4c0814d28dd696e4c48743118e67e2d2cc1d503b205e2d2bcf991dad6956959916a9d4b3a94756839ca5374fbcbf9929b226d694e5dc97ceb4a35004d27c3ef310567e6cfc8988a003147c8005a4da6e258628efc07d23bd692e2459930b47326147248e4b3471692618082eeb48f0d6c9a5587f8a3661fa982c39d072e41bc98251b7a36e26228a8c98910e64542d22c98b0a3e4b348005a439172294c45b5a4193061c6c9014f259312190479286ef0dd650748e44ea198163082737c985052e14047378ea0b47f0b7465c4e759cea3a0c1cc4ea1886e4b0c7508e5123815286a508988a3d724dc8f5566186be0d1cb305a3da1b23c62caec34332b968ee202987cb4731014ca35a3797d6426cba356eb9dce5baac40d8811e9568d609e9040b46716a42fa5121a70a494cbd692bf0076536c0bd813b224168c68b382bd052e101425087a723815bae77496eab3e32ec44c08b9d33e168be87999eea8a30b0ca285a2d8d5646f2d15d1012cd24842cd4c44933513dc68368997125e24b2758ceb11ee1525e47f949731b168a64439533089222fad13d41d2b914ebe9d79a25a5ca3b5ad11d63d2f5d659e4bf8f7d2342027ccb35079a0f2262aa50c13b294229448e55063919219248315a21931221bc9728f4b0e8657e2a9cc34306b60d7ca9c8986b43f04dca6d5a1d85224b4ad0dc50f0a0a46f2d0cc141035a672280bc9850ed6405a83ec28120f94ec646393b0b42f40044c555d9abaa187ccf753b191924ec2a16d03f126650b2cdac569336967764c2897f1dd615a4cee91f0ae1b053472b94212e1a39d4aec5a15807606c40bd5a13a0de5852a43d66d290e471c24592c0b3df1c1ccf7559b930a0a4cacd5a0bb4162602d08c70f29d93c0678091f4afbb21c4bee5a0f8c96232443788b8b41b26040a49a0b89423e5283bc98b0a0641dad04c2812e99681e0a392f8ace34404b38541ba8361a4434692e52bd561ae4c28fef094261ac9f550e5891623b48725a05aa0e53b48385a0383f607fc88090eea43313fcc75c4a522a95fd609c97f4a9e7261ca79808531d64862c22c48b11da4b7aceac32133a94ef64bf89892db6471c79190710e2a4ef4c2291a8b403122c01e82ecb3ff261c04384ef3245656eb00995aa927202ca4959fd92fe189442a91a8b3f754cc7ca59f9a38e28ac8e556678e3e506a918d2312136599acfbc215043a39d495f4e779302672473b92bea68f4d1c4bf59f5ab763b62cf9c2832e9946ee4ae872311fa46eaae4c98912925b6cae49116b37766ec4c55553aa66554a810c225204167c69c3909caf631014bd84e53908a5fec84c9198b28f26141579946ab07143cac14ea19d42394c7a254a7930e407ca5359ef8b4a593ab21c97f0086590acf6c59f0bd567ae3f0933ab3d3365cc835687b3265a1acf3d2bf203964764c081b1323951462029450b3cb10141ee59e39f62471acf0d53311fe3f1acefc66f130546164c38083230967767898f7d1e123d2ac74d8e902f5676e0a39616b3b34b94438920cae930254a4d54eb99ae5db4a758ce4ab135624ba459d7890606b490e58c79b3e49f4c6359d585060bcab72cd9f2dc9509e2869426b31300d4cc4918302f5674e4c092c93391674646595f8ac3f41bcb0f59cf92fe216c7c259cd868e407c1cf51698b5245a283cc50120f1598e4c588712cc5672e4c4886f29a942e685c8984ae4b220cb9259c99302458c4d99040b38f072486059c59ce639fc10b59bb90ee66ea857d0af1eaa3e3ace1c4092ffd670614783a3072d5766aec81431e9160ee0b1983ab37f410ca4f59bd868e46c2958c98b0fb64ac2cddc93932e966e60218f78a77f0b249df59b79ef6420c2049584b36b1f0c80c507b858641eaac9c35b2b2566ce5a190eb16814e561af8343272a261acd8d6492a6628dcc565215869e147c90a53eba7d63d22c13c8ff2d2149ce6c28d2d24e66414c1359af9ce64c8a80ac2af202966b64c3834332194df69be8214b3573b7c76d8fc8b353114c7ca54ebaeda53ac3e48ce2b34f50ccac8d0871a755cce04a97329d1b443c7469590a6b349cca7f927b1a12261c85992832eda414cad98f6f21864d62876c77121d93d8e4c58f6321fd66969608980b34725fc282809d04c6) (ReplayFast.packedGroup 6 0x2524b03933cb61b6be4d85daef16596a1e92c9a86b0233f94904925f283e6042bb3d76713056866d0c89809ee321c47b8541b8d1e506a8a0daf922815aae67996aaa7cb33cc9f256a799e65a9a932ccf127c954dea9b9264b61354dc66e5535aa6a4992d83d53519b9574e60f95d29eff3dfc5fb52319efe2fe292acf7f24a949e693c8bf6a41349e45fc4fe5a4f24952b23d6471fc948e6b2392389fc3591c5fa560fac1e3f82928d60f24a13f4e7e98fe0b097612c4c05721a3365c829e9ceeb27a64822cb8d971130d41f671e907cae1b5c344c04fcd9f9a48c29f5d3eb1309687e3869a1eb60b275c4c28fa102924dc2d6ece3d35b969f6d3e898a9cf711d473d5a478a0a691aceecee933b954567e69514b5d31414d745ad791066b5aaa9c9012aa5455620b9154ae1f5c3c4c35a83b50625fad53daa7130147b60b391ecb0ff1294c3f5a0191d66802c94d929131568ae49b9a2ab1af2204a4254a9928a52a29cac35b27294ac677192b0b2ab65544c55455a8aa262a917c7d9245d437e06190deab1319bc4c15093a12625fa8bfc35d22fd6bde8b38f7702023df2b70c7dd2dc15a567bb809f01fa4692d3fda7f1315681e0e29a06ae4b1db4b924edd9dba5a52cbccedf32f155ae3ea956ab60719bccbb9af2b5ff6bfcd819af397623dfcc099af3185257447cb9af72b12635ad81c66f1305528e20494a2b60326141578fa0a9af1f84a6b5aff8cf2260ad43d25f350d6bf61af9540b0233e5cae85a87b50e5742d7bcbf9283d453e8a78b9d286e49e4d7b981118523f6ad7bdaf718523f6ac08d14f173a50dc93c9af330223f4c59698130e4e495492f8bf724022faa8a7d14f1efe2ec43328982b5f72ffc84d925ca29f49548a78bf724be30a47ed5af99fa64942cb1c4092e0e02ec04e826332c5635e5fc8bf522e1453e5f5898318523f6cd799af7229e3f4c596871b2401453e8a798d69d432ffc84d8ea0b5ef2ffc92a909b24b96bd693c9af3a4aa2fe492f545591025152d0ec34534396bc64c19aef8e364802d76c2e919715ef6bde81b903763b1aa13d581284d6bae4389a1ab5d3143cb285ae7aae605eac25c97f081244f4021815f02c2612ad0fc25702be687a8f4c97f012647a48d75ae58fba1f6c7e48982b5c7135cc4c92c2b5c3057c0a39040b5bf19cc4c05adda5864b3ad6dd76d301e5024cb59820b03b23fcbad5233a466607286fc35121bd6b661a197d0b17338ecc5c5ad78ee251f2aa9cf912a6626048e989d92aa5616e4c08f771eea616ac1ec2af30795dcebb98984b5ab021c2779474a86b59a4cb095c31e8963ae134841b31d551d60e69474b03b6074a1a5ad3899a13541ea500d85724032b79c6811e8d6a56aa8825302723d248029a94b5976b2c2e6897ea793021ca3a5acd89fa55cad68c35b0a3e4e62d65cf7b35961734d688fa913096b4633c8980a2ab09a427e851b22a945d69f797f322ea44dad65dacb0d566b444c39acd27922622d66c5d11f916b46340942f068e3dec204915d099a23fcd6882b52c926b343a98679130259fcb798f45013262e2b79c8812de56b467bd99c2b59f0af4ce156f3a5f64cdcb7950bfa54242fab01c3eb2c056b2e33c89813596261447f88810a0a6b34d2381c926716b2e2e69acab537392cd4d5acb9ef63ea433c8980ae1349ec8c35acd9ef61734d6689851f5219e44c04fa992fe013c7d45acd92b2255c2e6897f25da17447bd9acd2e12255c2e6897f0a1e697c7cc85d1122e6b2c7e494e713115c264c38fc90cf23d4c4c092c92c920504b849476b5971dc47e45acd92ae17344bf850f34be3e6497685d1122e3decd66901f32b26b2ad66c987359a1dc47e45acd9f92539c4c45acb8cf22602d64d11305d53ef67de97a6b58f13bc4c3874113116b161ad9452b587147cc385ac1930e0d0ccb24f17930e24dc3a08f16b57f221c4409a16b2271a0c4c1546f930212840a6946f04c6013cc89570f92925c3ad5ecfb10e8e59dad5dc40522bd40ce68f9138aac30a0c2419560ab23342c4c392a12b213c367869032b573262449c88712baa3d2c51d950c9e033c049035ab79316260c2e693f4a9c74e1c4c05061a0c2538cbb65733844e0e9cb9952959ffa4a52abac97f130a55d40278fa90522466ab90cfa52e414a664c0957302c651dad22ce3f1c6e38ec4c590d93489603ebb6980f2caa4a628c3d79129f6461ab2ec2652cb96a66d4c8986b56b261cd4c9024ab87570cc91546f9302013c250946eb56712847d05ab18cde260ab70c6af2dc157c64b195f09ec3230c7b05aaf8e7e3d1ad56c3bf077655ca902c4f504aa0fa49025aab931224dca525aa98572147c23e517f9c7a38ec8bf5aa7809e415a8f6c43b23d96a9612990e2b547021c87053b7a76e17c2978c9890c7a4bc2a49c80f29256a865a18b4127de18d4aed518d92fe10248c65a9f857a0f6a7cad9131f296a76667898522fa49a2d4dce4505166732800c98b0a3e400421c8e7b887611dc81558c7a95e631a8e0d533120223fc7c890ab2382260484f8ea7257d5b966cb927b2dc93a0e7418e7b23c1671e09c99c6b5330fdccff5a97865a63c27d0c985080a3e82d4ac03701c16a4e8f1959eab372614206959ab5231acc95a55a582265692d47c9852aea0b0c206804f1d4e41d2d46c03d09060fbc15c9176b517)))) (q (q (ReplayFast.packedGroup 6 0x1b44ad65a0b8dae1b44d2395acb12b02742829894b60b2614d829a0ab6cf3bf477d9a32b3df18d4cf74e5f9df6397ad32c0d934c93ece77d866f2e6b3ed4b9a8fb2b6cb3bec2f95b63931621c4c945b31a32a6cc4bef8f492c86593adb0c97f0126046c20191ae9ce3141473858538f0e614a72fce5f1f656d7e8ca901eb6bb261414b841323996d6e06093acabff0724aff5ab983d607c4a6d4ef19de26ae2dacc4ef32e16d5e22b84591f296d566f39acb1bc955be7e486fb2add5e8ebd1898ab6a725244c45b4f92fe02449768e812319573e28790cd221d3c5e01d8f16a97f120c1f394be9e2f39047228f17257e260433c89829e2f59240c0568789060ae4b3b9686a1eb0d6c28f83dca8871c7ca2150398ce640e2d8ec87136393976d72892ca99f2c5c9fe9140af572ffc84d97aaa5fb45f495652f3a1364bcaa5ad4b53189532e6039111a1365772a03cd2b210e49bc69f8f27a9fe544cc635b2b97d66caa85fd0bf28655cc64bf84092e613efe7df9277318d6b1e8bc8d1f1a4d50ee043943aa8e7407c1a1839eaa976b2cbf859af9cfe66baccbc707332d517e0d8804723a142e64c282c321716c1e6609b06b4671c1cd19507b8a3e41ea831c98910e64832bd9d2432f6658d466689852e4e6a84b3a5591ab222622899c09922655646ac889851ea6418ca2f897f2a96517ccb7897eaa97552cbb2919aaa97261cda882bd0a3e59eaa2fc889130a1d4ca2f89832a9651ccd63920f1e4e244c48f91c7118a3d964c2906511fe5fb47b296d2a8e726143b89b509cd34e841f390d0aa9726143b888eb1e4f517c4c287531112483c1af9b51130e147c79382b92a956b1e4c28769057a517c28f8987069e0f9c79383dca8bf3ec439f8741130e0ae41a783e728be120c1768e4f358e12fc86c8e6928e56b1e7a98741130e0d3c39f945f05720f9c7d8848305da393c966851f358e14142724f27930a3c9c2b6959122ce501c444875322221dc44c25111a41e245c0b183e70572261447f96b10906444447f850507ce532c217846d117e42ac97281ad1eae3cbaa65c51f29956b6e65c8bff173a4e1cc109adb1f9a5d9e6618fd89e5f6b047a44f27930a41bc3a98f2711fe2612793c771240d501e4c288ff130a1dc44c287530a3e3c0483782b936a2261c1a7954aa0c7418cd72898706be56444c2851f057265bc1f383dd20de0ae44c18163280d418e4c1898520c6261415c95910a3e65bc1a783e707ba41bcc7d9406a0c7261c3b896d8a80f25fc38d9acb11121d4c28f93b1090623fc76b842f27555646ac88985085e501ab08c2b907de5842ac8d591130a501e28f8f19130e2624d7287712db14e9683791f0ab23260425f84d709921354ac893a5057226144bf89890ea6147ca03897f215a120c4c1871f359615b43a989891216418c444851f1e4e3cbc7ad97dd118e2464488920d2ece638c8cf813b04ae4bf4a678e5c9e5f3c9c797897f21e643d4849906f013e0f7487d93a107ce3c5cae789871e9624dc7aa90cb369e4342a03d40720de0f741f3898736a36b94b6c5b4f9ed25f229d2cee3130256444bf8ee52749564621d8f53099a613285fd0bf2b21584628f9882b1171284027840d31155c56b8a9610b69b4ca49ed58fb82da63ec4c056df908a5b7ada5c16309064b7ad54c4833551633628098ccad5f5abc8be8984a7ff262c3ef93feb69356a4b2a96a6afdb173438197eca87b02fca1e5b47a6426b4ada2c4bd098245aada1c985080a12847d0819d24996d06b079a89173964261139908a9c72ebca715b3fa55a5aacb2ad65519ad62de04d8349316d3fee4c387dd1ff5551e2e69546b67b431c7a2559b930a38fc71e93712b3566e64bf81153371396e95f8f491cb64872d9dd37d073e0504b2f558d813a4cd44f093f8ad535aa44c1552baa6624048979188ad5319bc1ad8343130e5aa4131952b0396262cb32835f26121acc1ae8359009e104c157967f1e8a4ea40a3838b25b2089cca38fef1f921d4c18f9531279d564e1ad898b11020d0c4c383592336260cb3295930a1e4ea2a95c9890686261c1ad835f2a555aa64c18343130e0d6c0a682630a1a599404e937cac1f583cbe796a92b1a490ad9cc67913053e2e95f8f8b1e913e567ca8980b66f431ca005b3592fe03842e6862721256cce8639400b66308341089040b65f440449c90feae3f3d2c972971eb65b58d4a2797b2b657608c84d95dcb65325fc5959b28aa3f410ca8f5b29a7fa3f9ad93d3872f9d6c967e79280b6471014722828b32b96c8620282af2ffd59669c397b2b1cb63949be546592fe098ca32588985226512d1dc985055e68ea8f5d35f080a0d0c1f58f4526e23d4c74e8ea325920e8c1d389830d0647acd00898310ee4134a119a1b27ba69dcc4484752f5e54cc3379403317a1e04b2c5b1f836206b4bd85b1d926e6b94a4257f7a57e5fdcd8dd2bf07560ec4ab95b19930e25248ff54dda59a5372c43c98b0a024212c78d8f10662432ac78d8f1310d6c5e904941eb62b482c41688291e956c4e92197b2b6235c9cba25b0f9302458c80e81430086407a99ecbff2136301cb2554cd826e485ab12ccb9255a5aaca048cd732d6589466097c729993f4e7e997cf2d5256349fd54e3b5f22ee4b549a89173a4feab03d607130d46467f097c7173a4644a7156078e8e) (q (ReplayFast.packedGroup 6 0xaf4a00886f0cde238c2459508b2f7523c2f9883f108e3bf4a7a90c932f63b5cb4e8f350f463d2c99388e32316265cbaa920aae975d2cd37835b12fe1024b9899a32c9d5d2e347914d25121dec8b38f77360a261438e871310de16a44bf84090e0e397cb2082af291e17ccbb1883f108e53d486492bf203a4104a998f751dae5d2c4718f2b30ad68ee4c2975b2a6664748979a3b1e9143ae28f835b12fe10243478f7722ce39c4b98809d27025194282919507920f44c4997411cbe17cc875827f050e6cecba656d38d025bfcc2dcffd2e01408e47f876b11023ddc8ca902308de616c80e88b50362143c4a597b12da54f76b969824b2f76d5c845850136360e729f1c97f08123ddca4488452e624e049f186fd0d0205941e7919933466dcab44d3f32d1148b69168987068665ec98857c5829a12847ca597bb2f6262447597c5144e48b44c383430d1e3ddc8b3893935d64f744c48877127265ec47597c50d1e18142fe8a27245a261c1a18f7722ce1dac2b481650cde4654ba095d52bb20fac9cc97050b4a5d0443b893911d656447e492b5122e261cc9e8253010e13bc7d891e7317a407ab82d92912963d9445691c902765c129eec985080a059477b8681232a5174d8f97b120823d540a395d907d64f72c49c98505220afc1cf965f328952b64bf8409068602749c09aeb295a54ecc4999d2b13323ac49c96dd12fe0274a32919535d60e64cf7901f1eaa6882cd1c97f013a4654b2199a2b60b25fc2049743360a566c99751e58da2691c45a4e7192fe1024bb2919b27015f16cbd897f245a261c95782b92ac62614ba08988b2f748b44c383430d1e2ec492a8f7722ce32e4ab183e7130a65ec30685fd0e3615a42b58b2b17fe6be45dc9b2724626c5c92f9263131256245ce938727f65f1c60397c50e362ffc9c38bb135f22ee4d938b9d27f65f1c60392552462497c65c9b1724c6261c1a19311130e558c6668cb91a8e3ddc738871b130e0f9c1a18f77029a3e5424f849102ca465484581af23ca13ac27384c32d4a6264a6694009ce3365c6c28e7102c6465443b89392ac60d0cbe887072b22120c46c8fc90b3e5a1c7d8828333c646dc972813b1eae4aea738d0c512721c6c4c390871a163ddc6dc868118526dd47cb9537198242047468cd724de53fc93d945d1a3e34ac69f9513295e367c6d8924920763f8cbd391491b5a366c6c5943320665db46718ce506820cdcc1557c593163794cdd97c5130e3ddcdab8165232a422c96481b12b8e65947a457c5af8a05948ca57c5a18a261c68f89391972421c6858d472f8a347c4c39563199a261465c90871a16351c6c28c2936ea3e5c46c953719825b748408e8d19ae50249368d2b2eda53fc73857c59b7230a4dba8f972a6e33048408e8d24da34ac69f95131ee64d5a738cd3f2066544ca1994af2dc947960d8898725924794a5382831ce24afacbdd22d130e558c4c283e706865f443478f7722ce25fc20492af2e860af415c82b5280223fc4c4886f11c64cbcd1a997b10de3d444bf8409130e0d0c7bb893933565f147bb9a3511fe25fc20489872eca535caeb9a0aaf8b5944a8f850f316647a40a397c4b2f7262cbb2996534f26114cb855d7a11606c4aeb54d79272535c9c687df32f548b69168a270bfa1814d42898936f21d1c43788eb0b522114cc389492bd21c1cb27835b2e096de64c59955244e1f6c7e45a85a45a18144c49a85245a1c6c4c4894935d221bc3478bb124aa18345959af917726c9c918925f362e32e493186050bfa289c38a87230b523ddc383835b36f2379c77a905b262641740e481e503da342498486810436361496c809b012a3dd40a395df36e250046cb835b218a21bc6a3980b07de69448b58985199a10e474e838f185223fc9348db934023e5c84088e32c121e8c9a988c911756dc62f7921f332620fc4238ef320e2521c3a087e92a5a3d1ad42c98b32aa489c3ed8fc8ae0b602cb829a84a93b4dc49cb570582c65c1406b948cb6f348b44c4894910de181430585fd144e1c5430687230b521c1c9138e5d12961a04dbc85ef243e20fc4238ef3283a52749de5b7986b6602c4c290dd36a23f22916d22d108a6de4db3897f08123ddc8b3973128ca67bcb9c5599b5ca5662dbcc97f08123ddc8b38f7b270148b634791671eee25fc2d48707245a6de48ae898b06b66dc44c49b7b0e261c7475f9b7d1dfa5c7c72f948f27425a3c157898511fe682adbec94910de25fc91687072332487c41f88471cbe41c432188ed23916dee4c4894910de459c7bb897f245a45744c59b7106b61024ba185a90d1e1c1cbb2946528025a3c9d09b670bde523c31a99431cbd5c7e4a4886f0c8623b436186e12e3d45764bf84090d1e3ddc3839167127a220472e973127025194ac9971b3166397c0b2921f232a43aadbcc97f22ce3ddc204974336f2262c1ad850122ba0314961906ab6f325fc7bb893d110239744ac958ca9eb25fc04994f5235d397e7798e5e9deb262c0e4905b03ca596a916cf7b0ba6174491d922d1de93a36d849b3eb4b3094cd46803d369669647465b778b3e17d2d19c84534656dd66149110ae0b5c147f98986ae0b0ae49ed970523316dce4c5941130e16dc64bf9a65308568d60d69a34b6df147cb3d52af86864abadb6d19b338552d693d94b4b6d71f74c385b698dae) (ReplayFast.packedGroup 6 0x261c96483e736ae571ccb292beb4b3365c93d8b9d270e32e45ff8d85295e5b946cf94331b6240ccc6294eb1b725dbc2359a589f67261420282af36426c7cbd78327344666c401d91d132265f3434080cd1f663c342f9541791fe3ddc8628987210e342c43b908b203a41046cb846f1eea36e4a0b94192c9654d4840926d36ea33047468d2b1a7e544c7b9927b318a36c46cf8d85295d45768ae921cb20b262ccaa91230fb63f229cfd74b0e363ddc9cf9905130e0f9c1ad922732ca4afac82c68f17624954ba5860d16566be45dc9b272462497c38d9b171972498c9168c291f2e54d4383866f173a4fec5ff93872f8e301cdba8cc136126d249cf8d0b1d1a261c843926f131243147bb916702ca46543408ef70a3e36e430285fd27fa289c6a3908b203a41046cb8f75028e6414a99886f0cde0594340856926d654cc383915d1d6a0af4be6921c9d6b1c1c8ae95331d6a335c66687a706064ad2c82c9852ea26c846898d2d320a544c7b9927b244a167c7e48d851ea6641c9948de7162e24e4a2e9186a44b2614157851f1b723614c838de7099a3eccd0e93290be55f1649c945ca30f60848c352b5af9a52ea9b5c5a50b3e4b949b58fc89d6b365c47f90c50e0e45746c292272bbe5db468999071bce4874be687a321ba3ad495a52279c823924c15539fae961c6c7bb9167273e489c8b38f770d1e2624ba5871b06b648b428b851b0e0e3bdc340866f02ca4e7cbe28a270bfa16a48ae91950a0a182c38a87230ad223fc912989936364afccca972f057a0f1cbe693e3055e5ac47529ac8ae5f23fc38385a922ba5cc41e491772f9a1dc4b97962b1d4a3a9cba65227930a0abcbb19227036260aa913d74b144e17f41ad8985055e5cc48b397631eee1a3c4c4871b245a145c28d87071dee1a0433781652f8a16a48ae886f232a1c54391901d20824874a998f75028e122ca8192271c8260aa913d9471e923e641488f5511764ca49729071107e4bbab98c3db1d760fbc8cc57c5af8a422cb988984a73f1c1cba58a270bfa48b433785a922ba26244a48cb90d1e2ec43068b2b173a4fec38d8bff270e6be45dc9b272f8e301cdba8cc124aa48c492f9b1724c630a47cb953536126d24862886f1eee459c0b291950d02147c6dc851b0a2e0d6c302860b0e2a1c8c6a383cd07fa0f2c20283c5273e2614666856911fe335c91399a9211606cc0d891e9257e6504966959f2cb5489e6cb98992bbe5db493292252306122cbe695031b0a1e6c3b890dd2ade489c6f390b31a123d7c3f693bca44b459c820921d1eea23fc437848b2f9a540c3cd87a311764894972515d807a664a912d22520e162667208e4930555cc60d8850523d26c6c95f828f073a4f8e876972ea3d33924c15574b931248b43478f7722ce25fc204974b13166554cdd835f23d24f8c4c397310dfa0594c4c51e992fe10248b3922d13125d2ccdd8f7732aa0d7c4c58877127246f428791e92e861a3cc59809d270251941cc86fd018a0f241e8915d130e4afc0b29041232a051cb2f9a091e895d2e4bf8409131248b43478f7722ce0d6c28f851b0d020594ba590eb2e82261481a859f2dde5804a99991d225e40749dd83c91f3a68ea9ddc987203e3da48f393bb2b764f54db05035a2ce3ddc347898906b60594ba5922d0a3e43acba0903531261c743898ef7229a15fc946928b360a21bc37e87072c9e53d40d6912f208254cc7ba96ef1dc64f44af588bd12b21b4ccbf54f59eee25fc20486fd0e0e0594ba090352c9e53d438e9b0510de6cc49d083c9078e52a47bc91ad2192048ca958ed71e925bbc7ad8ee3269220347dd5b319eee25fc20486fd0e0e5d0481a964f29ea2614d9881b1055e3aaad98cf7712fe102437e870702ca5d0481a964f29ea26141578eab1c8a6cc2db0db611e914f4646188c521924f44a54597fb2fe4d22755c985130e3d2480f828b2a863aacca25035930a261c4bf840901760abc81a589386b625fc2048e71013a51942829195312543aeba58d0b130e48b4614868f17622cb4d7c8bb9364e48c43379387173a4fecbe391711f2e0594d7986811dee147c6dc835b22ce3ddc4bf84092e8626246a38cb92cfe0f9ca9a908121d666e458b8f3d1ed216942cf8fc91b0a3d4c7a29a35295a261cdab8501211606c4ce680932b9552b66cb94ad10de261c47f8753344a3d5427794a6a95b52b49f797f32b9552b6862898522fa2ec45969af917726c9c918938727f65f1c8b88f971972333cb0492ad2ef25d4468999071bce24e4a2e94ac9e7b459c7bb868f06b619bc0b2974b337243ac4c383e712fe59fc72f898910de1a0477b86fd245a147c20497430e0e17cc2f58efd29ea3cf47db857b0afe4a248a2928d0ef666047a088e932ca4afc845901d20823dd4795886f11fe238c3d1877121ba6894a92929d1d6a65fa795d53311c6615c7a98f2b1e6613bc7a29025334252147439026b373261c1f3897f08125d0c05d99b9206a3de47ce940101b668d4ae550eb8cde059437e8989245a3ddc38391671ce23d4c7e4859f21d55d2e33781650d023bdc37e922d0a3e459c7bb89890d1e1c1c2d490eb2e962624383922d0dfa19bc0b285a91292459c7bb868f0a2e146c77b90eb1d7e1c74389886f0a3e0d6c4bf840911fe5d04b698e5f32f623fc4bf84092e86699405d803d07b6))) (q (ReplayFast.packedGroup 6 0x5cd477e91a8b64b347cadf9b251a6634d49c296b32f7a0edc855849325aa39dcd3b81471e923fbcc4e803b28be189c2f954d584c639c29acccc11a56335c9ac4e5b8a0a4bb4d2f8409013a4604131919b1d520444d3d8e5aa91f08dc99158099ef617347d45b25930a45f46678c291a8e32e4344866f17622e74c099af3270e50dcd8b92691f2e4204b04926d255a34ac69f95131ee66c94a198d3b1a4e344cba8923ba9964fec9218b2b2c822c5aa65cbff2995506ebbf941b247645caa0dd23b17fe571c68489871a8e32e46cb977f0e0e6964a0d98092b8e261c4c490ed1f91506e68f835b0a0a6afca0d897f16564ff4d7c8fe5291e15ac2b6856917622ee4d939209362e497c93194d50e0e1a8c90154d59bce43fc4c48d852202431461492031f2e57dca9a8f530e8242049c3950d29aa430c5ce926d27f653fcbe3927b180e44447468d2b1a7e544ca5793571b3e36e46d89a4527c258448a98b171b5a6b6cbbe548f8e0e5dfcd2c9abf0a0a0d6cae389870b522614157840526c20f74db293a12142480ca4786a31de643fcafb898922021d0497299431cd23bec796868d0d2222eaa0dc50506b66964d2f99db2406613474f932c9f571d5c47f88bf1e3e3eaab05d3872f8d60261ad9808a11f6be47e99b27173a2ee48478bb0b013261415795c7130e1c1cbbf85a9301225fcb059341131221bca0d8949080a4d841ee9b652742650ca479b539de63beab05d06f0bfe0f748b5960ab013261415795c7130e1c1cbbf85a92d1e60249d08ef324061a7cafb9b531ffa43443a08988ab8f571c2e886a12efe1c1c90155c7ab8e512cae386991a8e32e4bbf870722ce6b6428f99771b7230a491e980d361a1a0477b866f1f922ec47bd9b5512fe2cb48518b9d30266bcc72f983d270e4fec9048985199a5f1c47f90dd0ea645c44718ed71f2e54d4b04908708122624b7688911126223c464920f1b0a4d4477e95b31e0256a44048d1f24da53fcbb495131a7e34ac9568d0b0b521facbef85e8a897262ca258f0ea253484c8385351a6a244a2d6cdad92b8e5dfc8b955c7a2ce571c7bd85cd12fe098c9bf55c7aefe1c1cae38bff1a8e32e46cb977f0e0e459c81988ff210e6964786851f0a2e146c6dc8c2924063bdc344866f0d023f2435190a317626bcc5ce981321ba3d4c3a98de711c64e1cbe68165286e4824a0f8f972a6a2624862932711d23614b9b97652cfe466cc5b8f44ae6f25fc5958a1b27f65f1c6039b7519826c24da4973712fe23fc8dd93411f3e22fc4a7881b22a15cde68f973724da3334a7f8cd724f663146d88d9f295e544c69f8d2b367e4f94685976d29d625243a0976f2a1a3f14a044f0d8e0e5dfc1a792030d464c42ae3c98b0d46480ab9bc2af080a5cdad2cc1cb2405662e8a39765056a0aeccc557d7ab7655cc27c90fea2a34ed48495033869e2ffc1f38d471972365cbbf8707130a333c157917d1852480c3518de73642421caf985051b721a243378fc917622e74d7998131ea64e1c0b2943724d24824a0f8f972c1256a4b9a897f16564ff49fd97c7180e4444ba8926524de40cc4c48d85218a641c6898d0b129255ac46a86bd22a140ce9c38b9d130a2ffc68f9b1f1a564aaca898f73364a50cc8198fc329f6608458b803d01ae05ec4c494db0916252409d9150ae6b5d94c335943931221bcca157378a0a58f4d0c9b1f04be42ac18784932e6d3bee77d9734a82f400cc4a4fb383961a64afb856b2c2e25faa5cc2632cf145ee99e917b2c956216c428f48a7bb051c7ca533daf8e4cf2c82cc0722215dfe37d922cab7f25fcced9848b3ef3d14997814733ee4102dbbc68121f944a68948f4aa0475db49f25aaf919267e2c9ad9f9220264d29a7d329269d644643788eb0e0e17b4ccb99111de667e43409aaeb07b1034c1e5a33856a4b4ac52d4c730cd3c766cb927b318a36c46cf94af2a2634fc69593e52eda50243208f1cb0136024c525a4392c641c43aa88bf34863dd4aa9539f85060baa8fed0bb25f93a366608e8cb14b62942f5528fa51e47f2d6bc7d535ad532ebe394caae975f1cc114f1d9e3a1b0adb2cefd36c948b63479167245a2624ba585fd273e0594d19898720462624916974b273e0594d19868f1eee459c8ca85fd144e147c28d9741130a21bc4c3834307ce0abcdbb9533330e6782811c98b33766d8c287894b2ff60d0c51387150e463ddc811886f2a6611bcdbb50239f2a40740a39b1f2592261447f97410ed640fc23c8475204656fc7cc999501364b4c1e6977eb30f4074cfac2d5064667d2dbbc7072eb65bbcc29878336ed68ceba58a27273e17f4d19803f1de616a4422998713121c1cb27922d0d1e3ddc8b3990506b621bc8ca894935d21d1c42285a911d6147c28b851b2e821a044c293dd080a6554d8f81b129725c3ac82c86f0d026632a5cd4b9331d6556bf080df01ae0abc1ed539f82ca2624ba58a270bfa4e7c4c5995506be3ddc3029905130e21dc49c9a1b33761a3c3839167232a3ecc3478f772e961c6c8b3922d1312289c9cf898b32aa0d7c3029905130e56248628bff270e18345958bb135f22ee4d938b9d27f65f1c60390871a1621dc49c9a1b3376347c6f292552462497cd8b8cb924c6351c2b49417363e06c466697d72c9654d4840926d18526dd46608e8d1a5634fca898f7334b2) (q (ReplayFast.packedGroup 6 0x4eaacddc98b0d4666ea9c7c98b12b26d8ad56daad271d6ad64c381cd1fe26ad2b17c9871a16421cb174fb3930e55ccadd92bf01060f0c8f353e3a83a67e2b91c03d130a23fc4709722a78f139c96a5079a2ee4afabdad43f1e8964e6c9c97b49ec323dc4728f609ec70a04d005723af9a059417682ef22ee3ec4b915809826a6052d24d7cd34915c8ea8697231e963d5c95f921ca7274ca49c95011893210bcd54532d8f4e1ebc4715abfac16301aa77c69929dd5a4e47f9692b4b3027c84951a98e021c4c36e9212b553058cd54539ba73646a2d18d7f92585571ed9b9882a47b06cc96a551daa3a459c91e551daa3a607cbbf95c734620d6c3839a59357e4cb4351901130123d8a996c7072405571e1ad981f2a3a459c65c95c703961a64351869f265a4cd483c8f63278e2ffc6f3888708a625fc59589891b0a36e48809b0127fa15ac2b4856d27c66be47d98bb11a8e347c9c38f950e82099412f950d339630a484790c3173a6044904941f27f64cf4a65953519826c24da4926d29fe64e458b9adb30423f649f28d2b1a7e544ca57928128663f0c69d8d271a263424ab184eb09ce5ca2c04c98922025d6c455978cb27310dcd9b9044ab8f5dfc3839202b5676acc4c2551daa3a459cae38f7b0b9a64e2ae3d77f0e0e480ad18c76b34622612a8ed81f0a061a8c4c3834f20b9607ec0f9167247946fe4c58957237d48f62e68f7b3271607ebbf8707303e48f4bbf87072a3a262c3519202aa3b607ca8e95c730122114db385a92efe1c1c8b39a590a0a0d6cd5f93bf294615ac90186a32bee4cb4d2290ff1ea61cf423b89892e72440480092672bf25c3c776861f1e2a424a9dfc707108a16a49df92ef2e714efe0b1835b0e0e25fcc9c93bf018643649969202a947528c4bf581fab8e5474ba08988b163262c440868133566632a8ed77f0e0e547491e980931622614bbf87072b8e19bc0b29809303e2114db385a922ce696490191730d023bdc34486a11f6a428cc1296010af656fc98c928713125ce44a4975b1dda187cc19953311fa660c35a93632426462cb8758b193166dacc3887db1f9148f628f923d24055476c04951d2efe6024ae387070a0a69641ad9abf24061a8c87f91010d7a60caa8ec98b1102547477b868128216cbe340998ca83708bc8e75809a2ce60242e68f7b327159e615c92aeb01360244c586a32efe1c1c901545186120c34d57d8ad32b960268b398091ef61734c9c51dba2ce3dd434691dab01360244c383472b8e1414d57898928a2147cb3c856b1436506c0e586a30d424cb4afb9b2f348a4b9c21c873f2a1a23fc80b847731623bbaa0dd77f0e0e480ab3cdaaf0a3e1c1c4c383472efe459c4bf99390186031486c932d24054d56c119110a8a314144c38347355e147c383977f131263eca28849d22ce60242b690ab363e4d54b3c54518a3e25fc7d480c3018a43649969202b55f571cc049741131164e64bf8409270160264c298093272147cd578987068e4cb444395c7130a64e4a2886a303961a642829a7f131244048b388eb34b6506c8d790f32c1a6442c9cdaaf0d321414350869f130a261c1a395c72efe459cb00898911d621bcbad868902ca696ca9988fd1f9242ac7a9873f363e67e4a3e88c910122044a6a90f3327246a4bb29a4ca9ab53544bf51af8a0a25fcbb8809d0826098c8c091af353667bccd7948b3441654e7cc9a24acf31c1c9015aaf930a6abc7bd85cd1f516abebbf870724054d8e2829b1f215540f6c078d12b49b48a4d2653bf85924efcade80c5007e40f42f54ef19dd23bc2d93cbb9364d4d56ae388eb10de5d04d2d834f2efe0b0c9aa93630ad610e421d95f72cfa1cfcd579678a6c74d548dd95c7069e0b0c9b1977f32a668bc202916aa6ab571c0b1834f0586455c24e93630d46072c8b3897f26aa103413198772d1e420cb0a921907d2030c06299112fae4364b45940b32a24704ad659398e0e593c35f9a2f90de23acd2d941b21e61c1cd1799113272593c975884b108255e435b8eff22513bbe7779a2ea817459c7ba868d28153bee8b38687036a42aaa0dcee91dda4baa91ec6a31315571eae38987247a5dfc383941b0d421744901523d93161a8c440893d36d646c43ed8fc8a8375dfc8b3941b247a60347bd897f08124e064bf82632701506e340916728361734a17897f1ea65352a0dc7072efe506c3408efb21ba23fc5ff8c290a3e36e450395c7130e34246a38cb91b2e459c9019a630d463bdc344866f1f92379c8518bb1173a604cd798f53270e0594be69437362e3e5ca9a908126b2571c68487072efe1a243379af3197230a45ce943730266c5c7cb9535210205949c38bb124061a8c6f38ef734c61a0428f8db90a36145c4c38d471b2e459c157923b0a0a3ff4d6b8fb130a245a4855832306424afcab98095291d48ee68f95bf0ad226246c290c512921d04a8690c324da53fc93d98c51b62367ca5795131a7e34ac91d8e8ca6b33334b04935921da26229accd1f1312361486289490e8254349ac99db1cb54d6659593fb299658949ac4efb930a60248b38985055e1014bb185050e0e5dfca0d86810a3e36e428d8517140e571c4c385a91a12480cd3186a31dee1a243378fc91bce428c77d8f5302ca6c944c28f53055e261c2d48ffd131225243a0950d363239a440088072012) (ReplayFast.packedGroup 6 0x3ed4acc897f013a098c38386a303623e4c0218f7b2b2651acac7919f0d0205340a3913d36e650449e78e9b20a13ed67da908f30e147964c399bd07ce6b3c957956531aa0e6487d990f2d060e841d292c9233e47944bf82630076010c89e921d28ca3b0c76884891d1547967a491e508ae639ac58c985131224e43519aeb1e7e1c1c47f8881270219e4ae093272f9a23a4c5885cd333e42644c399bd07ce662c4c288ff2f9a06c401d921cb317662c7ac81ad31ce6bfc903906f22ba1a8c3079202a2bb45744c2885720ca23fc44084572fda42d28aed565073a027c1d4915d130a23fcb4d9202a2bb215c2e6906513121c1c44086a322ba46942cf87151f923dc4b7b906d1e5245843609430b16326144c488810cf223fc49c86a335d64e044bf8263013a62c4cde98af341623fcbe692deb417407c0a098e72b1e115cd059acb271e4df2d05c09d12721a8cd75870734164e3cc6058b1930a2624ae08987316261147da598b930e407cc57809535823d2284cc5cd2b8223a4440932712721c1c35185a91cba42642f7883f2fda41b2d05d20334164604269998aa3cb102404e834311fe686c1cc901f31821b5c8f28f0eb5ff1734383874d0ea643cc7e4859f22b962bec578984a2473ed4db58fc89f6b25fc204809d04c62204351893d343656641ad90fb30553cfe4c288ff11024e043518f3f1f6a0af43b5877107de1dcc9d28989260625fc1a1893935d6122c2e68fc922466bfc7ab8095074e020c8c298f707324784c81906f1f62678c8f891b725ca04ec7cd8f112cc643dc26184bd258a693ad7fd3811e7e26147da87730ed64c0c9d2897f13121dc42458fc92246342c5ce943716563f4c90493870cf22ec49fd97c722e21734ccf89392dba4314d7f8d851972351c8438881199a1a8c68f953f1c86392c0d698e72ca2392c72185cd333e6034c1556519e1e59445ff933d2a6a5824840926d29fe52caa9fd3811e7e26147da87730ed64c0c9d2897f13121dc47e491231a162e74a1b8b2b1fa648249c3867917624fecbe3917112726bfc6c28cb91a8e421c6668d1f2bbe49a4840926d29fe54fc4c28f3f1f6a36146a390871a3e4e043b9876b26064e944bf89890ee23f248918d0b199a6bfcaef9269210249b4a7f8b9d286e2cac7e99209270e19e45d893fb2f8e45c47a785cd333e431465c83ef057a36e4614980d1f2e532cb048cc13396335c695976d1a7e44e4a899433295e362c93e8da11b62492481d90532f4e45246d68d9b1b2e6704da394cd257e3d24a1f8f15211554fe7878bff267a301cb04953ea967342c6c28d1f185258946958d3f2a2652bc93e94b31b2e62fcad591c902765aea891c5cd130a23fc34089891272122cb6e90650d466bac1a187072b325044a819123223262ec04f92cb24063d5430398c1203e63dc8f887cf224e3dc27dacf3f130a23fc44093810d46262449c9aeb337a3ed49c08f3f13121a8c49c9aeb130a2204cde8ef71f5e17344c290650d46220449c99bd2b8200f4d75848b335623fc34087071cba504490e894b36a24b249659203283a55bc42b809f31ee481a7d7d5c1007a122c1f59ac1257e487279fc707173a50dc9c38985110233349c086a31b72347c4c38d092b3224f45ff9a1b1e7e0af43b5877107de351c65c9aff131236148ff90c509165b747e486790ba26dac3ee91231762604cccf8faf013e4824a0f8c2912fe2cac7cb952327f654d4b0496af2c4a532c8408d2b198249c466b94ff2eda344c9558d272a2652bc93e98c1290234eca198d8b1b4236c4924903b20a65e9c8a48dad1b36365c0a6937c9e7f22043518987127a39744a58953343626142d487072702570434099ab3162122ca089acb06b6480c4c4803d36a24874ab781ad28a64b2c303941d203220fc79f90d4a74b02ecd67553f9bca342c4c289892e82421c65c8d85199a36e468f95df255a34ac69f9513295e4a04a1991392eda335cdba8cc0a6070af43518881131224e4cde803d35d6261447f930329763ec4a86953f1c8e02541d3912d274954fe01e93031f620fdc15e9177257e51a446a953e9f6b02541d398ae9def261447f97cd007a514c0d6921cb15f63dcc574faf817647ea8ffc98507de0af444086a3131224e401e9aeb26060bbc7d8950d243a06b48c1912d012a1a044c28773130e23fc86e9b732822168c1ad91ff07724e96c7b93a5073167062868e451c960a3c1d199c1260b41bccae59c1931221dc49c85cd0e0e0f9c1a186a31eb60a3cce09305013e1c8cd418f8121e619047928faf32c93c560208f44ae1f187c2d68f80a1ff43c4be05079a0f24872d22c09d0a1a537414a9a5eb61f4b249018f7702ca6c3ac63cd97318d66f61a999bca45b12447b64f7da0de3df2bf0d66b2fc15a7e340969ea0c3330c66b9060ad6b45bcb5a53818d464e0491687070b9a480a9e2c34308124f12bf1db231e915dde04a97771ff2074c99158e9930e00f4c7458bb91fe24f444086a309165f34b6e96db31764372987d98f280a6c6aa96d4112a5952ce6dc8de5318a351ca595b01930a1284d805a15836262b4d0a930f09163ec4bf1538192fe10248b386a3245a1c1cb419380a77f30541158c12b6cf392c72495deae533b9c77496aeb5b7390472195dea11f1f6c3ee8fc8b3974ab48b78e8cb193120c15c93db3192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d8c4c457e3b16210147218047333e3914cd981b12eee5f8c58b92511fca1c1c9c38f3f0d4636e4337867933622e74c098bb1355e41049219209028e5f1c92f91712e125d0c4c485cd1eaa23acaec5743808e10144bf8fa928ca5d0c8cd8e6326e26222b84cd471b2e6b6c7218e41080a421c9c38ccf1a3e32e4d90803b064e651c9318f7b1852517c7cc926924063e5c7c389891b0a5824bbc90c536d256a4ba88bff24da4994c1094ff1a565c22ccfc2632b0a667abf1d8b12eee5dc433c86a30e0e05942e692e134ee22041f58343080a1a0434197e3131262c4bbb83430d461c1cbb881650cde19e42e692e135d210141f581b1008e41040a380373362220449c88eb055e5bbccaa83db30ca3d3c7d880d723d65d7abf1da192f625f8ccc6958323096ba6c5897772ee219e4351870702ca17349709a7711020fac1a19ae9055e2624cf3893935d66724bd88147313a0a04a015aaf880a128414b9aaeb5d300f40b286830cf219bc340977731621a8c49e941135d22204db9954b337a1014d8f82af2abe13342699a1d313a051c97b99c9026a3ddcbd892c734295ddebbb89870b5262c479f95e30b9a1c1c351893d110239743408683282256647298fed2bda4c62accc9872b3262c479f95e30b9a667cbbb86810d066dcc15786a302ca19e4d3b8fb5080a24f44408e5d1296254cd748989344e466441f93a1108e0f74bf684d3283a41c4d3d99f91fde624aa96cfef28be3d22c49cfb12e995ddec5886a31e7e578c0b285cd333e19e4d3b89871f6a566449e9ae90d021a0cdb9935f080a5504bbb80bf34f6651c14582911e92011ccfb5777880a4b340e882912eee651ad1cc28b3471578e4c3959912fe3ea402782631ef6578c340868302ca624cdb94f3f8d46220479f9a1b1272262279fcf3f2a5a62c435181650cf210147c985cd333e69dca289381363e5ec4ce48047315a3dd40a690990606027c04e9a8334465fb4bfd876b11024c6c2e6906511fe429c4cb906d117a4f7c46890f3332d688ebd88343080a688c01d848b28be69cc3138f809e7f19bca9685cd333e62c433c86a302ca22047c98f3f33ce4e047b69a1b127226227b6da7706861014bd88047315a00dc84c84a509260c0c187809f013a517cb15862702523db47c0825b2cd669cacf3c3eb06866c7c0d881ad2b064614bf1552d9f262204c5886a312fe3ea40278263013a3decaf181652132686c49c8988a1334f64d8f830f20393e4e4c389890e0e1a8cc588f9302ca3cfc2e692e10cf2220449e9a1b21321dcc7da84052b321a04a969b73013e07241c990fb34f60c4418799e69e7f2624c588f931e7e1a8c2e6870725c23ed4440893d34364f7404f952d8d021a0ca08952d2fa65a7a9eec3ef080a54ec1c98311061e19e49ee98649e7f0abcc584f938d46220449e9a1b2b3225fc027809d2a761a0434194d536e54ade1ad835f256d513628682972d525132c58d71b02ca2614c5887711f26167c7e44f939b0a2614c588d471f26421c68f93811e7e0af44c4974123ca17341f3978f27c6342c5ce8b172c1e4e1ca1b92090cf22ec492197c722e224e43519aeb333e2204cde9b5f2f7645ec65c8ccd2c122cac9fe980d17fe3f34ce58d2b1a7e544ca578cc119ae3f9492f92632a6a420493694ff218a1c1c6dc98c1013e026c04a907924fa361468f80353326187caed976d227250cc9408d8b1bca36846d892492076414cbd391491b5a366c6cb94cd35c65ed283cd07909165b747538e4b035a639ca598e4b305552cea599928b1834e044c2898931620af43b8974123ca1a8c44089391f2666f42e683e735d619e4ccf978f36be603479f870711fe630480f839931ee41bc8f88e57130a62c43b88fc92f1e1a8c383898912726bac4c29741316247942e6999f27020af44408f93337a0f9c33c9b5f301a630480f8397288a3d24c7b88ff199a32e45d88f3f162e2e749c38b2b27fa2ffc7e68cc119ae36146a390871a3e4f8c68594371fca583c904925f24865f1c8b892632f7645eca9a908124da53fcb0497ed20ca43146dc982b1bca598cc948f1d1e22252c45793f935065074cf18e829d4f3d247ad828321e65d347c08ea72609395e24589af2dba3f24896970f05e63ec4cf1963725ca43ccc1b5b5f813a1024d67839901ee6d7a9f1c6a31102262449c85cd20ca39744a59a27233220fc3f788472fda41c49f1578f9b0a2614c588d471f26421c68f89892e821dc48f2978f1a1633345ce94371fca3cfc58b960f2412497c65c93870cf22ec492197c722e2498cd6d9269210249b4a7f90c50d464e04383893935d62204cde81b10076395c4c288ff00864d2cd6780e92d064744307834123e1395ebdd917b2c124ab46958d3f2a2652bc93e8b2b0b9a667c9fe82bd1b723f247a7980d17fe3f346608cd72eda44e4a1992811b1637946d08db1249240ec82997a7229236b46cd8d97029a422c72b8041299a1124bda4f93930a2624c5891e50b9a41943b889391e7e1c1c44086a3130e39744a59a27243e466441f88472fda507483696dd1f925b6c88c8f4b1e0e3c147b05a279312187c31086250c464b94d134fb586b60d7cc38578f931224e444086a31eaa06c401d921d09165b747e496db2f1d47963b982bd12721a8cd758707110225fc131809d0812479449c86a335d6) (q (ReplayFast.packedGroup 6 0x499447f98db028206b4d3b92e10d3e1a843418f4721ba1d0447190e503be079c35e91d71196418ac6dcbb1080a0d6c15792ab22fa61fc6a38505270e501cc6d8b2b30423f64bb69a192a2652bc93e98c51b62367c6cb84a1052e42acafd985f009a3a949d158db809e636cba2c30f2155686668f9a18a4cb2e74a1b960f362e3e5c9c39243299632e4c08953519826c24da4965517fe39c49fe85cd30120abcbf1898b06b610146a38de71b72347cba892651a565d14a7d9821165663fc8cd98730c4e5cc2955c3ed0a2e0f72cedcd47286e583cd8b8f97270e2ec492194cb302254d46609b0936925954a7f8bff06b610142828d1f03a2676c59598211fb25db49328d2b2556544ca57927d318a36c46cf8d9709420a5c21b965730de62b4759572bae566024bf1898b06b610142828e7135de0724cb3572b82ca39c42e687071312252443787472e5619e447592ef04a61af4c5e92e122196726d3b940733914bbe73885cd108a1c1c97785a9268a5ce2a26cd9730425134595510dae825f8c4c5835b301210142829a771e9244341458eaf055e6512a03c1b1280d69aea1b9b171f2e333c65c9609176214149c38d1f028e0744ced8b2b27f6532cba88cc12caa4994a7f8d2b2556544ca57927d318a36c46cf8d9709420a5c21b9657315a69aacb3c0951cea4c8aa03db1b221939c6bf1898b0a0a60244bf8fa9009e098cc7f8f7b289a6124d2f8e71028e3e648b989892aa66da2d0cd2ab24ca34aab2acd1f24e249b469590871a123a32932d2652caa4f92a51cb430c762d02d1ac15f346960263379808b00b6da48b958099b0a26245ce9437270e30a466689852fc6379c4c58db91a3e5d048628cb93012261c6859087300a528c33c93fd1762604cd799b171f2e54d4b04908124da6864c048987210e347c68594a30cf26bcc4c289892e8232e46148b9d286e6014c099b171f2e54d4840926d199a58245d890c51b0a5f8c6f3898b1b72351cc0394ff16564feca039513295e49f4c628db11b3e659c6cb5a19962e490ca658cc12eee34ac69f92771a8e6864a8998c6a9476014c048987210e342c4c289892e8232e486297e313160d6c6c28b9d286e30a42828ccd1bce36e468f897f165a528c131809d081269147e98b1721f63f546cb9811362e33047cb8cd7226254d4b0497772d4e44e4695926f1f7d6016c048987210e342c4c289892e8232e486297e313160d6c6c28b9d286e4e1c6148505199a379c6dc8d1f35de5e044bf8b2d29462ec4c099af3013a1024d2f93fb162e482487d97c7300a45c46608f9719ae54d4b0497772d4e34ac9378d3f24ee351ca8994af24fa63146d88d9f1b2e11440e49084b01326144c49741197243145ce9437270e30a4bf1898b0a0a33346f38db91a3e602433c9aef27fa2ec4c099af317fe6c5c6a38f972a6a5824d88898513125d0465c8ccd18522e74a1b98090cf2604cd779b171f2e5824d7995351a8e2ec48628d85270e5f8c6f3898b1b72347cb9f898513125d04c049aef0b9a5f8c0a6803d07de23fc383898b06b614140e495af218e094c97a9939252e059498a851b090e5f343b887732bee4b84a1081e52b3e5e8c1fe80c1353d5cfe6cb980716564feca658cc136925cfc6849087280e49b47935b11962e490ca658cc1369268646cb973f1a12421c9369b1130422cacd2f967f2eca072486f90851d3e3d12d0cccd7162e2ffc5d893870a0a347c0a69a1916565dbcc1094eb27ca34ac93897452e4e5394a749adb36ce0724ad792f53056432caef92bf25aa04e422f91d6a80f421c66693872996330466b898b06b6141468f81c92b5e094c82e84ef010e34fc28d8d2b27ca5db467191d92646080404a81392bbd601e1ad9765366662c2c04c989129216a44c297411972431438397e313160d6c6c28b9d286e3f946148505199a379c6dc8d1f12fe2cb4c04980704c60274204967f1fa62c5c6cb90fb2412497c7ed94072fc6262c282835b12fe102404e90fb130a4d2c13188ff0e0e1a64db486811fd25a0c7a99959369e4b3489d8f48a80f6c5c7cb8fd52a6e42ec6a38cc136925cfc66b91311a124f94a035131999a335cbb69adb305563a64c383e706b6431ccff943b09de4cbcc745807829a0d6c282897f300e098c04e84092cfe1a6489892cd31da400c09d81df1e2e43facb3c03d07de17340a6898b06b614140e490c7010e094c84292fb252e10d4990986501c241bc313996702ca459cd185a45acfe6912a51c9852e8200f447f835b0a0a25fca519ac504c602749d2934b08124bb4b019167035a5f347fb83a50a36145c0b29815288204d419f9b3329755cfe6c28ccd1a3e3304bbb8cd71a5642cc938976d29fe5cfac04c98511fe5f8c4c5835b0a0a25fcd6281ad31620af4d9997cd02be6022b2bc4372cad6c466c294ff1982335c68f906127ca34acd88973f9b0a2624d6d97292e7e52d2c74c2e531d1590e4bf8409013a098ccac96431ef6593ad0cc50504c6697cd0c9a449fab2e747e9809d04c64e1c614850529960724c028fd5042a46040cb99b2b00b2e745d88263270e30a40e497792276601279fd2df30553efe69f8fbea267030c8995a1980926d5ac58c3ef23dd63a612998e8a96b5eb4a5a5777999a261485d99caafc70594bf1999f2eee0d0cc5884050cf269dcd0c97af0a1e) (ReplayFast.packedGroup 6 0x42c47bb977f227e4f9c286814d355e06c44c293c5361e670495f5b0fb38a5ccaac6c2632b19667eccf9b0f2e560d0c1f3963ab33f261cb21972b20226cbe46f8683365d6c3e4bf83430812590cb95999b09321a8c383919f361e02749115643ae560ae4ccd86a30e0e30a4b218cb9333e261c1a183e7321e467c9018f7720ae42c4ac48d47130e421c68f8d0b162e49447f28bb117725d64904925f1fb66c5c7cb9535210249b46c294ff131224e43519aeb218a21c45ff972b05720d0c1f3990f02c6607c3838b9d270e4a4492194cb130a33346608e8d1a5634fca8994af2ede5cac4c3929106860ae420492af013a147428c839907423d0abb7d76f29d644e4a1996e51bca564487a88dd11c223647e4906f240e4064b6e859f2e1e1d3487998371e95415eccd86a30e0e5cac15c999f130e0d0c1f3990f233e480c7bb816312fe1024cb792af0a3a14644c4887136c6143c04e905707320e84b8d8f43930e2614b9588ff08de6d2c7a1599fac86666c3518707333e173496592030d4624f44c488711cba252c391972b0572120c4c485cd11b2689ca81968923323ec441f907133f1667eccd893d0b521a8c383897f131221c4d8e999f0cd24c0432194173319667eccd8989363a667c4bf84091f6a1a8c49e88711cba62cc79f9b6b30e21f6c7e44f3fae56120c0b18f3eac87666c35187072e56590c2e698e3259663f49018f77238a261c4c4893935d65cac9488985131224e44388eef1de21734bfd88ff11b2405c9dc96f70f2657e2b05d25117725d647f3960b3209590eb9582b9303e666c351870712fe1024b21898706860f9ccb797ff255e643cb298163233e26249c788711272686cc6a9057217222047fb5643b3365cac2d487072c8655d49b99122a38b17344c4893910e21a8c4228747238a39748cc9aab212d4a461a1840531c269dcbd74f43813a639c80f99950732143c27d88b51eea4a627fbc76b11fe11bc1a1897f013a1024901919f227a639c340901f332a0e647fb90370a1e1efc7a19291116a22fc4338f1f251d55d64bf89852aea19e48cb599bae56666c4c4972b1cc20ae44c5981f0a3e0d6c437905f11da5c4c9888986a0bf5cac4c5851f06b6417c6148b1724a239844bf8b2b299e5d647ec9b171f2e60445ce9613270e532ca9b898910de43146c2972b0572607c6cb93fd0b9a262c28f835b1bce351c38385a934e232e46609b0936925954a7f927b30ea1c1c730897f0b9a16a4b95898910de0ae44c5851f06b610141ee93a121424664b8592e511b25722c3ac985199a61d4660938717fe347c7bb871f176260848309a192a2652bc6cf8db127c2454c6d68d9b1b1650cc7e1972735b66d9cc15587591b261d4974970b34265baa82fd311130d5c4e4c4864312fe173438389492e26445c82f954730ea20fc3918715340961d64bf98751e254ba64c489492db64b949745a719312252443788eb34e13f667309aef12fd3986b95898b0392400288ac74522295196d509820a0af12744bf804f0826098c897905728ca3984bd7516d9e8a436409a916cae5719bcb955861b0c23fbaa48c95128395caed9c81651b0a351cb958987210e347c68594911fb26c0c65c8c29173a50dcc099209270e2ec4c0497e31316590459593fb2f8e45c47cb9535210249b4a7f935f13124314bb88de71b72658c6cb927b318a36c46cf94af2a2634fc6958e8d35de532acb1c405052e6abca6392cd2cae66727ecc9892e82333c8628d853026524461497e313165cac4c38347210e342c2828b9d286e60246f38db91a3e3f64d8b98111f2e6a74840926d1a8e10149af94ff32c647f46958d3f2a2652bc93e98c51b62367c6cb82972bf64b0ca645963b0262ec49c38b9d0392532c9fd996316553f66c04949135de5dc2a48c67918522e74a1b8b172c1e5244d779b171f2e60445ff93fd2fc6262cb958987068e421c68593873012379c6dc8d1f1762490ca659537210249b47ec972b130e421c68f8d0b18522e74a1b8b172c1e5244d779b171f2e60449c38bb12486532ca9b908124da2ffc9fe98092fc6379c6dc8d4713123614862974129fe333c85d92fd1a5634fca8994af250249f4a1998c5227236c4a2697909fb332e48be8e8d198234ac69f8d472a2626247b990c51b0a347ca8994af250249f4a1998c5227236c4bb68d9f1fb2365cc1095e516555136a268d9e9ddf17347768eeea9235cac4c397e313160d1cc04897f082652449648fa91ef663fc131804f309253540a3815f22e61c64820572bafc6262cc04840506b65cac2828e7135de0724cb35a71b4b669c2b95d7e313166024b9599db131243146c29b03197230a45ce94372c822cac7e99209270e0d6caa08f7b1ce20abcd9c8bb127f65f1c8b88f972a6a02fc1f7803d26be1014955987f0a0a1c1cd7780d729963304d849b491ff25f8c4c59809080a0d6c15792ab30fe351c2828b9d1bce36e47a8814702be69acce4931511fe4b84be686a121b93fe69948ff9052258acd8d816513122524437931529b65f84245813b1f621d1488b974d274623247f7981f21e65a54d3b59db8cf20594b958d851a8e30a45ce9437162e583c7389aef362e3e5c9c38bb12486532c65c98112a6a3304d849b492caa53fc5ff89891292431443793fd0b9a1c1cbf1898b301245f46f38db933b6))) (q (ReplayFast.packedGroup 6 0x480c46a8fc92efe16e4b8791f11f364b94cfc99351e6e1904c95551dadda02ec4bf80d7130a48543379741007a5c6c3ab88ff3376261c1a783eb2f9a62acb5881652a3a05ec28b851b07a23ecc19d82eeaddb261490a886f2e825c6c3ab88ff3376261c1a783eb0e0e5bb415e87710ee6446c86d83db2bee145c28d9039359e1734901868111aa3f247bb977f2f8a16e48f89a6302ca261c1a783eb2cfe040c20091951f665e8c8209ae11eea48a4af5974d119244b2d31d70f1f364b94cfc8fb128756b3e4c396ed359e25fab76c985242a21bcba0803d2e361d5c47f99bb130e0d3c1f5870711c65f3433c868111d2059434197c52dda46ec2e698ab2d62216c8b3981f2a3a5dfc28b851b34c6480490195f71ea64c5c0a68503130a216c01e8757130e0d3c1f59b33242e613c15d82b5057a0f9c281814d04c6401c89a9847232a41048f999f7222605c49cf5217886e485c9a08f9f315204ec88090631f62549c1755317b4020bbc98b83e70a060534131967f200e611c8ca91f333ee444ccf953179f620cec98b93411f3e48347d9910120d262a2b76d2152e3666ec4bf89870d021a0cbe298072e361a64b76897f2cfe5e8ab76d81f130a1d5c47f886f0e0e1a044b196932dda5b8cc0285d12a22437490388e310b2214c4748893111e41c48649350b4fb02fc1f7935f09424c8428194c734fa472496685170a36097c90d84e706e65d3acf4cfb52a8145068a097cea39300f4a63932f239159c66a3886f218a66ec6dc88e30d021a0cbe28de72ce267a2939cde734fa49cab38c2af069e0faca6393210a0622ac96698652ce2409ad24c8ff349169f61a794c7264269f27d9cfb3130d518e1a782af2c315f1635197c4a06f21bc47288f711c55cf6aa790f2b5a3398cd9b82eeb55b42049374fb39f6656ecd565b0bb6164fea90ad2152e36147ccdd5215a42a66ecb8d5215a42a10e421d932927b54856b8d921535a266ea90ad2152e7a25fcb8d89850eae23fc81b951d337540de4c2885b206d4856b9e897f2e364854b968f89130a216ca31981f1cf9485615c83ef2e7a25fcb8d898702c659dc01e848328c63e247d88281323611f4c0f8985337621bca99875710b60d3c90a950d26ba47c4c4180bf018244b40e8916ca8c75c6c80899baa16f0c8485b4ec9829a3b22914d22928c5699ed33970d009a4b328e4c3f7298e6754966970cb26b64d48e44e7d930a237447092070ea23f227b3c71d1ecd5ff615797fcb4d315a43109a68a78f0f9ccf955278676549c19f9847278e39f29cfc173273d3c2e2508165315950a6b9690ed1f9144d60a682b5309e44d40af843728515ece59693bf2f654d469a88f0b2351667eb7f90ed1f915e8e4c590df09de5e8ac75c51b09fe63aaa54c84b29514ade95b8986b3230994cc8571bae36667cb9581632b126324b95999b131221c449c9589333e147cdb188af285656244c4972b3336147cdb188b1116622bc4a9894b08d6514ca1c898702c621c449c86a3333e57e4abc873f027618f4abb98152596679c4c2876b2d624caca54903ea85759dc46c99e2a8a750e44c383432e56058c4c495890a1a667c4bf945304c60274a1580bb0812580c0d698f5231a488c9c78117074a4fe486b8e93302950e6b95999f13126af4ccd8871127256243518e5d115e2364cfc54538686514aac4d5892872666c3518989127221c4b9d8987337a667cb959a8d007a058ca3c9b4b233d50e6ccd86a32872262449c88712e76261ccde999f07ee5cacd5d82b92b623decd6599b72c3e175c513898502c611bc475876b11fe3f2437c873f0ea6529490391f50bf23bec3c687bf1eba5932ad8d72b05726aecccd86a3131224e4438973b130e66f4ccf83f72b625cec4c3999f35762614b95999b0d4650e44c4851f36c6252c965893910e266f48329aeb007a120c0b19b3908de23ac3b58707303e42a47b2942d31ce3e64456901933c655e483798032eba51a2ad8d3db07ba2614ccf973b130e0fdcccd8989127200f4b95848302c65a0447595b12dba68847ab921d035a06c406995cab5772624ccd89390d466bacb9d898710e2667c01e972b0906058cd5d99e728ce4b84af09290ae775cecccf972b07de0ae47da9aab2e56147cd975aab87ba6cbcb958483130a0ae40b1999b131221c449c999f357a543401e9aab07de0bbca1c951d2e46590c9b7930323fd5ceeccd898912721a8cccf973b1ef66bf4aa5573bae560ac44c4999b12721a8cd759aab02c6667c241803d2e766b441f796771f6a1014db5966305de434c9cb992d0fb60c9428c93071d22095c9709a772c353a460b18e912e764c9498a940d2e916aaeccd898910e224e4b9594390d46667c3a39aab1ef6175c2ec9acb27b6630c7da92b136e655047ee92f10f1e1e1445396cab5575cacccd9439131221c43a39aab12721a8c9658e5d1296254c89594a9132e6614b95999f35a26cbacc2c985207e215ccc29b2eb5f74954d7d59858e8e666c438972b0a3e5474cc2901911ae67e2d5dcf7b357550e6ccf972b12fe02ec204915f130e5cf4a1c9ac2a33f675ccb8538f8a3e4e3accdd99b1316667cb9593db06b6030405f90d92625666e4c5851f2e55590e01e912d035a4872ccfd72b333e261cb219011365d667eccf85cd2e56590c24c999b0d461c1c0b1919f2406) (q (ReplayFast.packedGroup 6 0x4e863b595c0a0ef4b0c83b55bda6e2593c2cf8f471ea63d14c3395bd274200fc9db5967880a1414cb398ff009e46049d4989530e6619c75e91890926567a908d2111305470620691c0b34f4a84cd35acf8cf2260a81cd0871d894846b7f8fc8b26704e4c994f31af92479c7989210b37f25fc38d85cd337e5734b8c50db82c611a40bf582f90de23fcc1756c191925b02b6fc98735ca5b7a9aacb9d1fc22fac9aa99f0a5eb390497a4e67af92399c99152f59c924bd44ea9716ae4359fcb90511b8b9a6902c95c66f13055966d949658b323126ccc8557baaf63d12a7edadb30b253f279bc6b30fc246e27cdcbeb17fe426c7cd5155893e45527cdd6592c6954762e6951caf6f1884bdb551d8e365b32aaec8ff10c25572b38c50d25e95ff67fa97fca57b2614250804d058a3e829fad3f5257a0594a6d587b962e4944b07942930f62e727d9d5f52f9169262829a80a20b124c88258298b9a1a0c7e4904d305163a63559b778d066dda939cd2735b65e528d0cbeb30466032838cf9907224ce29e8c40d2ff9406e80d8980ab7749e492f577f84ae1c340bf5a5d8b76469ac9ac1212b3d5c3eb1194fab33f362c954999f2df1641ea279674b65b5864a9d5675962e25fc5959674b6532c5cd9453bf97d64e1492993bf365952a6a548982acf714147bb871f12fe697c04e967b1d3e3a248cd54a98cf22602a77cccd130a3e5cb0499cb277e5772c06d09b2c95644e8ec82f2a0c3418468956198a1e141488356ed9eea5c52c14c5a133d567a66998d351076347c6668985254a67a4920552da3b25d32b99d7f324655be66d896f8aceb4ff4b3a53cd9b1a667a784cf090be54d568889355279a591ab5acccd130a5ad4b3a5a7da18a52bacfcc4072d493e9e15c8fa6af4341fcc7993852f424a7ada0d251368156e69b8840507b542ce6d88d8b1b365be2ba8c5b721255be6a5796f8ac630c9cb184f4d9e9a50427dacf6f20a54c3e0d881ad036606bc9875b03ac7236e4d815545aa2641fcb1c95449f3f4a8c83f52138e2e484a9cdc8c511864e6c7cf59e9a70a576a9cdc5b3273549266dc9248b0c308ccc305aef9b62454aaa2cd8b1b62366caa298f135dd4c7638e931ca6b712849ad5429a70e694aa0fd4f320a56bbea798fe2af9f349cb949794a2834e1c8a05b03b37636c47f1924929e5518e6c59462a4fb33344c2926922de54d2953d2a71b5d3f3e7e7927cb33f3f3c6d054afa95e49f2a31d4af1b415f166968d40a4e334ac938525d9a5635027f2cfe524b9497e7f2925ea4ab495492f5259a4b2497a941cde52505493e6f2924e9edf37947b759bb9bce4a0ac78cde7249d53ce6f38f6ea34f3da48d35a4390f2690ad33c4a134cd50d6880893728693c2e7858980aff338d4bfc54b79c6a52daa5fc2b7297d547ea8f898aa87b38eca1e507d9c7e41f2a7cd4f91cf253cacc8c50b33216c2ed858982b36b66d44c25ae1b5c22602aaec71d2ab9510ea21897ea87750ec4c356dfadbe261ad4bda9731e16c8e7259b22b1170abcc455add86c26b7273dc4391cf568e6d1c8984b4670d34d1955ffabfe262abf6d7ed1305485633c8982ac8f3f84b235205890248128f6c1cd23d968761569a1ca3fb47f4bbb4fe1ac1e3f82c03d8071311506e0d7825104be0494a0d5a698e361734d345807b00e2354b8d921533765f14a449463333e59044bf86791b0a351c8be9b03197230a45959af9270e2ec45dc97cf24126bbca0f8f972a6a50a466796092b5267a468492ad2e5a0fbc6f3886f218a36e47da85052a5e19bc5ce93fb29965d448598d9709420a5c99095b91f92232c3a099f8b3d3518cccf971b337659044bf867935de5f14a449807055e00f41f799d533d20334d3e981f11aa25fcd7785cd2e36252443799bb2db60724b99952d1eb260a498459e9b33e67a4be25807ae365f14cdd999f2c8225fcb96956b1f91667eb8d99bb2f8a2614ccf9429300e25faa31d71b242a66ecbe297252e82581c4c2946312fe5cb47e457c5af8a0af4b76971b242a66ec4c3834f1a1643149c38db91a8e5864614897f165619e4c89980d35f22ec46f38bb92f9e4824a0f98111f2e53bca548cb92a6a3614840866f173a4feca658e8d320e5f1446a86830d0219bc0b296ed130e0fac15e94ef01aa52a4cea80d7019a034cb8d99bb069e58644bf86790b9a1c1c43787a70f4a1dc486e970f2bee16e49708f8134ee1884a9692e533f264d47d8813b2e9a4844d2e94db06025dfcadd5907aea2344cc838d9726425322bbfc51b07b952a6be282bd2e3666ec4c3834f2dda58644bf85cd23760fac383886f11d652a43b7876d2bee3f24bf692030b725dfca1d8fb133f24f448388855234153bebe282bd2e3666ec4c3834f2dda0fac20283daaf8b5c6c90a97c50176644c68596ed185219bc5ce94370cf2604c904870729de507c7cb9b03270e2ec459593fb299654dc840898707d666ec1a78d852c92035c157803d26be36e46a392730cde5c6cc7499baa4e732e47469273055e00f44c3834f07d623fcd2497cd07ba4aac177817b0a363eca939d7511a2649cc28b851b079a59c424582ef02f63ece1918fb2af8b5bb4b8d99bb130e0d3c1f5952eb227644c34097c4addb5c6ccdd8987069e0fac383886f130a23fc3ab96ed01763dec069897f1dba216ca8e87712bee) (ReplayFast.packedGroup 6 0x19e44c15577930619e44c055f993063a244c3898512fe3b74b9689891ed743b43408f46b5bf6b7c7b556d58d025b547a357cb8d0255ac7a34f09b6ca47c47838f08ade7261c2d496d52de544564c38949222941de83b981eab432404437968d2b425b22744c9832e3619e44c04e9f813a3a7c74497cab6c75e549b39b62a7873dccc54529b96862d0431a94a311fe21bcb4e9a252d8e4a6c7cc850f278545bedb39adb2d5e3d64cb853e5999a26149f2926d22de4e2aa1ccccd130a5e7c9ae5453a7525e54a898d272c7241fc8e4524bac5e4f32d3ecd97360561867f7814130c20872c64d4ff319147264c48d85218a47229e6d3cd131236148629a7d2495442ed6d910b2bbd50aebb68d26b6c7544c6938f7336c53ed64c48d85218a52bca318fb4b6c741fcc54d8a91311492ec1192a92495537e83f8f7329ee49fc94190531ede608ca6f9248b3375d9c81e5233a8c648ca8b8d1712b6a5a9ac64d3672a266c0aac4d0c513166c24956908126ce544c7b9927b2506414c7b7982329ee41fc69397952ece5e7c65c8ccf11d64e82b95c9891b0a4314b1c94af1f69641e83f98f3270a494cc83929ea8cb261458b906128ca5e52bd0d04b1dda5e82830cccd20c13ed694198231f69412e684898720fe412cbd0cccd2f4226128d4d0dd2db16c0e4c48d85218a6c0acf2c2af33c95c3683f9767207a349a8e1c985091e0c948e1516daa26669cb1c91c9a70636b48e45883a10e41fc9c18d1f23fa4a7c9d492a52fb24a9cb1c91c9a4fe49248e4535da04645bcc074e7daeda45bc993574fa0465e54b719039364d486e6c29638a29749ec762914ab573421c8b84ed9930e13bcc8c8ed935715ea622f9932ac8b432c8ec9644b24721dcc9197ed132d56764c092bf094242acc5691672b39699e4c08165130212840e49a67315a3ddc985982cb57f4504d5f524ba49636b4bd49052a3935ea49259052b00b36b48a956e3a10e6ab2cfbd03933ed41a6ba5980cb60749ecd81520da1da4842d93d4ff2a266c9acf9d513334e62a2a93d6393045418e2508405055e0a5c8e192bd2bea655c961539f93022ec49cf58a9a9ee49fccdd905329e64314c11514bb376544c8a59052a73f4e1cb1159f7a962608aa90cd272f8a544ca909b27ac725b5ea5798f13046507a9c4d63924fe66ec82994f3304649249c496d72705452eb1c9233b04653caa8ad5152466330c8a558e9930663a44c551b9a372262ada0c679130550f671a943ca8534944a149b40a9c7538cd7c9b26a49f36cc92752499b6649228a9cdb322a563c66d898f0a07736c481d58239b624922938cd8d1b354aa66c592a8b613330cd8457a99b725ea2cddcdb933754a0e6dc9282a49736e492555a9ab5249c2b53d6a724e142068409270a4db56a493653e5ad4e49b2937d5a924dd45c6b53926e9fc33f848b857c7af8e45c2c07d80f27c94c9ec078d14aedb5db468a5407835a501a79ccf392d694e6e9cd897ea36f46dc4c15201a402261ad95cfc9130559ee38c967ab4cf699c4c055c787de571a8c8d1913655568e86095a2a12342444bf57f98cde260a79bcf37131538de71b97f8a0fb38e483e551daa3a25fa833c681130568d6d1a8980b5bb38e4d6e5191a28246427b3c97f0b9a673c2b58f670e361aac2de885b10ee42c43409067337e67ac86e93269fcf45045d88fe72322608c4c051a1962e4944595897f27fa45049048bb11fce46448b8898124be46848f958b593065bfcc5a51f3a4c249f2c23cf97350e49f28d0d3872341608e9c39822b0371034c0d5923925e25344965a5d89a212f4355949f34ba648a89ad67f20fa401eb3f91331e89485ea009146a0ef3b2483b54778f221e342f556d38d065b4ac5acfc9130552deb3f9775099644cc9615775b10e41f481256d5930e2524b6a5a41885e3e227e5c70d0b9a3f2ca789a40a2ab4554b3f95af25f614048cd8f45204a5dd4a5b950f2fee62d4813844f088e51dac5ac1ef03d2536a818d2fb2d8a10d4c26549fb5ca21dc49b949eafcb3ff4a1797e4a3735b1421b91b8a39b4f1c7a4559b930a10340a6967f2b364734818844b25fd40c681889852cfe622cacd90cb31696cce8769828ab3b56747a45293a1be4a4a797c3e724ae3cba98bdac132e1480603f81c71e6165ce4c587df10fa65ca7d1c48308623e8aaf5cbeb13022c5c9288bb128522fccd949b2aa7d726141578297080a495c72c93eaa2834504da05229852e1014cce535b9302102414b84a1009e0abcc2f816526b5698eda58f48a63b216498e51898c96258c46488ff10de4e9ad89c98117626c4a7dec9891b0a43147de522188ae1154910558584c656149704ebd92721a04a2e5473880a0a44a3953a99a3e421c9b358ff9f3265129a1cb1712fe2cac9fe9238acb32ec4b2c8980b6574e1cd955b13a70e6c4ab17cd1f2c5d46e6b628435205546ce4c591b32371667e6c2999ea52b262c340868310e224dc9b99411313564ce0a09932ae67262c4ab8871126e1f5ccb951b394a246caa7edb6729f965b6596897f32da5cca916c49f24594476106820f072563e63ef98f8af6f5edc4bf536d91023eaa7c6cd1f210e3e32c0ec76b303946deb968fc8b4b726243a38949108a16a4475886f2e4a696c8db936d0c7a44742ad8557252a4d0a9dbc681285d69fe27384f934fd)))) (q (q (ReplayFast.packedGroup 6 0x3af43409a6f2c921c644c08f7735e225fc8fc834f07ce5d04cf689852a663e44157981b081a44bc80e909f0a3667d275eccb92daa45ccbfc8b9d13063a244c48ebd10de43146c28b1724a25b5438c8bb12852482492f8c291fb626049c39b0b2f8e3e5ca9a964935e225fcb3f8b2d12c61a648fc8d470da26c0c8be82af28de365cb618ccf2c125de436a86830d025f943aa956b11b66da2bbccd0b2e9e4e2cbbc8b4316824fbca5186352382530ad81c6d110de3a244c297a32d855b564c196d523f23a24d8185cd0ba617447bd897f307a59fc3408fc91ea65d947648f45303e4ce2d81c9830e0e6c0c4c496d523f20d3c7f282af3022098c027983d081a030c34086832c9253546148b1724a2260c33c866f30266c5c7cb9b0335e65b549c38bb1173a490ca65953730223f94a378d9704c65924d3b840d23f260f402782af22fa3a244c48ebd218a361428d834f07ce351c07a80e92fce6734d8182af131221bc28b851b23f223fcc2081c92d7e582c86559cd999e42ecce689891d12696ccf69533330e427ace6ccb927165d3c6858505339a0a44c3954d5a9aa67b4aa991c1028e5a2cade54d5809e5354ba984cb3439582e8ec93c6afcf0c9c01d97e6aea7013c15783e7013a14148c094d528e60a04ba958119fca45f44c18e893606262475e90c51b0a145cb6a91f91852351c58b925112fe2cac9fe9b3922822ec4d8b98112c163e5ca9b866f2c925434d8499f718522c5c9288b2b12fe4ff48a09b171f2e260cd9c8bb12daa582c337950d36126044a9b8fe522fa3a244c48ebd10de43146c291f91a8e23fcc208cb92ece5cb4685974f1b2e3c2ca648f2f088664cacfbcccf2f3e408c843926f29fe67dc78584a1298e0abc1a7840536424af414b93eb259a470cb2b931f1e8a39acc6859f79b2e5d3c93d8d0b3376696c8298cb929f653cc99399f6ae5b1a0c340972d30b53f96b6a938713061c1c74489891d7a21bc8628d85162e49447f291f91852351c4c28ccd11fe61043378cb9173a583cd8b8f9723e65824c10967f2f962ec492194cb271657dc4c4898513065b54c10967f1d12216c7b5809d1db20ad480a94dd303d3b66b6a97651306262443788ff2c92098c337984123f20d3c1f399c301ee466c8ca82811db25d32afbcb2d0d021a0cbb290871d92365cc0f93391e8a3d4c1408fc92bee48bc68596252e9e3d64d6d84ef22c948be2cf89850eae48bca69881710363c24c184ec9813a3b24961907d29b96086666898910de261447f8983308232e46148b1724a26c0c3378b9d2c1e6c5c7cb8fe523e65b549c38e891d7a43146c28bff23f20d3c1f38d4712fe2cacb0993fd0cf23daca658bb11a164e2cc109777207a5b8c81c94ff2a2652bccdd905329e6608cb1c94631b2e669c0a685032e4e5394a7494c9322e110cd30993328c2577a75ec6831d796c0ed81956323f167b643789830e0e5d6c3c1985333da5bbad81c98923f26c0c8a3984f05760af474489850eae23fcb6a898320ee255c83399ab208651ea83bd077240e41bc9359765242d6c0e4c496d5199a30a458b9251165625fc9fe9141362e3e5c4c18e890cf22ec4b0590bb1fca47cc76e898511fe47e41a78d4710de610465c938b1ed6342cb5596e30cde543483090392a2649d475e9b031b2e140c82e4ebd8d463af27b5c9851dba5cb47b556d5930619e44c057cb8cf2260a8ccc97f0b9a6b7a935ce3b018649aa8fcc9830d06260c74491f923322624d78897f130e5bfc2d486812f963ff47a382bd21ba5b547a98985107e211c206804f1d763dec061919b22e64cbc7bb87190e261c74d069a42a33319e44c051f993061a0c8fc5815930e605452389871312252443791bb0b521c1c8cc970b26623fac88a90f30c4a4ba49728f2524b65072c0ac98910de46ec4c385a90e0e4664b8593311fd6435431292e910465072c39c04f081a0abcbb2987329aa466c3138ebb23313f965ff909b1fc947e64c1868123f2281c4c1898713122524c0a96f31a8e3a247fe954f3632581c4c48981130e2524c0a82af0b523d4c3a08e692eca619ab03d42f1e8e3a244c49607197230a458b9251176250a4c089b171f2e54d44c0898710de43146c2917d130652248bc8d092e5a1a84a69994f165a2e74a3793872486365ca658e8d355a53fc93d99bb20a653ccc1196392a263b14bca881b27165d9c667950d1f5644dad8cc679130547e64c18681130e3a244c18ffd23f226244c38949302a16a43a08e6933c947e6a178f471d1226244c38ffd129260544c185a90d42534ccf2880723f154365ff8b9d270e6082b05cbff2c1567961ad99e4ade7260c74486812de563266c29aad31915bce4c38989129225fcb9690a30b9a46ec2d487071ffa3d1caa796f30e82211ca869b1921e640242f99b651e0a3c1cb648f6122b560564c186833029589658b925128526c5c7cb8ccd19725824d7d91f3130a2ffc92194cb2c4a4e2cd56946529fe452a99cc505130a1d5c47f8f4f03a6428c86e9339102a481ac0ac983302a2ec4d7d8b1724a250a4d8b8c291f2e47ccafc957704c626146668bff1d12261ca4491791a12351c4c48d85218a581c876866f197257dc5ce91b70d024e1c9218b2d2fca532c04f8e8d27166ab4a3294ff1d8a544ca5799bb20a653ccc1196391b2e140c0a6937cb02b) (q (ReplayFast.packedGroup 6 0x2cacadd92612a6a4e1c6a38985199a4f9433c8bb12e8e50e49d495131ee6628ad2ccc292c6a5d9cc0791712752544c7b98fcf20fe349c9938679300146a68d48fc8b1475b545f58b9d162e4efc9c3897f27fa2cac5ff909b17625d1c65c960f269a4d0cc1f938b2b16421c2828d1f039213bcc8495af1306351cc5196d517d62c5c9df938712fe4ff45958bff21362ec4ba38cb92c1e4d349a1983f2716562c84385051a3e072427799090b9a3ddc12f826513aa30a474493271a4e41fc9e692412bb653f430f9a590431628e86695df2e4e5db4693907f279a30a4920558ba77e562c1318987314621148c0898b13121d1c49b8ffb13065d044c284132d520abc02796ef31b2554ccf08291028e692616d9866ab17562c3378982ab1734248c096d51312261c9df89832e66347c58b925117d649e475095bb21362ffc595897f27fa45049a6964b24c2628cba09a9d199e19e4b2c983f23fa42044c2917d17624e1c6a38b9d2e8e5e7cbca8d272f8a544c7b9958b31e64a7c6148f38ab173ed48c0d3bf2302628c4c4974131d546064c1866f1a12628cb6a898913065d044c2917d199e2ffc9df898712fe46049c38c2917d6443cbd5979f2f2a426c58b925124f23a8459593fd22824d34b2591fd2b764984d4e90bb22e219e45d88d47218a2e7479c92a12f8a544c7b9958b1a3e69249df82652daa56bc6a398a31312260cba08985055e07244c38747108a34248628d1f347210141ad929f261e63cc7e796df35ca24dc7fd8f691f82679425e97c9219666c4b775a49b4924a7ca9998f32dde3f3c2d096deab171a0c862972522f260e4ac54fc185ce0b8c16d82e91f82629c90e53c3aa264f0ac75c98531d656bcd405a49930a0abc0e49a48a0430504810937d03966baac51d8a319725f6468496d51312261c4c197331a3e2c5c9288beb24f23a84add926321362ffcc9a934d2c9654d49df8d471852577474690812b1a365cc8396d50cde2e74614909b17fe2fac58b96350cf26c4ac83d99b1a4e4974a898f732e555f66c5189831972351c68496d51312261cb998d1f162e49445f592791d4256ec931909b17fe2cac4bf93fd22824d34b2595351852577474690810cde6d045ce8bb1273e6004ccd92a1253e4974bec8f73320d443e58b9613221e6ca2bd0cd092f41628e65c898331465c1cd2f8d09162e4944b6a8beb24f23a84add926317fe426c9df99672a6a261c8bc8c29131219bc5ce960f269a57747469aad0392351c86293351b2e3a7cccd8ec52a263dcc93d99bb20a653ccc118d852c7164d658b960f2852443e5ce866717616a0602782af04c60724282989534724c24d40910f092664d4bf34e9f9852426c5ff8beb162e58d433c9b12b2cf30a47cb5a5fae0e628c4c18cb91852342458b92512daa2fac93c8ea12b76498c84d8bff12fe4ff45959141269a592ca9a898722f246047469aad1a8e2624862866f173a4d0cb1a999b1d8a544c7b98fcf20fe4a8433c9800a3032fac58b897f27fa2cac8a0934d213630a4aee56179a4e3dccac5d07f1f9d41c6a7294e936ce6b6c96a982aae0f261cc51898913066b94b808cb910de4efc4ab9707130a10341578263039214149849a8125ea54cc8389946ae035bc43599700ae0f261c4bf9b33199e5c1c8be8b1724a25b545f592791d4256ec931909b17fe4ff45959141269a592ca9a91790392351c68493bf0a0a4bd461495dd1d1a6ab4d1c938b289e5e5476295131ee619bc5ce93432c6a5c9c950907f0cf22ec4ac593ccb26f3614c9b5b33b6662622b83c98936662612c51c9832daa072458b925117d649e475095bb1972498c6848987277e426c5ff898910de431468f850506b64bd4c5182632e0e4bb4ac698952c2e4604d2f8f5535b6010c6148f751f323e5ca9a996711fe3a7c4c48987126e6b9443788ff0cde22eca41908d1f623f0433c964922793a7e45d88c91196430cc4b8e9f0a2e146c33791d9173a00ec0d8960f23a24d3409095dd2f36567c6668493090e4752bcdcd472c124ab49b395131ee65e6c7e74e9f9d3e685acb3c40906b607244c282af30fe4aaccb34fcf9f9e66ec8298d852465628ec518983197234248b98d1f19725b5484d8b1724a22fac93c8ea117fe2cac4bf93fd22824d34b259659307e3a3461496353336349c92e95bb24c654d48408d472a263dcc1ad82af080a4aac9df987f03921414744929f31e64f3495291591b2e53dc8e451739a12347c58b92512daa2fac93c8ea12b76498c84d8bff165625fc9fe9141269a592ca9a9659307e3a348408bb11a8e261c9df866f173a4e1cd1b999b1a4e4974a898f731852600494f98f3279a67a495251f9a54a4f328acd25325ea12840a6829722b2617c763845d32653a2665c98010cde2e72c51c67913054efe4c0867913055e666678d1f1972426c5ff95dd2f32347c83f98f3277e628ac83cd1f2daa426c5ff8beb2ece40f4693925d2a26641c7da5937a8c6365c8e44ee79dce64dab6ac9832daa262c74486a336ed5b56b6a9af112fe47e44c191731ef660f44c2901b2cfe23fc2e985d121466b2c34c8e890e0e262434093b721ba238cac295112f46607aa88c9850d024374b3f875711fe544490388532f4623a48c4931d11fe1a6438396932d3a690c44990c9111e4d428b9c98913063a24b6a91730d06) (ReplayFast.packedGroup 6 0x2cacac5834f09de0724add9261353a4e1c1f38d470cf22ec43418f392eda40e4a8993cd31f260e48268d0b2dc63dcc79896d5130651f433c89892e822614ac58d47218a39146c2916d1b2e531cd334f319e623da4cf58fc8a79b351cac593bf2daa260c4c4947d2e82333c84d8b1724a22fac93c8ea117fe2e74b07934d2c96261461495dd217645f49a196352f3e408c595897f27fa4e1c33c8bb11e725db481c95130b9a0d3c27781c9055e56ec9309a9d11d621bc68f8505210e1014ad48d271ee641fc9e6934124826b9449b88450e8e57a4c9b8f591c8643a411297c304ae07e4ad1809f1e364de47b494e11e964e44d488fc8b26f5b540e4958b09de64249df986b326d51f6b6a909b162e49445f592791d422ffc5ce960f269a592c65c947d199e58244c2917d277e2624c0d9ae12e66342c956958b3052437c131959b1b2e56ec93095351a8e421cd568c292bba4e2cbca90392a263dccb955ae1ab165b54a3e909b162e49445f592791d422ffc5ce960f269a592c65c8ccf2c1226148be8983303656ec93095351a8e347c843926d185257749c590232752544c7b98fb520fe349cbb694fb2c6a19e4d89547d9306606c4c5898910de51f44ab8f372a3e1dc47e4547d91fe4efcc14967f04c6562c1f389890686563404e840928fa0abc0279ae130f243c4a9d8281343a3a8c105974d25920c0c0b281aaa8fb5b549df98292b1a365cac590871a3e606c84d8b1724a22fac93c8ea117fe2e74b07934d2c9656ec9308cb92a6a351c6669609185257749f2947d2352260aa3ecd0b1d1a4ea4a898f732e55547e4c5886f12ae3cdc47f868111c666ac7e490432a3e2254a3e5879a61261e2d70d3bf009e0abc4c182632b160f9c0d883272e9a19e4b24828135c24a4ab8ac26336ce6b6cb9495df2b9e5c547ab94c4b03760a49df958b303656bc1a784ef0392437c1f39765312a416c80394010a360a04a96581badaa562c27781c932124efcc14826330364efcc14958b32264efc4c181c92b16437c131898935ca5c04976976526120dc480f92170cf25924c28913cb22756bc1a781c921be098c1f385052eca6254cb29717200e485ca00803b0502146cc89581b930a606c9e884c721994f461a783e727a20abcc0d8fef099a5d34d039926b053562cb6a8beb17fe2c5c5ce960f269a426c9a1983f1972494493c8ea12c9660a46858e8d277e4e1c4bf93fd165647e44c1867917625d1cccd90392b764984a9a96e31a8e544c7b98fb5334e30a474451f9adaa2624862958b17d62ffc58b8b9d2c1e4d3484d9343307e32e492892791d42592cc148d0b1d1a47e44c2917d199e4e2cbca90392b764984a9a96e31a8e544c7b993bf185258d4a7d99a7055e07244bf93fd16564e1c28290871b0a4f348b692a51b2e4914da18bb0a683351cb1793cca3f3562cb6a8beb17fe2c5c5ce960f269a426c9a1983f1972494493c8ea12c9660a46858e8d277e47e46149635333640e4add92612a6a5b8c6a395131ee62cac4bf93fd130617344c49b413002669c5d8885b039213bcc84834f270e0f9c8628505210e65949a093cd254a49146668d8522da365c0b2959cae1b351c84d8d1f2752421c840951318523dcc7e796352e194d06d6d916f30563ddc9a051f9adaa2fac5ff8b17173a583c9a6909b268660fc65c925124f23a84b2598291a163a34ac593a92b764984a9a8d1f2102351ca898f73210e25fc9fe8b2b277e4e1c4c1867917625d1cccd8c291a4e600483f929f23f160a665c96d521362c5c9288beb24f23a845ff8b9d2c1e4d34b259343307e6c1cadd92612a6a260c6a3958b131260a4d999a5922f25b540e4958b09de642465c909b162e49445f592791d422ffc5ce960f269a592c9a1983f360e25fc9fe8b2b2b764984a9a93bf270e260c6a38989218a30a4b1a9767301e45c4aed917d254625fc8dd85cd131221bc876875710b61a043418fc91ffa16842dc933b0df6424ccfe91a30c464cb4a0e894f10462072951cccf29f64c9c81c95131ee63f3c83f92a30cf22ec2aedd6d521362c5c9288beb24f23a845ff8b9d2c1e4d34b259343307e6c1cac58c292c6a5d9cc0795bb24c254d48b89179277e260c4bf85cd27fa2cac9c38d47131243144c28ccd1dba43b442d86790d023f245d898011ffa1684993933b20721beca8993411ee63f3caed8f9eb0535ccc68f908723522614667917d271649b48118c29275258d4a8994fb1ee64c9c693907f1f6946a64c58989126e21bc3408683282246c435991a8ab431c7cad05b33930625fcd2c9b3313125bc449b91bb0b9a21bc33c98290df61bdcab5874111aa58dc8e38f2329da4324da9d6c936a6487ad2cd6d52b1632e484d8b1724a22fac93c8ea117fe2e74b07934d2c964d0cc1f9b0712fe4ff459595bb24c254d44c18d471312431468f908734b2562c84385051a3e32e4b6a909b162e49445f592791d422ffc5ce960f269a592c9a1983f360e4efc4c1897f27fa2cacadd92612a6a4e1c1f38d4713126b94c51917d363e19e4cf28c2924da2ec4266950d1d125454d039a1d301e4c9c9d48f8d1a4e3dcc83f93cd2482333cb24868123523d3c2d09a911e8a027c026974527b1628eac590871a3e32e4b6a909b162e49445f592791d422ffc5ce960f269a592c9a1983f360e4efc4c1897f27fa))) (q (ReplayFast.packedGroup 6 0x1c6c2de85cd33fa46ec4c296d509de258c4c4886f321665147cc8297341e6d4ca9988f733c241cc8b38f49268e5b24aaa80850c42231cca596292f92678cad39b152839620e6858d851a8e5d3ada9c98928fa258cd0796ff12fe1c6c2de85cd33fa46ec43796ef1dae231ca8390f336a5695ea298fcb2ba626141f399e4b24719e44c058b5aba62614a298fcb069e5b54277897f28fa16f44c4886f13061c6c2e691bb363a1aaccfe9215130262d426990b131a61a0c340870f2a0e410cc9188f7080a61acd2b9946b16b0f9ccf255d3a8a63f2cb6a8b1712fe4ff45958beb173a591ca3e925124f245049bd89892b7646249ce940933e2516cae992612a6e62d47b3974119726c1c614939f2ece342c4c490c51b0a351cba74f67a8fa26247b38982b16b51f44c490ed31693f2e7e58ccf3106261cc1f917d12fe45e46848b1727fa2cacb6a8beb173a591ca3e925124f245049bd95bb1a8e5caccf8945b2ba64984a9b90bb23fa49bc4c18c29273e562cbca8ec52a263dccc54907f254253ecb929210ae5719e44c14fcba8fa26244c390ed3169620e4c4947d130e527c4c1583fa8fa26244c290ed2421514ea29866f1305514ea29983f31063f2c4bf93fd16565b5458b921533e22e746858d1f162e4944b6a8beb24f22cac4bf93fd22824decadd964728b6574c930953722fa421c4c48d472b1230a49cf54539f96620ca29983f1b0a2614b6a8989303a32e41a183e71a16347c8438b1724a22facadd9279165625fc9fe914126f62e74b23980d23e6625c666947d2eee4e2c9d492772e563e34bca898335b669e498b5453962e2e74b09897f27fa2cacb6a8c2926a960fe7e5947d2cca260ac41cfcb28fa261cb3289829f9764ac58b8b9d2c263f2cb6a9087310645f468f925117d649e4595897f27fa45049bd95bb1a8e30a44c18f972ba24d54a9b983f1a16625c6c294ff28a63f2cc4183e7068e13bcc1f9317064e3d54d908f7b130625fca3e89892e82547480d980f2e9a58f497281b11f62122ca5093f4a8a7333cac591fd28a560fe58b92512daa2fac93c8b2b12fe4ff48a0937b1f96620c6148f97173a584c9aa95bb2ba254dc4c18d47210e45f468f947d13124314d8e980f199e42ec936958b20464ea4a898f7324f666ec82994f330463614b1c558b962e2e74b0996d5165625fc9fe93552b15603e58b92512daa2fac93c8b2b12fe4ff48a0937b1f96620c6148f97173a584c9aa95bb2ba254dc4c18d47210e45f468f8989218a19e4ba0939f19726c24bb3980f24da4ea4a898f7324f666ec82994f330463614b1c4fcbb2562c5c5ce96131a8e3f2c6848987310645f468f92512daa2fac93c8b2b12fe4ff48a0937b2b76260c6148f972ba24d54a9b983f199e47f48409a37344a4d9ca898f73315241fc693958b2f2968de33c8980ab175e7c33c939eb44b1014a3e898910de34cc69a938529025b9c41d8fef30d6651c77480471f326784d12583f962e4944b6a8beb24f22cac4bf93fd22824dec6148f972b7657445ce961326aa54dc68f8989303a19e465c939f1d1a666c84093899a4e5f14a898f731b0a4e227e5d47d130e6b944c4893731ae260ac41c989310623b44c288ff12fe51f4437898311c61dc47e55883adaa2faca548b17173a584c9289279165625fc9fe914126f6591cc068ccd130a2624c0e8cb92c1256ec8f98d1f28fa43146a389831852547433c9191273e4e2ca1c96a731066c74c1f93a92a263dcc93d99bb20a653ccc118d852c71620e666960928720d6c68f89871a1613bc9d4906122de544c69397271ee63614c41583f9a12418469397c52f424f0aa37d2ad31914efe68f908727ca45f4936547db3be51f2c75c66f130551f64c4886f130651f4c75898b277e255cc7c8f371f914efeb6a8983131251f4ba0898531d619e49df946f1b2e333c84d8b1724a22fac93c8ea117fe2e74b07934d2c966c4cc1f90bb22fa56ec9309a9d2b16351c68f908724da30a4b1a979f20464ea4a898f732e554efe4c1898928fa21bcc75898b277e255cc7c8f371f914efe9df96d513062624a3e9741199e426c58b925117d649e47508bff173a583c9a6964b31d619e4d89983f217626148be897f27fa2ec49c38b2b346e5e7c81195bb24c26a746a3958b1a3e4ea484396a72a2630a47b98f392eda349c83f8fb4b1d74efc4c4947d2e8263ac9e693bf2daa260c4c4947d2e82333c84d8b1724a22fac93c8ea117fe2e74b07934d2c96261461495dd217645f49a196352f3e408c4bf85cd27fa2cac15795bb24c26a749c3958b1a8e21bc86286790d062ec479c976d2072544cb0b9839008e5f9c1938627210e6acccf0926f1b2e5d6cc2996ef1ee61a04cf9876d0f0617b42dc8d0b0dee5f92c1cd6d513124314ac58b1724a22fac93c8ea12b76426c5ff8b9d2c1e4d34b259261277e260ca3e9741353a26148be8ccf1852577485d93432c6a5e7c81193cd165625fc9fe93870cf22ec479c976d2c2e351c81c95130b9a0724277990930723d6487482250272095c0fc8f6928ee593c310861f329a605c9378d0b1ee6669c7e75839b4723d22b0bcd472072544c68f90872b52585a9e6d3bf2daa260c4c4947d2e82333c84d8b1724a22fac93c8ea117fe2e74b07934d2c96261461495dd217645f49a196352f3e408c4bf85cd27fa) (q (ReplayFast.packedGroup 6 0x262cc5a8c291f2e33344c18989130a5d0465c960911fe611c1ad8d1f1a8e51f443797d1255e46e44c38d091b2e51bc47187730ee253c49c69a1122125b04a409409255a6322884c95112be365c47f8d1f10de4ccc88492ad1186632488b8ed729023c843cc8f60a71b260c3898703240551be6cb898313160d6cbe88b1724a25b545f5927926f630a47cb8ccd13122614ba08cb92c12611c68f947d10de51bcb6a898911ca23a458b925117d649e49bd8c291f2e33344c189852e8232e4b04984728fa25444af91090e261c0c3679202a8df5b04a409409255a6322884cd1f22124ccca3755d1aff251f4ae889830d566ddcc5a95d1271a261c1f389832daa2624437947d12b21aacb1f968f242a2604d3c95af0a36134c2669acb31a642bc027983d081a642cc3383e713126074ba682812336051c97c5867b0d6427cca295331f3256b47ba864d25f2619cd2e8683208569767a9868334ba5a5a857c9832ba242bc3f087df1f9142be58b92512daa2fac93c8b9d2c1e4dec6148f97199a260c4c48985303a32e4b04886f28fa2564c5a95d1271a261c355963f34f20f9cb4784d331a6577cc239189215e342c90a8981270e2ec4921974b29de49bc8ba9acb099a351c8629ac1262e4afc6c294ff22da1d5ca3e92151302260c4c383e72162216caf89a1f07524b6cdb6516d965a65b48c8999b2e4e40e48b68d97226b4bec89a538da8fa26243eb8937271a260aae8cb1724a25b545f59279173a583c9bd8d47316a51f4add89891a3e1024c6b89871a164abcce183e7210e0d0c6149ac1130648547cb95d134f226045d89971335a4e1cd6d97f31b0a633c90a89812daa361402197f335b64e1c5d88b1724a22fac93c8b9d2c1e4dec6148f972b76574468589870812351c4c495af0a36131c2669565165a65b484e9b092a6e4efc95694ff2752544c92597e7343a039c08f80e3220a612ac67d8cf28fa48544c081b1008603e4ab2964904264102c67cb2d32da4274d8495372b124efc9568d9729fe4ea49ad98ceaacb51f490a89810362010c4ac898910de03e407a80e92aca5f9cb248f9936ae261482088ff266d635e4c4893728fa6b94c6b8982b16b64acc5a539da4a22fac93c914126f63e5c6a3939d2c465e7ac5ad8b51ece574c4c14f47930a3b748768f46a73b47f49b395131ee65e54693907f1f9d3d9e7b3939d28a6365c202955b080a514c6cb8297273a25fca3e98b50b7a258c4c4886f2e566accc3599451306459c7ab83290e3617348dd8f85268e5554cfe88131002188497298170c96230447b994b241650749da9a7529d9556e4c384ef07ce260ccd6986b3245482e372920aae575cac4c0539db16a51f49ce898112fe216c4c491890b7a0d6c4c1871b0b9a673cd34951d2ab65a6491b87a10c4e3d6cc0b97e736b2261a7b3d8b51ece351cb6a8beb162e25fc9fe8b2b173a591c928927922824decc068ccd28fa26149ce99f1217646844c49189281242bc47f886f218a610465c938b204649bcc1f89871a165e546148d8520724e7ca7f95132e4e52bccd399bb28c6608ca0f4f0fa62e5924c224f679ece2612c5ad8b50cde260abf7c66f130545be4bf85cd247d62d6c5a94531b2e51f44c4916f052e1014bf784a113063c3cb3295392202261c1f39ac1321a617abf7d215130145be6a398b5162e25fc9fe8b2b2daa2fac5ce96472c26494493c914126f651f4add8989130a3334c0691f3130630a490a8f0f2cca54e4a8e9355273e44044c38d0b21764efcbbb916f1b0a4ea4a7f98cfaa26492ab87cd1f20fe63cc9c29253253e513cb8758b586b6514c6cb850112fe51f44c4886f316a0a5c20298cf1fde0e4c04f89830b9a5fbc38d84a1328e617c18f88ff2d9a424caae8f5b246e188431186252d321e943d492e50c96238ca4888c0b16b351cc5a8b1712fe4ff459596d517d62e74b238d1f24a249e48a0937b131221bc86295bb130a333447f89833082603465c91f32c1219e461499f1273e562ca1c96a7276213bc84393a92a263dcc6c294af3376414ca79982328c641fc6938e7d2e4e577c0e49908afdf260c33c8980a7635b545f58b1712fe4ff4595964724a249e48a0937b301a3334b0494391a3e26248628d0920c2349cbd097c52a263dcc7e758b592fe62d42e68982b16b351ca3e895906b625fc4c4886f316a0d6c58b8b9d2c26347ca298d9724a25b545f59279165625fc9fe914126f651f4add8989097a134c4c18c29242a6c747cb95d126aa26049cf89871a16634ca9b9b09210e0f9c6c295df277e4ab49b39ac129fe544c9258297080a1284c2f58b5b16a244cd72891f130e64041f3956335820f7498b99ad130a52a495f906f13061c6c0b293b127ea6114bf758b5a8fa2624c5a947d12fe16dcb7086af208e261cab189851306446c38d9094b16b62d4ab18987126e635c4c158b586b626244c294a911fe62d48808937130e0f9c98b8165323e4b7c3b897cca497261c8438d0b1a3e26146669061303a349c65c907f2e4e492ac5ad47d31ae260aa29d92b28a662d44c195d3931651f43559b76b16b5b545f58b1712fe4ff45958b9d2c8e584c928927922824deca298fcb316a260cc0695d3199e695c61493552176562cadd9261353a26148be8989218a620c33c992334722614202851b2b5e0f9c0e4947d12fe) (ReplayFast.packedGroup 6 0x45c46a395131ee66c748628679273e412c7e755d1ae964442c75d8eb2ba2262c6a398b52daa26248628b1724a22fac93c8b9d2b5e583c9bd9b63344a0f9c8a384ef069e30a428d9a871f2e622c8be840d307a6d749c398a51b2e69a46679a9d2aae2ec4921974b36ea42eccb69b6322f22c5c92896d517d649e45ce960f26f662d4ae8898b344a30a47cb9a69199e6d749c395af1306451c28d988b081a6294aab8bb124865d2cdba90bb350e6a746cb804f307a03148be834f09de0f9ca3e89631a8e262486296ef2ec632e46c2938b204649bca7f927b3376414ca7998232c72544c81c976d2e4e141484f84ef2b5e0c9c7f7990b012651cc812509fa13e6514ba684931f320a441c48375341e6db481297c922ea04dcb118e971f0e5f9cc2c9414b2db342c6c2974f2f3e4c5c0278b172fce03a4cb65557adaa13bca3e898910de0724aab990b31fd69a6b6a98b52ba2262cd12988b36ba62946cb9387009e60f48be8b1724a22fac93c8b9d2c1e4dec6148f97350e260ca3e9b6312c6351c4c4886f218a23fc8c48679303a5b4c8ba8bb11972342c92195351b0a5d2cdba9b07253a5d3c7ba97672c462cb47c39a6901f25f9cb638f951eae0c0c8e658a5869e0f9c97d98a4b6bb260c33c8980b1172c5c92896d517d649e45ce960f26f662d4ae8898b344a30a47cb8983228e6d8c6a3947d131243144c28ccd2952611c8c48679303a5b4c9c39409176232e468592432c123614ba59b7527165d3ca5b8d96ada751f4b698988b44b62d4ae89b631316260c9579a2531164e1c0278ccf162e4944b6a8beb24f22e74b07937b18523e5c1ad8d09130e19e45d892432e966dd485d96ef25fa32e4ae898b536c66894c45938713064abcdae898722f22c5c92896d517d649e45ce960f18526a1cd4e8d09355a19e45d892432e966dd46cb8ccf22fa351c4c490c527165e5476295131ee649eccdd905329e6608c6c29638addf51f4b7f89890d065bbcc12949733c23d441489a48b117260c33c8980b44b6d8c4c28983255f2624a3e96d3130d6d8e58b92512daa2fac93c8b9d2c1e4decae8898b1a8e62d44c490c51a3e10241ad8c29350e3e5cdb1917d255e60f48439a2513022ec49c3988b24865d2c6cb9b752a6e3614c978cb9303a333cd1c90bb24da53fc93d99bb20a653ccc1196392a264ea4811979f0a0a2e7458b98d52f0265b47a4592fb6c64abcc5a95d1131668944c0988b1b0a2c5c5ce960f24a25b545f5927918526a1c9bd8f97270e451c5d892432e966dd4a9b8d970a36421cc1e917d06b6347cad78d4728fa26248629b0724da53fc93d99bb20a653ccc1196392a264ea4811938b2ece333c94d96230a0a64bad12c67913055e0602780f501d243ecbf38f48a55f347c6848b1724a25b545f59279173a583c9bd95d1131662d46148f97350e4abcd4e9b63130e5e04d129897199e622c6cb93871a8e26248629acf1762490cba59b7523fa4d9ca898f7324f666ec82994f330463614b1c52af962e5b545f58b9d2c1e57444c598b51852260c4c4974119723424bc093870cf22ec4921974b36ea6d8cc4589871a8e347c58b92512daa2fac93c8b9d2c1e4dec7cb9a872a6a3a3484088ff1b2e262ca3e898910de43149578d331a6a4e14a419a471dad4abe9b395131ee649eccdd905329e6608c6c29638b25f030c0278409165a3e1c07c80f52fce43eca9d839329363d24997830f076a0eb4c97588b86b61024c45829709426334c2f5781af022602db1d5d113161414db1947d130a57444c5835b2daa2624c5a94a9255e52dc6cb8983162e49445f59279173a583c9bd8c291f2e3334ba08cb92c12611c9c386791762490cba59b75277e4e2c47f84091a8e21bc862995320464ea4a898f7324f666ec82994f330463614b1c5b63999a57444c598b513065b544c489852e8232e45f594a9270e4abca3e8679173a2c5c5d892432c1e5d2cdba938b0a3659fc47f925124f230a49bd984706b6102468f95af1a8e21bc4c38d0929de4204db188e30ee259247e48f4f271251f4ae8898b316a260c95796d5131221bc4c29b630d0223fc4718771285e1dcca78938d1f923d3cb2489873422347c5f58b1724a249e46148b9d2c1e4decc238d0929524e1c33c8bb124865d2cba08cb929de42046669b752716146cb3f835b081256bc6a3850f12a2257c99997951a4e5f14a898f732372365cc5f92fb22aa5094845911735ba024c8fd813b05c20b7cbfb817ca713520428092fb22aa50948459add012647ec17082df2fee48728dccd1f1b0a5482845d2fb284a024c07980f12fee422adb1cd1f2daa2fac58b925124f257444c58c29173a583c9bd98471a1252a49c3947d130626244c286791762490cba59741197253bc8408987199a6dd49c58d4710de122cdb196d51312122c68f8beb162e494493c95d1131662d46148b9d2c1e4decc238d0929524e1ca3e8983130a19e45d892432e965d0465c94ef2102261c6669b75271623fc1ad84091a8e21bc28791b91b2e654cbca9388b6c7520428091b8a903347c6cb96c129025024db15953ae52577c7ab99532b6d46e6a5495d113160d6cc5a91b92a1e073c8bf8f03051e114481381e903de3d2495f803b02ed46e6ae8898b316a52a4b3f92fb08120274a1252af962e4944b6a8beb24f22e74b07937b2ba2))))) (q (q (q (ReplayFast.packedGroup 6 0xd0cc9182af130a23fca5489f7057a51f44c4886f2cca69e49d84f0fa45a51f44c39665130548b658b92512daa2fac93c897f27fa2cac8a0937b32460abc4c288ff295233346a382bd28fa2624437922d1e1e260c61497ef11c65d6ca8e8f97308e2e7465c96472c1244449df938b29be0f2c33c9649273e6114a1c93a92a263dcc8dc8f592d5e585a8dcc4ef06b6648c15a82bb204a0abc666898513ee351c4c4901f23721404c438451073946e66cb91b91cfa5c9c67182cb2215537e9168f0f06b64c42787d22d09de0d6c4bf9923055e261447f94a913ee0af4a3e898910de260cd8e93f51e1e238a9d8c8e3308a4c5a916cd1f2daa2fac58b925124f2648c157897f27fa2cac8a0937b1852611c6848ccd1f2e2614bf78b9d2c2652a49c395d123fa42044c482bd11fe260cbad8cb9245a351c33c939f276148b64c3947d13126c744c15923a8fa648c4c5922d13061aacdbb522da45a537c6a39923131663accb58e4b1c8e51f4b6a8989162e49445f592791a3e670c84398ef1852260c90a97f9326a6c749fa8bb1173a4decd438d0b165a490c7cb95d12a6e48848be935b1b2e5624b118b4101ce0594d3b52219a3e537c4c1947d3246262cb6a8989363a342c8438c29162e49445f59279326a6a1c9bd8f9731d665ac90a8bb12ff22e7492195d12a6e625cc7793f5165a351c4c28ccd2eee5d049d48cb92a263dcc9c59221130a2c5c83097953542588a910cd2720fe3ed2916c97f3246262cc7598ef27ea260ac77d2151301537ec91947d130e59944c157dba3fa4e2c84097951a4e5f14bed94de9c8726047258e471c8663bc9169220b247648cc7591353123392c72181c9312144d64c186791301443e47f87a711c5648ec75898312fe648c9fa910f226a46446148b1724a25b545f5927916564ff48a0937b1f2e6a1c1a783e722fa351c4c490c53642421c20299e532563f2c955851b173a57ac9cf9537361260bc667958b204649bcbb684ef257a418cbba576d9b2e5db4d958d0b1b0a5d3abb6d17d13124314a7d976d2072544c7b9927b3376414ca798d852a4d6caea3e96ff2e4a6caac17d47d12fe1c6c2e68989339e60bc250964933314fd62e68e4b1c8e51f409c92bf27e9648ec918982a21f44d48c88c29162e4944b6a8beb24f22cac4bf93fd22824dec7cb9a87130617348be8d4731d665ac7258e4728fa26248629b2132562e7488781392ba254dc90692bf27ea3f2c9cf9b09277e6acc8c8913518522c5c92896d517d649e4595897f27fa4504d43937b1f2e63accb58983221e5744a9b992b173a48347e5939f3612516c09c947d0b9a391c72592bf27ea45f44c490c5247e5d046858cb9255a5c32d59cccf2b16408c9d495131ee66acc20284a1257a39bcbba5ab39b2e49eccdd905329e6608c6c296389f9719e44c1520d930619e44c05191a3224834c758e4b1c860724c48c2630a0a0274c48520d930219e44c15191a3224834a3e897f13061c6c2e68987247e44d47e5840531d63d64a3e8989052e6accca2916706525b249d98eeb302d3f2e6cb992b1f954646c95913522fa261c91f8ccf162e25fc9fe8b2b22824944b6a8beb24f2260c6149a8724d24dec7cb8d1f241a51f438d85cd13126c746848d4731d665ac7ac90c5173a584c8c891fd21024e7433c8982a73b2ec49cf939d2f3e430cbca86211a4e5f14a898f732f3a365c6c29520af3b0d6c20282970a026acc1c991672f3948364c18679130148fe89a98eb1eb251f44c4840506b6260c91f8501241a51f44bf98eb1eb248fc14b983f09421c6c2e68e4313120e741c9809f2d321d3446393d306521e7491b831ea47f25fc2e6947d2aba547447f898910de5a7491f969921e63d2c3d287a927e2215c8a188e3118a541ca0e921f1e0a484ac1fc679130144d689a8ccd130a5b544c489832e8232e45f5983f255e451cc9a98eb32d630a447f866f173a2c5ca3e86791762490cae8938b24a249e49bd8f972c12611ca5481391c8e392c95f85170a36351c86294b71b2e5f04b69929d2d26342c7ba88cb23ae08f4a7e8d852e9d5f06c75983f255e52a4204834f1c865f0289ad2af2daa2fac58b925124f2260cc1f9147326a30a49bd9847199a26144c49741197263accb588ff0cde2e74a3e86791762490cae8938b1f2e5824d8e8d0b2eee6ae4a5481393596391c72592bf27ea2cb426684d3069e0f9c6a38f59226a365cb4e9137273e40f481c95131ee6669c94e8f7525f26db4969838925b5669e685938b207a421c6a38d1f1a4e41fca7b91c8a55f26144c194a931d660fc72192af06b61024be0c1c904c6141404e81412f8160febf796d528fa52a44c1897f0b9a63ac7238e4b257e04e49fa983f1eb22614a8e96af199a2624ba08cb9162e49445f595bb24f24ff4595914126f6498c934996b173a584cb23980d1852574485d938b20466ae46a390c5210e19e4b0b939f2da65c9c6858e7d2542669c6c290392fb6518ca7f96d6a0974cbca6d5617a0465b544c4974119722c5c9288beb2b7649e48a0937b24c649a461490c50cf24e7cb938e7d2c2d60febf78983130e63ac5ce983f1eb251f44c2951d2d5e342466696d513125d0465c8beb162e25fc9fe8b2b228265ac61496132ba24e2cbca925124f24decb23980d2eee347c69397c5130e56ec93192692176) (q (ReplayFast.packedGroup 6 0x56ec93095372102544c7b989871312431481d8d8528c65be49549295254a32e4cf4524f8cf2260a938d27124fe493c8a99052ad475a8c9c14fa3880a648c7c482b9052e3e8c219999caf4334248308d272f4142cea7b89891b0a431485951539ede454c6d696a3254d675e01a99d6ad5b648c0b18f892d5a675acb2d92302c6120cda58987068e13bccb29201257e5e2cd1e56a3a18a361a918d4e324613b1e96e8ec702725a8a81dd4a93246147c4c1903b2be6261cd208d972e3626248628f891b0a351c68f8c29162e49445f592790cde2e74b079a871cf6584c4bf93fd16564d549bd8f972a6e34247268ccf21764bf484094ff24f667941f697c3369611a40b1840522fa0d6c15c987f0a0a0724987921d2df600d41749aed20ea43649c5809b2f2a349cbe295132c7263c47f194f335de36b49c1907f2e1e5b9c5d8819d22753936c9189830a3e40eca548f8933ca0fb4337816308d210ec21c849d0cf210141ad987f0a0a4c3c8558e4d062257f2be1d9230cde6d2c28f8f8908d2058c202898906b66c7426b84c92f8661fc987809b2d5a4872b4ec8ff2d3a620281dc9830cde0d6cc91851f20764c4468499230572260ca54971b1312147c80897d120762c5c9288beb2b7649e45ce960f26f64e1c82a8439087640acb09974b301a47cc6c28d97369643146a38d1f213630a4aee9777210253fc93d8c291a12261c4c2951d12fe4ff45958d971312431468f8b170cf24e7c8308d272f8a544cb1c98f11fc653ccd778dad270641fcbd097ad19723ba42ad88eb0ed61d1c42296fcafa340ec58b9251130652a4b8d8beb2b7649e45ce960f26f64e1cc91898920aa10e415c851f087640acb09974b301a47cc4bf93fd165636148088d9736962614862835b2fa2351c68f8bff0a0a0724aff909b247230a44c38d092bba58d4b4a98972eee4184a7f93671a4e49ecaa2503bb246260ca54898920aa10e415c851f087640ac4bf898511fe21bc808835b2fa240ec1f383dd20de3f4481d83e73246147c7f9898329525c6c4c49055097e058cda5835b1f7a648c15c851f06b640ec1f383dd07fa101c7f989832952262482a84d7097e56bc0b18483369611b4b758f772cf660ac74a8283231e01fc86c8e4d1c9e06ccab982f72b3e3ac4c4656eb930652a44c489373246415481d84390572147c21d902b130a135c26492f506b60f9c1ee906f2b2225fc0b1848310de5f44b7588d91f925b6cb198f4f22324c2c86c8f4b26ea66227ded201262e436472799d6a077260ca54971b1312415426484d732462c5c9288beb2b7649e45ce960f26f64e1c21c82b90a3e10ec81596132e9660348f9897f27fa2cac6c290111b2e6d2c4c290c506b65f446a38d1f130e3424d8e8bff213648e461495dd2c6a5ddc83090811a4e53fcbe2927b2a2658e4b4a907f270636b48a9903b1fc63ef4952929f2d6a19e45d85695a4a65eb4b8b90cb0ad21884b4a9322a0ab56bcc91816309066d2c1ad82b90a3e6aa424d848d20aa5a3cc91851f06b64c4cc91851f05726d2c24181633552126c24690550e36261480888ff2d3a21bc1ad97d12b222564d8e96c1130e3f2487996792ea15a3e4bf96792d1e261c1f196bd363a0b84835921d035e5daa82ad5af06b61414d0381c920aa13a4b5281af04be088c90e982b264600d4ca09782b247648c15e8989055e261491696d52a3e260ab6ad923055e3334b6a8989057a261447f94a923760ad415d90252eb632e443788e311da30a458b925117d649e45ce960f26f63e5cb049847270e635ca3e922d2312351c86299ab2266401c99792fb026e365cb81954d1762361492195d127165d3cc9182af130a260cb69922cae9f342cba759abb2460abc4c28983245a5b4c4c358d7b2460ad415d9025237648b4157898511fe52a415e947d131221bcc6b898311c61a044c386ab3356401c97d945d111e5a4a8ddd923055e26149168989057a46ec7fe898709de648c15a82bb204a0abc4c2897f057a23fc91698ab0ad21d5ca3e8963295227dc4c4886f358266b476e89832a3a5b1c9729887274e68a495f964923b546eea8f89829dbb648c157922d12fe3b744c282bd28fa26244378983237640dc34099be9ffb648c157898512fe0af447f922d315615a442d8edd28fa16f43ab89892312258c4379009103a3ff432693a7118e45bc4c1522db2460abc4c288ff2daa52a46668d47057a51f44c4886f162e49445f592792b76347c9169935245a52a4c489030b26b262cc9a9567303a238c9bd8cb90916498c0b292ed130e342c843834334f23d6409c90e52a9a260c61492152d46095493493f51f2e390c5968d97253667c4bed5a79a8fa52a4976898702ca69e44c152edacca260a818d923055e52a44c4886f130a23fc15e922d11c60ad415d9025206244cc9979845203e4bb2818d22d29526244b6a898928fa48b44c18987363a34245f58b1724a249e4c9182af10de261447f82bd11c623b45ce960f18524decc2395af29524e1cbad8cb909160d6c2048d1f199a0ad46a390310a3619e4b248bb122aa4b749218d97312e5d2cae894ef27164d9ca4093c30a1e41fcca99796a0632624a3e922d1306261cd8e8d09162e21bcc9182af130a23fc15e88e311da2e74b0794a91a8e40c4a37522da95225fc916898b1e1e260c9fa964934f3) (ReplayFast.packedGroup 6 0x63c6c78980524e546fe9d490c2af5b260cc03867913013b16d568ec529fe544c93d96393376608c939d4f320a5430e9c58d1f21854976bcf8ee9a2fa5e52924cf591fde5d341778fb109163c8ab51cf6f30465a8c9245a7fb4fe262a861d0c31dd2347c684898726ce497493997acb64f342474690c321026c9a861cd091d1a4e2cbe7cd09130e4d9c92e97cf21855f169fd95d0aef7347c843977ab58f3b14d6397c49fbf262cd5888811fbe46fad58dab12412262481d898b130662144ac86ab2cc2648c8338985351612741589073082661f4d8e8871320265c4bb98291009e120c0b181ad02725dfcd909b6d2d06594c38c9a34b10b6ac404e9a8b04c6419c4c2992308260ac4a4a832506465dcc14892092ac66c84db699910a3203140a3959f21e2087ad45c9830cf22602904d03b130e260cb32992320ce26149049ab10826013c24e9a8b056261f48398263310a0274131967f21e265a40a39720a41355fc4c05ab1b56240ec4c5920912b26afc8338985295222044bf9b210686260c7bd86ab0e3646749855209b57e419c4c2917d199e25fc9fe8b2b162e49448a09209173a3f84b0994a9270e4cf461494cb2176260cb8d8f9b2f3e408c9d49af524c26a749df8d472a263dcc5f59b212a52365c81d909b17fe421c68f992121662ec483f8f3928556afe81d8987357e59944c15abf9312347c8338ccf12fe4ff45958b1724a245049048b9d1fc2584ca549387267a426c5ff9abf1852577485d9af524c26a744c2917d1a1247f4ad489832e362facbd5979f2f2a349c92e8d8524ee40ec862992302c6120c1588d47080a6644a89957f17623ce494f98f32166518c6cb96f9257a0a5c8e192a91f464a9428c8ec6b24319e44c15529a0ce2614c919529324256047289228a0cf454ca5490672cfe648cda5809d081249c44c189892076262c355939512b221c415c9b1d237a261c88083e721be4c5cc87942732664c2c46586d12111419e4c1866f20ce49c44c1897f0e3640ec4c585cd29522624355939512b221c4985d92309066d2c4c383e732024c2c8739316a0cf49c44c1903b2cc949c68a99270a7cb333485d93e4a4e352a4c919b4b24e2419cb3c809d04c60f9c15c98e5130652a4938992309066d2c83382b92b1a40ec4c5809d0812098c1f38343131221c449b9021203e6574bea99950a1e58640e588ff252a56b4a2296ecb1cb11d4d039b6d34664b6c1c398e4a0cf454cc9194a920ce12749389b23080a0ae40b199cb1b2e0a5ca9492572b0248a4ceb985eb397672c4c194a92e36262481d8b1724a22fac93c8ea12b7630a47cb926121362ffc4bf987b269a5774a9b9271270e2e74b0997ab36124efc833917d27fa2cac8438d471a3e4a5465c976720464ea4a898f73216641fc6938e7d0cf26002ce5cb1724a2260ca54971b17d649e475095bb18523e5c930909b17fe40ec4bf987b269a5774a9b9271270e2e74b0997ab36124efc833917d27fa2cac8438d471a3e342cce58d85275253fca8990b320fe349cbca95152afe2ec2833d06722a62c5c928898329525c6c5f592791d4256ec6148f9724c2426c5ff903b12fe61ec9a695dd2a6e49c466690bb277e4ff45959087131243146a38d1f173a4e1cb0997ab28724ea4a898f732c5e351c9388c2921362ffc4c194a92e362facc3d934d2bba2c5c92892791d423e5c66690bb270e2e74b0997ab28724ea4a8995bb24c254dc9df8f7329c958be68590611a4e41fc6c294632df24aa4b1796b5249e2ec2a72c98329525c6c4c4903b131624dc614909b17fe2fac4bf987b269a57749c38b17173a584cbd5979f24e2648c9029b4b27fa2cac84390c51a8e347c94a8cb929ca260cb8d898920764a5465c8c2917d62c5c5ce897f27fa2cac84d8bff0cf26002a72ce7d1a4e41fca728d972a52493c5d88f4d2ce24904ccf54e5a07642cab38c14d2ce21434a7294e936ce5c5caef97a925a93d364c581cb21e23d34bf8524f8cf2260a938cd472952648c4c1898724e219bcda5924f33d2098c0b1804f232a5b9c68f8c29162e4944b8d8beb24f23a847cb909b17fe2ec4a14934d2bba34245ce9b132c6a6c24ce593672a2656ec9309537312e3dcc81d958d1b2e262494a8cb93336349c83f90b2a4e367a48a994a913065c6c4c48263013a40ec4c58987126e408468f8b1724a22fac93c8ea12b7630a47cb926121362ffc9278bb128524d34aee95371a125ddc8408ccd2b1a365c4388d4732462e74da5938736265b9cb1a936720c2544c6938f7320fe53dc47f929524e232e4952929f2e4e5ecc6718ce52f4a5c5483287d10396441cbf6894b20da5074a0959e99306262481d898733d24a54b3a59e9a2a667a2b3ad17d1a12493c5d88bff162e260ca54971b17d6426c614897f27fa19bc9c38b2b173a5454bca925124f23a847cb9429269a5774b2c96353612672c68f8d272f8a56ec93095372102351ca898f73197259d494f98f33246260ca5489870cde120cda581630b9a493c4c490c51a8e40ec6c290b328c6365cb7c814d0a1a4aa49528d33270a494cb739695257e39dc09c81cb2efe4b828a9c66f130567a66a38d1f1852426c5ff898329525c6c5f58b17249e2ec4a14934d2bba5964b1a8d0920c2349c4bf93fd270e2cac5ce96b5253e63cc92892791d423e5cd8499cb2f8a))) (q (ReplayFast.packedGroup 6 0x24b44ac81c935a20fbcda2917705de3adc8c18e410cf259244c097e1247a573a8c1d1832c925f82b22cfb1039258344c4887735a2648c1f781f703f604ec8679833091600f4ad79475366e45dcb22851b09ca3a74d274ec1b5ca58344c4887703926b44c9183ef130e4b5c1a7808723ce4044c1a848b11d6634ad72d60d32466b944c39ad5366e5834c919ae5130e021c1b483ef09de479cd6889131236404401e99ff35aa4ca40708e811d820a0c4c483d509a65f247659835288e3a64d30848b11d651c2d68d60d04a6648a9c9d3931e89503ec9188e32c9251fa923cfb1248d5e664c2917d199e32e484d95dd27165e545f597ab2f3253ec8bc940eb1a7021c2778253288e51d4a1d95c331a600f47a4932935a2038272ec93710ee3972a1dd43b23cd583615c960d02ce0744a549acb2f5a6a341f7803d09060bbc12991ed026e52f4b108e64ac1b260cb0694a925666b2c129803d07de120c177851f201a68f44bf89891e326af4b08893735ca21c44c18f89130a5644d3694871192232cc99912d2ae2262443894a9007a094c78c8937357a147cb089487355254cc7c49a3d12fe22b447096b0aae355c42b587732031583633c8980b59768f44bf89891e3252a4d5e893735ca21c44c19acb0a3e58341ad959122d641bcab489192d0219e44c156819302058c337968111d63f24cda92e32db63e3aab4d4a90a3e5834ac889891e3224dcd7289830d0655c2959d4a9218e4acad1ed4a90a3e0fbcc215611a95210e421d84d52c213c66a548987069e147c8638f19347a10e421d82c924cd42460e483270642671a806d4a91c6a38ec05f900cb3ff0d84cff500592fe02ec8029090a09b41344c559c7a196094cce39568b3b304eccec588f8a3e431cc4758778c4e0382b8ec1cb03925fc2caec1ff21c604dc80f995d1e8a3a6caa150e784a6058c873971cb27f261c1f5993ead435a84c3b5a6384a6058cd3181392919698ed469a62ad4739047238e492ad152a628f94a8b51f23b4d475a99a80262c27f8c9871fe26a62b50c49d2d413b2e4c384f303f63b2c8f3543b9d5a50ea8d8c3ef1e8a50040199176a36b262c8da91b10396143c4ac92f4a4ff4404bc64f83a8024c52a8ddb372a353ffe2ef85e3268d445ec5f886f222d5b6e01e96db1ffe12147c15a2db45a262ac23d37b308d68b64ac9a2ca573120c95c5807b00e6ddaa7bccb922fa453c93450699efe538c9bd8f97185619bc5ce938720d15346ca28e5929a13dcebbb93a92a264184bbd8f7329ee49fc94196a320a54ade1a192b6a0d34fec8345a8f84a6122c01e92c0ab4b02ecad255b7852a56da8a0c9952ae6121c90e5011930e0faca1d5965810e096427a81fab00f601c4c154a9a95265948089922b2cb52a4c91898313126ac4cb29141351e400443888ff1f5a3dd48f68fd7087261327ebc989126e6b94d58895732463e24ac88fd72ae16a3ec9182b9130a6a3c206866f1f12058ca4a8439087659fc812919b1e8a402ca808f03257e5bea800d14103924004c915141b56265944c19b771312648c4bf914135ca5bc4a4f81cb0d621acc7a3866f1f126d2c25f84c91cce262449b9ab112ae43b47eb95709ccf68e497a8e66a2830d6cc918983228225fc83d866f0b9a1c6c0b1905d039225fcd5885bd12c656bcc918985093a0ae44c4905b33ca1014b2e975722020f8cab996fb1f8e65148b392371f324d1c4049a0f2e79399e7a490cb1cce5ab283dd1411306648c4c2866f1f12058c83d505db6ee07244c199232282261433795af1f1211a40b1849d12fe173415c8989356213bc82e9a7f20b213fc7d391572ae6487401a951932ae081410381ab22c6459cad05141b6ee26244378c29162e49445f5927912fe4ff4595914126f63e5cd439ab132ca45e46cb8983218a5edc5ff8d4721364d34aee95372a3a342486c9777355a584c3378982ac272e749c396132f564184d6395131ee6486c93d98f106b63424dbb909b130625fc2e693fd1656365c614898917d62c5c6c2938320fe4a84b5a905b17624404b4650d993066594bdb99230cde3e240b1835b20f756bcc9184690392416ccf2965d20f61414bab83e32ae6487401a90d91cd64c8c0f081dd21b55476aff9922ad1b15b4b4657b7b56225fc42d85cd1312258cb7f97b7339e54742b592e72d825b1c3cf9816b2cb261c1f39b77130e13bc0e499df32126592dbbdb77130e3f7ccb78f7b32460ae4db7996f12fe17344c15b77b2de6ddcc9182b91ef6670adbbd96f12fe17344c1596f930665bc4c59ab10d466ddacb7dab132de607c9399adf3562261ca4499230a3e39ec1ad9312a9636b1ca58581fb2464044c0f8988ad1b242cd58968d12fe3bb4b3396d110b64b94aa794932091607ec919ab132de261c939898511fe2524c0f851f05721d5cb3e897f2cfe2384903906f24d64364d5496bd1f6241bc400835b2c0959f6939898511fe6ac4b3e98aa9ddb6ac44bf885b1dd965bec919273356265bc8cc992320226ac4939898532460ae41a7851f07ce55b43ab981f11fe481cb3ec8e1324549ce4c18679324649cc28f9ab1130259f4c9195f324e559f67c48439087659f44bf85cd302a0fc4cf2567db2460ac4b3e989f2bce5a12b33dab112fe1734b334eedb5623bb4773527393166ac44c186a336ed6016bcf917d2045) (q (ReplayFast.packedGroup 6 0x500407093ad2de93a664c197ad130e13bcc9195511c7e3a649a798dd2f5a261c2778e992356221cc91825329f2021c1fb943b1e9226249e3898135aa38fc4c288ff26524494c224e99b246261cbd6808704a638fcd6a803d07ee13bcc6e943b29f23d249e38981257e3b2caa893d72c923a64c91803d091219bc90e4e99a652146c070812b1d3245040ba98d2b23b26042528ed5323963761a38986a78f19e44c159c38176670ac92c987050664949e34f6382be648c1fb932f28023d8ac22c8e32c92611299fc987010e13bc1a783eb28756786193804705de6784be659b1b362238a742c253027206b4b2494daa957094c09b94aaa69f4d3c742933eb0c30c8c19292d530c15ee612981b12f7148aea5480bf24554ade95b94a8b5cf094c0b1803d09066b9ab4ed69d1311392e72598dc9fe319e44c14e3f9c7238fc7f84f6f9ede66ec9415177857245dabccd7ad2f315c5e38d9716b27f64fca5455c79c7638f41b395c6b27713bcc9d53dba7b652a2808d01129516cded9b94a8a1234244852560d868e58349884ee99dd24182c02d8052871497692e9060a6434c84a54d4a93245491ea5d924705e5433e8678f231f716a1ed439a9ca8ab0d6c1af945513056066c0c9a02a4f749eccdd98231edf3dbc8294f7f97622604c038beb1efd5eb6bd69b76a9e76ddc5f58b1724a249e27b7cf6f2c1a53ca9edd60d27b54adeb0692b69cbb39744c559d9b3b2262ac9dd93b13153d564ac898a9d8b58347625a7dac1a69f2d93d60d364d66eeb0699baaa435834a904fcfac1a3f3abcdd60d2f355416a82898ab1935834c64536da6da262ac7cd8f913154e869d0898aabff5834aff5435a86a262ad0bd60d342d68aed15898aafbb5f744c5595bb2b6262ac13d82713154196832898aab9b57344c55961b2c2262aaa4d54913153b36b068ecca6e74dcc4c55691ad22262ab37d60d2cdd5326b0694c8ad8b5834b625085ac1a421299fd60d267d5366a6c898aab0f561c4c55411a822262a82dd60d20b5403eb06900ea12322244c556018fc2262ad00c6b3131554c63ed898aab8321c44c55a4b90ee262a8d5d60d2355623e358898aa7b7262c28f835b27b60304c4752b793160d6c4c5851f05720fbc1ea80c1311e262abf8c98b0d661f74bf851ef9f4a47bab8bcf770e3e5c5c4c05ad1b5625ccc4c4560d931258344c19ad1256e2474d25917732461ac435990dd123e0fbc7e4960d324657043a995313401692e4c192b70d56247448a86a3123e072cb06992307de26141579a4b010e261cb0090911eaa00e4a0183271f624f0417795ef0916471c7918f3b20123d2c41d850506b6602c202949b2a5e4aac25e851b019643048f186790406567c4c0849324994246b06992307de4adc4c282af3496021c4c3960113061a8c0e5803d2b5e0d6cc0584052a5e12f428d80cb212158064c186b10d66247cb0696012a91424684899c727820bbcacb8ead2182121cd495a4bac1a648c4c28983256e1a8cd6883ef34965654cf25a4bac1a648c01e92b72c1a648c4c282af13061a8c0e59ad107de4f041938321219607ec25e99e4a78304ec9e0891d122a0bbcd2582f2a78326244c186b10d662454475868327814adeb0692b72f5a648a95bc983256e5834c91898935a624dc4c3834f29320fbcb3489830cde00f4d6899ff220251d499480e11d02646414192bf2cbe04e4b5b904aacbf5834c9183ef13126b4c49b9669130e0d3ca4c803d35a267fc880947526520384740965f366e5834c9183ef007a6b44cff947526520384c8c898705063d240948e55069e693c2698ecb35c94ade33c8980b5cb260c33795af28ea59247c59a4f0a364502d69dad32c1a6b444c4887735ca24b48bb9923007a4adc03d80871d8207241f7946d06b63adc4c08bb1340e694cc05989d2b7212f4ca080cb2122517cce35a53985225645f5960d32460d6c4c19ad1131221dc8bb83ef23de2cacd7c92791d423e5c9c39a53350e426c5ff934d2bba54dcd038d1f2b5e00f46848d851a8e261466697770cde60748408b9d197253fc9fd90c32f56544cbd094632392365cc5f94871f626804a2b92cf222e571c994813b097a146c85e9914b5a75834d68898910ee45dcc9192b707de034cd695177b2460af41579b37130a04dc47f940ea56f5834c9192b7366e45dc25f9474a56f56bc95b96451d826b94b06898910ee0724d68992307de546cad792b72c8a3b04b06898910ee0724d68992307de133425f916b03ee07ec09d8229044660cca2b99f8aa37546c25e851b2b2a07ec8ec813b30665d32a8dd60d32460fbc4c483d522d6030405f8eb71302681cae3951b2b5e583443b892d12b20724287992307de0a441c68407130a4c8c8ec981d2e994ade95b8988ac8b3b04b06898910ee0724d68992307de3ec4b22836109aa13041b381f70276433cc19848b007a51d48bb82ef265246c40708e63338d59164c1866f35ca58344c48877125a143c7609645097a648c25f91771d6e2604d0395c704fe0724d6890e31f62460cb06898910ee6b44c91803d1f6212f425f91771d6e260472081b121de58342458fb135a2648cd0395c704fe3d24b2498bca1df05dc8779b44a3073d2486593e9340657a42459b449d6f19e44c151779306648cd9b9a070cf22602da2d60d324600f427484ed1306) (ReplayFast.packedGroup 6 0x333c862886f23fa1014bf58291328a146c28b9a3f35b62604c038989303a26147e48f4f26e2648c9af8f4505221014ca285b71db653c42eb8253311e5fc443787d9234e49fad1fda3f2a2652bc7b798232c72365c2508e58a6cf347cb739366a5bb49fcc475a3f9a3e46fc9b39a3f23ee4b7293fc1c9352e680ac16cfc9311e2624bf8981d130a49beb209922a243648cd6d8981300e4e1c7e4988f13125fc4614981d130a2fac5d891210cde2e74c0995d127f6590459551219f92623c4c497f1303a1d1c4759adb1302601c0e4992304a630a46678985131221bc5f58f7f311e19bcb24981326f66a1c7cb90bb2b5e45f48fb9a3930fe448493792ad1a12464cc1657f1aa2e5fc2b55d6ab22e153467469aacaf9f408c8b853a99a3e4ea4be74e59931226142029adb1302601cc4799230392431c2828f452a760a4404a8e59328a58aca688eaf3266637c465927eab0f4e2cbca91fd1d8938ee1ad905ab34b0aecdad5af18392141497a5231a6c2281caa05adb8cf2260aaa8c4ef2aa16d9edb39adb31bd3df6994986530ee3df2d7dc08707ee03828fbc13923ed5aae0e496ab20463424db39adb30594956c038baf24aa6bec9189af11659421e6858987210e6ab2979cbff25e56b3627b9accb11f623ccd2876b130a648c4c38e3b069e561c28d8517220640447d8933f131223ac437993f2327260402381b1006e601c27780872326072409d97c923966a5c46591d130da124c9b4816f215564fe88189813246261c71d834f300e094cc9f59a59c76261c1a791031302601cc918253311e2624b2497412eb62614c9f95333159561e71d960d130d440e33c89829c7726244c1866f311e23acd259923130e021c71d910307d6550c7d895872bd2094c01e82e52afe6692881c987311e260cc9183eb04a638ec01e91031dca3b8c39f995b0cde59244c092c93496648cbf0921d05ca68aa881c9830d06440c7708fc8a207260c4c383a707463f247a7944f130e421c68f8983311e23acd258683209a648c71d8d4707d630a488180871a16508c4c08bb11efe601c95f8beb274204ec09b99311e8a5004ae191ef220264040f08b2b2bd268b487e95791826538c3c08bff173a62fc9a6906933624fecaee984727ca5eac7b953a1b246094c87e964929b543f633789829dc3260c8268ee121f964c64c38139203e561cc989542a2072624d259923130e38ecc4783eb0182440cc4788eb32464d7c9d08984a207260488182bd0ed60f6c20289849c770d0c4c3588f930e0d0c4c1988f185219e49c38e3b2f5a2fac74c989d324626243378b9d286e49e44c38d472c92649484d9a4b199a094c04383f7007a32e46858bb130264decc238f972c123b2c15e82bb357226244c383f7220268aca1a920105a24b7ad5cda2d17fe4d34a7795dd27166ae4c4d93fb165a2cac86f80bb04c63d140708137028e03bccfd940e9d9732e4c4e8ccd2f5a2fac74c9923131219bc5ce943724f2604c9bd8f972c12611c5d893871c76261c6a3825307ee021cc928ecb2c9200f468599c316564fecba5911129de4e2cd5c989b22026584be494f9265261949338223262a038475c8ed32f0d623e33c8980b0d361a49bb9140b1372624d2589851a16261cd1697ab20c240e4a89989b32ea623cd0090dd2a3d626e68590611b0a53fc4c3977b1f6938eebd68beb1d326274c9189890cde2e74a1b9279130e351cc929a4b1b0a333465c914f1a1638f47a98e39056a38eca1a99c317fe3a8433c8b2b1f2e26045d898130d063f24a9a9609270e4fec9a6989b2c024444bd594ef277e41849d494ff2ef63e347da5925b24659241298987010e0fdc4c1866f324a0a04ae191e103ae19e4a6d92c9130164964c3992313060fdc0e281c7280264943378e852c92021c01e90f126526944c329b211c6e3ae476993771caa6d047a489811d0251848f384f522816c86c918253007a03040704e3bb2463a644c49a4b286a68b44c1589d880a648c74c989d1306261c4c49a4b1c7600f404383f704a66c8407080c1055e4f24a1a9a2d22d651fcc9189871d32260c01e97ad010e0fdc1299b2101c20304b248e85313a38ec15799d51312692c1e78ecf1daa50d4b168987027604dc9238f451fde0a0474791e0ac5b58b433c991ca8ff38ecc91989d130e262474c8983007a5eb404383f704a66c8407080c1055e4f24a1a8e852c92692ca3f813b026e491c7a28fef064e3d4c113996532b951fec9183f7007a67544c497ad04a6021ca3f955103fe58b427a822323b2500cb1e983523c56596cba9a011f914f261fb803d33aa5eb412993c91fe96c864c39b21019a648ab1ec3f7007a6754bd6825335465e1cb1e94bb219665949f653c9a79204dc1b594032c5938eec91989d1d0a38f471d97ad04a6261c04383f7007a0abc1a880bf33aa477c765986501c239cc75c840b1fde3d24a5d81292f0f121cbc3589d930e627471a8e3b1cda1014bfe589d9d0a648cc4e813728b23d149af957f130162760e58e99130e648c4c49a4b2f5a62741af92d72af96276742945932460714c4e5459855e648c4c3808707ee0a041a691e12806407a742d923130619bc74294589d33648cbd689871d3204e48c94e99930e0d1cbd68e9932466ad40e793c71302261cd6a8e3f09de5924129808707ee00f48f3943b2652)))) (q (q (ReplayFast.packedGroup 6 0x304b398d09007a094c1f795a512fe54bc4c28c2916562fac65c938735e259bcc6490ed1a3d63266669af924f26b6c5d894e326f63e5cb0498471b2e26149c28f57311e6324a7792ad2e965ca49fd969d173959be99092fb2cdd54bea9798cb35b62604d7890ed2ec264aca7b552fb24649bcbd6835b07de54bc06096731a123dec2028d47319645f46148beb007a094cad28b2b35f249e465c914f270a391c7208d1f319a365cd6d90c513022ec49c39af129c61c6c9bd8f972a6a625c74686a90d4e3614a7f927b2c724374bdf95129d1b347c9c2914f18526be493c8bb129c64dec7cb9535312e391c720930d173a36149fd94ff2e966dd493d8e8d24d258e2bdfcccf2f7e4d9aa3ac253010204dca3a81ff096e39d2934d3672a25632ec65992324de5eb49af967335e24e1c15784052b5e0d6c1f78253007a391c93490ed11fe19bcbe6964905de05ec17e8323359a5d72934cd0935e21c6c157840506b6648c1f795a516564e146678d472a5e3dec93498cd09423e842de9167246e4d1c40488010bce3ffc86a52699972453c8be926918525eb45f59af924f2365cd6d90c5176219bca718b9d26f64fec6c28f972e964d82c65dadb130159ce7238e4135aa13bcb3982813196402ac2bc1f513c607fa805d00b24563d12876d88f21da623cb7f8fc8aec3648ca8597ad04a644040e496a2a6c36dd4ac354f7b5b62604a8594f724de648c4c4886f057a4d8415e992326be601c8128f532ec23ec434198570ef24a1434088d5219d53ded6d898124de542cc039923131221bc15e8f7f17d6604c9bd8c291f2e56bcd1c840506b643146c28b9d199e53dc8be803d04a64e1c65c8bb12582391c9c2808126ca4fcc7d897f50a36351cb208b2b27f65d2c88897e1080a648c1f78ccf29ee45f401e8cb9300e06bc9f682ef328a05cc14b95511b2e4302bf0d7e1265e0a4414099451a1257d49f6958726ee473c6cb819136014fcec91950b06b64b049b29adb1302601c040926f057a56bc1f782532e9a4fcca6d817303fe57d428d9360a9b749bcc9183ef35b62604c0382bd2e9a542c960808126be094c0b294db026e3d14baf8fb326c14fb628d95af06b64fb47d98ecca1833424ac357f5857a4d84c914fb3ab5e146c25d8fb2a5836b6c4c0926f2a16262443782bd34724afcc0395af32460fbc01e825326c248c428d80bf25825d34bfa95f50302430499784bb2ebd4b06d1c92bf080a3ec4bf0932f0522651c09c994505a64b02a85d26f35b62604c4799232a1659943378b9d30264e1c01e89892a2e5ccc77282bd2a624c24772988f13125fc434090dca6132614984971d07de4924d6d8981300e2fac5ff934d1efe3a8484d964b1972333cb048d4722fa648c8a795351b0a2ec4c47835f316230a459592f327f64e2cbd590232f9e4ea4a7d94ff2a264c9c7da977b1a125e62984d5311dca0af4c479adb130249bc33789892a2e5fc4b32950b26121a0486e5309880a648c1f790c7007a094cd1c93091fde651c7a482ef05e60a442458fb1265e62f2984d1f726124cbc0c881932c4d54c6c479adb13022624a8b97f12a1646d4a988fc89dcb623cd6d8981324649bc33789892a2e5fc401e950b1dca5b644c283ef34720abccf08f49236a54c47e456d9b11e2624bf88fc92a625b62772dadb1302648c129816523ed49bec47926f1dca3b7c3b69411350e2614ba08988a8235044aa45a8793126b6cd43926f1106623c890978d22025c943b6975b2a66648c4c0980704a604dc0e681fd02be051c4c098ad21960a2c1ad840530fe38ecbc98517261e458a890d26f0eda5d6ca99974135b62604d43815f11964484c47926f2e4a1db4bad88a9080a539c1af88cb2a666b6c4c09807350e04dc0af81cd3246094c282814727d262b4c99987f331e3d2475490fb223a08248b190c109da501a890daf1315a64ccd1c8f48b50f6b6c4c0926f1ea6648cd9ed35f367949be7e48989303a2614c4797f124de3f24c4789892fe230a4d6d8f7f1302601c5f5866f30264dec7cb981d350e2e748909387199e43144378d851e9e2ec4c168b2b27f6574485d8edb2f566014a9091791a8e333cbcf8985324626049af988f0e8e4f5c6848ee91d8a365c250829725865e24a9e99d0aa432624c0e8ccf311e5fc46149adb1efe2604c038beb0cde604c9bd8f97217660140e4992304a626143a388eb10de0d6c202987f0a0a351ca90925d1a1243a4b069b232f5e145c8c955219b0a53fcc4789892fe20d6c68f981d130a648cd6d898126be21bca908d9709424bec1578e58a4df49bc4bf53d78a0a2614c3f8405300e07249af825335aa58349eb90851e8a4dc428b9a9732913b6e7e485b71db653c4c4789892fe230a4d6d8981270e601c5f5866f30262e745d8982d16564fecae885d71efe4dec7cb96492242648c129981d199e43144378d851a8e53fcd1f81cd35aa04dc97d8d092f72365c8fe927b2c7247dca8993670fb2469cd019a39219568fe7e48989303a2614c919adb13024d7c129988f2fe221bc7a78f45347e3424c919adb1302601c04389851e9e4dc420297eb0522651428d851725b968fe4c4981d130a3f247a7937132466b6c4c0935f1e8a623cbf8900b1b0a44846a394ff18524e1cc038beb0cde604c5ce8bb1305a2cac9fd95d11efe4dec7cb964904a6) (q (ReplayFast.packedGroup 6 0x32e4a71914f26f63e5ca9a9a3927b6260c7bf82af35b626044c4886f24623deca54964107de6bc4c4791792b0e673cd47910eb473347c9968ccf3472513c8178f491eb26c9cae893fb32562e72996dadb130221bc4bf871b35e223fcd47932d11c61a0486e87a52469561e9ed89831efe52a49378cb9229e30a4d9c8beb2c822cacd7c927935b62ec4a71937b1f2e54d44c08989218a365c6c28d0922fa351cd788ccf3472561ca2795d127f619bc5ce52fba95202fc06092fab51f23acd475231a9523dfc1579230b673601cd9c8980a4ab496492a8beaa5f74becabd4f7f86b63dfca5490c713065eb433c8981340e6a62bd6d4a92f5a3dfc1ad8d8513120724d0b85171d9a431c4c295ff1a122fac66693db1a8e623c6148b2b35f249e4c09984726f63e5cb04977721763fc45ce9adb13022ec4d03938727f623fc838898327b626144bf94a90e36418435485d70b6e480c2f29092a0c3260c4c2868304a66bc483090f91ea61dc4c2088e3265e122c01e83ef1f0541867e48982a0e341c4bd59aad20c253fcd638fcf2ab25c9cc0e8cb89f9f4f6c6a39513218a3f3a7f8c66f13055826bd68c2917d658245ce8ff113022ec49c397c4ac1319bc4c158139656538cd6d8bb09eff260cd6d8f7f0cde604a7bfcccd27b6260c9378cb918525eb45f59adb1efe4dec7cb9609308e571c25d8a0729520fbc5d88981130a23fc44381c92bfe34246a39af1311e6d9c3378982b6cf2e749c38253007a6d9c4c48d8522ee4ab48629aad29fe45c49c59795358e544c7e794af2ab23dbc86398b12e4e608c595963927f6365cbd5843508866d6c99799332dce4c54bcd97cd1a3e1dc4b7f8fc8a2e35eb45f595d127f662c459555c7930619bc9ed898324de52a4ae38cb935b63dfc5d88981130a57fc68497ad17d633346a3988f18522e74c0993871b0a611c9bd8f972c1245c4a5483ef308545c659593fb2ba25ddc9c5917129fe69f421b9401208969f666693db130649bc65c938b130a57fc684977713126b6c4c093872f5a2fac6a39af1311e30a4d3e9513358e46fc83097952f56577cb4988cb326557fea54808709de260caff9af1069e0fac93788ff2f5a4b0c05d92b7057a0ad415d9025131221bc471803d09166a5414183831d5e0baa95bc34f295262c4961dadb1302260c96192b7299210dcd9b52c3965625fcaff9adb1302260c47f94a9010e13bcd7883eb1b2e4b0c50d8569360e1c6c72585cd257e2624437955d0f464ebaaaec86f12fe173401e955d0e366b6c4c088ff2f9a238c47688e9243a4e6c7b18ed71e9e1d4c7e45b07abfe260c9378989218a361465c8c292f5a2facd6d8f7f1762538c9bd8f9725e66c1ca54914f2a6a6b54d9b90e127f619bc5ce52c3a5865d9caff898324de32e461497ad17d66b6c7bf8bb11656538c9bd8f9725862e749fd8981270e5744d8394a9131243146c2897f010e1734ad7803d04a66b546cb914f2a6a13bc1a783eb057a438438d8f7d05020e0ca2b83a1074a52a40e4905b0a36618abb3d5ff11fe52a44c19adb13025f34043803d09de6bc41f58e4b257e059490e50e1abfe6b6c4c09387130649bcad794a9007a094cbd68beb1972021c2778d4735e2623c1a783eb18525eac0e49aa536ce4384bb3935d2f925aac11194ff24f658e4a899ac71cfa5c9c725905b0a0a3334c6f851b30c2011c7c5963ca58719bc4c152b7a56e601ca54808709de0d3c1f79af10cde6b54129803d2b5e4b0c71c80c12cfe0584968926730ca6bec4bf91f7334a459c28d906f1d72189c2e68f4928923e0414198a1013e45040e4814d2dd14b0ec0394a9010e13bc1a783ef04a600f4ad792c31c7a073c05f98b9287a61940fd9afb013e146c8378eb901d66cd4827897f1eee61dc7c0814d21c2567c8b395730922474a961cf45258650faccdd99b296155eea00957ab51f648c01e848b351e5e14177557ba58655eadadc43525864cbcdad5649b24619bc129964923ed40be157832735b626040239923080a40bc3378291367a04dc0af97b8b55b6ab4ada95a8a487490cba55af19312542cd7893652cde0f34bd69923007a094c1f795a512fe173472381cb2a5e26141ad86a921da51d49948f531f916bc6d788e72acdf4d94d6d89811a8e59ba9b2d92306b65eb4040803d04a60fbcad2897f0b9a391c0e5936501c239fcc2b813728020f54c91835b24de5eb4040803d04a60fbcad2897f0b9a391c0e5936501c239fcc2b8137280239e427481271d020494a9789852b5e3924720851b096e6984b8b9457366a59ccc91803d1fe264ac9e5898122823a6c9975673b5e239ce33c89809c8f648c01e97ad04a60fbcad2897f2a5e2614ad7835b010239247238e73324649bcbd680c12ce6342401e825307de56944bf952f199a2614614835b17d62cacd7c927919724e1433c898117624e1cd7894e30e364decc23930d1f2e2e746c293fb2e966dd4a7794d121da46fc93b922b0a024c8497d96c526520f34adb522b9b0a365c862927b2c72351ca894e7381c261dc73f8e731d02615c915813728020f5428d867933be2604d78871b02ca6cd434198690b6e43e4b8c9923007a094c1f795a512fe6bc438d835b24565004a978985010214048768397052a402cbf48f7cae335c6427b839911fe63dc83799dd275d59be93797ad3246) (ReplayFast.packedGroup 6 0x545cc47dadb1306558cc478ff30a32261c80f911f12fe0fac1a1961f2d72457c203808724a2094cd60803d0b9a61dca21898102c647dcd739b4b09e665c2928c66f13053fcec47901f1fe6261a80fd563130e0facc4790f11302407c3378982a03f52acc1d9b4b265204e480f50f18cf2260ad6dc985300f601cd6d8980b00f260c33c9563300e43c4161803d07de120c177832302c626249288983354a261c337921d2572698ca8b8095236a6cf4b9998552a761464caf5807aac6601cd52898713124d7c12998e1044e020404a97332b826cb4c0c58e1aac643c4d52898713126af4a8b98e105865cccae090e7090a471c46599331e9211a4b1550e7aac643c44c1866f21ce52acab1935f218e43c41619aa5130e2624b99962b1f4a11d4a4e562baac60a2c202935f340e3e94d9e962b1d5a5712878d50b13056a96ab1898907d64d7c12982af007a6a940e581c521e23fd41409a2b2d46058c24192512c6265d48de850f363e5874bd856a3aa16260ad52d563300e021c4c19aa52d463fbcd789563300e094cd51920507d60b0c9af8fef06460c94a0d9621132a04dc7fa992cad47558c01e935f04a65a8c4c1950b2ac6601c0439aa5007a0abcc8d956307d60b0c01e8483216e601c4c4925104a6600c7d893f71e9242b4c7056a3ad46058ca5f980329566d2cab08ff527255a8ea858982a837506cab15b2d83966cb487853f7aac6021c11393f72d45558eab18981202625fcb3f99232cf211ec23a846f0a3a1464d68898707ce6ac486f8263340e639c89e8f451fea0a04d1995431d523d24a3083bd253255cc7ba8459354e2614cf29504a03f407c96d5679b246404c4bf9ad12cf2261aab1c6791305404e4c49ab12026558c0e590912366260cb008fc8aac7260cab1910132f265caab1dab13246260c15c84831312558ca6089872afe2604dbb990907ce11d479b9a072e9a52ec140803b006a3d144c38351240164264c49ab12982261cc91920513126ac4ab194c1130e6ddcc84898332463ddc28e91d9321655fc4c089892b826ac4c9988cb1eb254cc22296909eb3648cabf898102c606b47ac8981093a0c148554f599eb2260c8329ab110b617344c498e7215652e48b39af72e221f2480c88fb1df25734cb9590bb216444cd58957f130263a44c495c12026648ca9984992fba40a4b488f75119252e496c511391fe444cc918989356253044c383e710b61d5cabf898102c647c48b390ab35824afa7bbc989356253044c39b773212260c2e699232afe26040b195c12026261424e832106460c947f792bf1eb2639cc9990ab1eee098c96a88cb22ce5b2422f874f11ba22facb9c9892b826ac48099973209a65d2ab1c989356253044c395631306261479b9b771312583cae09ab1304e232c809936d17d653cc92c98e91d424ff484d964b24c249f46668d972982342c61495dd2eee421cdbb98e921364ff4aee8cb92716351c4c49ab12982342c4c3957f13022ffc5f5992332665024bca9ac72a2649d485990bf2e4e58d4b3c96589e6f2624ae09ab120263cdcc7c8fc8a97355fc4c09ab11eee52e2b07c989356253044c3957f130263a4809992305720f9cb0789830cde6d2c24193ab089a110cc999ac106864c5c7a4993b03964bd2b07d57f1302058cc91550bb3ca542abf8d9e52fe1404ecf29012b5a36794d685373b3ca4dcac13d9e5304d3976cf28e5ca36b67948da5a2db3ca68b2cecd9e533b13d56cf28f54a16767948595021b3ca40844c55973b3ca65ca9b6d9e526d963e6cf298f8a36767948d95733b3ca5cca79bd9e51e6d68aecf29a2aafbb6794bee5251b3ca21dc4c55065b3ca4192ae6d9e52b994246cf29090b2eb6794cba54c1b3ca5302b48d9e52d214136cf2904cac036794b00502db3ca40b2814d9e520515706cf295c0b4976794d255517b3ca545a8ded9e5237963a6cf298e935614ff69fe9b7717d62c5c928960f173a61eccf28b2d356e2ffac3dd87b2699583edbb8beb162e583c9a693ff13022ec49c39242b0f761ecd4453fda7fa6ddc5f593ff269a3f4c8a98b9ca7ff67944c495c13562404c5ff89831e6e4ffccbe53fda7fa25fcdbb8beb162e2ec47f39429269a2ffccf289813246260c81694a313122d0c5a0863525ca6ac415c96a12b82404c8d998fb33ca648c4c189892b826ac49ff902d0c9619343689175285e480c986816304ae47dac7dc8b931f66794c9182b93562039407694d8b1f763ecc2e53fdb6ee2fac58b93fd1fce591c8568b9ca1cf4afc8735ac7b58e40e44c359e5b3ca57fc1a79b391efe260c9ed9af129526b6c4c09541080a5924ca39ad505224ca2cf2dadb29520fbc7bf99e518526ce44c193db1efe52a4b208b2b35f22fac93c8f7b1d423e5c92a92611762538c9799537130236144c492311a1245f46a3988f140e0f349fd866f13054fee5ce938727f65eacd8492ad355a53fc93793db13066bc47bf94a9055e48c405f80c12642053425092fb25fe0a4cb24985ea4df365c93790c524f632e4ccd4f7b931252a49188f7b13064f6c7bf9641055e0fbc996923128aa453c0e49321201e0f349ed89831efe0abcd789adb130261ac9ed898335b659244c0514fb67236144c492311ef6260c9ed8f7f295259045959af917d649e415783ef1a8e6bc46148d9735b649bc86289811762))) (q (ReplayFast.packedGroup 2 0x260ca8b8989300e558cd6d9a4b345a094cd5e8163340e19bc47f97f1351a698c863999107de0ae4c1d91f7007a120c8028f57283646d4af4966d243a0bbccec835f11ae23240d9912d2d9e5ac4d2a99950a325012bf8d88f1312260cd6d97f126e63f22802d5631312545c4bf900504c6027481055179312) (q (ReplayFast.packedGroup 1 0x623ca8b9a632956094c0b19677007a120c0408e9d243a4ca47a29b4d01c2477428c812703120614caf99c4b11f26244c1988f1eaa40b472e5517b11e) (ReplayFast.packedGroup 0 0xab1950b1305558eab190f11301558e4c1866f2ac65fc415c83ef218e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000080020000000000000100880200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000080020000000000000100880200004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000080020000000000000100880200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 87, 91, 100, 157, 171, 218, 231, 235, 250] 0x4000880040000000000080020000000000000100880200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
