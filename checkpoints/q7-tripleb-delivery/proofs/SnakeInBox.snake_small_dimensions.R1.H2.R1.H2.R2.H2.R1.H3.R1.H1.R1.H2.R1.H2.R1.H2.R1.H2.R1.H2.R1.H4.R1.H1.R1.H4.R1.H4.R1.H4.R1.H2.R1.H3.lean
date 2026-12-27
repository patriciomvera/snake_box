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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b857)) (.fork (leaf 0xc217c2d857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c437851) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdc5b1360)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbf57723a)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x79072)) (.fork (leaf 0x102a03) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10e1dd)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf21d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x109151) (leaf 0xe6dc638a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 4 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021842e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfcdf23e2)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0xee1cc2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd5da4246)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x108e0a264)) (leaf 0x3a43c86d0d61a834c61052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61dc39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da39452865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12620c09803)) (.fork (leaf 0x2022043f861) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12e8ac)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432863) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb255d2b8)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e2bc4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x105603262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b23544c859)) (.fork (leaf 0xe61ac32863) (leaf 0x13683c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf21d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c124e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61bc35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x13623445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf825e)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1a433863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba56d236)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x85)) (.fork (leaf 0x1021e434859) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde19c27847)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e41a)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe17c2d857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf61d439863) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109147) (leaf 0xc157b2f4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1a432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1d432835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc838e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x122894)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x103e00260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23646a859)) (.fork (leaf 0xd619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1422744d895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d21e434865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x15226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x106a0b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x124898)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba15426845)) (.fork (leaf 0x1a224446889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c416)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61ec39833) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b9370)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee39c63867)) (.fork (leaf 0xd219c32829) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4d82302)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x112a23)) (.fork (leaf 0xfe1dc39857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12a824)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1da1b43284d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x123896)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1622b41882d)) (.fork (leaf 0x10d18f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x106e06262)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe619431823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xea1cc32855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe5dc4250)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ec35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2744888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1308b0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x125e44486))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbd5732e4)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x10616f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2644b893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0xce18c23827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc05792f0)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf21d42a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xda1ac3284d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcf597242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1422741081d)) (.fork (leaf 0x10f18d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1035ff260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021842c821) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x15224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12f8ae)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f4768dd)) (.fork (leaf 0xee19c2b837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee5d53a8)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x10e1ed)) (.fork (leaf 0xde1ac3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd65a5348)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1722dc1c837)) (.fork (leaf 0x14224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10960b414)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc3d802fe)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x2022043c871) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10d1df)) (.fork (leaf 0x1ca19431845) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf21dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeadce252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x105e04406)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746689d)) (.fork (leaf 0xd619431823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d439855) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1962ac45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d639c718a3)) (.fork (leaf 0xde1a433847) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbc5712e0)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2744a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe17c2d84f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e88c)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf8dea25a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xd219431825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xea1942a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1298a2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd159b244)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x131832)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xce19431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe3dc024e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1922a444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43b839) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf05d9256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x16625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d418)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10aa13) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba372)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f88e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x202384688a1)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xee1cc33857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1da1b42682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x11218f) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10760740c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746689d)) (.fork (leaf 0xd619c31843) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe65c5388)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xba16c0e81b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1bc33863) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf45e1258)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb215c2a853)) (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0xc217c2d84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2744a815) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c437831) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbfd782ee)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1021f42e83d) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac728e3)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe75c7250)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10e1e9)) (.fork (leaf 0xfa1b435865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x10e18d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021842c851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a2340e80d)) (.fork (leaf 0x13224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12f82e)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee5d5254)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xe21bc2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd5da4346)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1722d41c835)) (.fork (leaf 0x1a224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10960b264)) (leaf 0x1111d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xbe15c2781f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc31833) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14620c11803)) (.fork (leaf 0x2022043e879) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfadee25c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xca18c22825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21dc39857) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea5cd252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd259d338)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xde19c17827)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x105e04262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746a89d)) (.fork (leaf 0xd619431843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c1380)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15623c45883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1bc34867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbbd702de)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x1021e434839) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac738af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd9dac248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee35c69857)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd219c32863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12681c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e80c)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1021fc3785f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf85e925a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0xd219431845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x129822)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x103e003fe)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b235464859)) (.fork (leaf 0xe619c32863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe35bf37c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x19226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021e43b869) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1e23bc758cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd7da8248)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda19426845)) (.fork (leaf 0x1a228448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61cc31853) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe0dba24c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfbdf03de)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023846e8a1)) (.fork (leaf 0xea19422825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfe1dc39837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd45a1246)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x11018f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x107607262)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe61ac33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xea1cc32835) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe65c5250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x19a2744888d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x101dfc260)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ce1a433847) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbdd742e6)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5d03a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x149862))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10a16f) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2744c895) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0xbe16c2b84f) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ae2644b893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdd5b324a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ce19c31847) (leaf 0x12964b276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc0d7a2f2)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c237c6789f)) (.fork (leaf 0x105163) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x122814)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14227c1081f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff3fc)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23646a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17627c4d893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb7d68236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeedd63aa)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1121ed)) (.fork (leaf 0xde1ac3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124818)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x20230440841)) (.fork (leaf 0x16224446889) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1422644b889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe05b924c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xd219c32849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4581300)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfb5ef3dc)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1141df)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21dc2b837) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xda1942682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda17426845) (leaf 0x123816)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xde1ac1782b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605262)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xe619431843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de39c678c7)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1d439835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2744688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d639c71863)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbcd722e2)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12589a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba16c2684b)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xbe16c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc32863)) (.fork (leaf 0x16e27c4b893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdf5b724c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39462865)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc2d7e23c)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x2022043f879) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf95eb25a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd1d9c244)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1318b2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23646a859)) (.fork (leaf 0xce19431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x11e23445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1a433863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb9d6c236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1021e43a869) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e264)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021842f851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc658523e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfcdf225c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0xee1cc33837) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xd55a3246)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1328b4)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x102151) (leaf 0xe6dc6250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde19c31847) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d88a)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf4de2258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021c437869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c6314f799ef22e0a7f7cf7917013fb67bc8b7e9fd73de45be4fe99ef22dea7c2cf8516e93f9e7c28b729fcb3e145b84fe39f0a2dba7f0cf8516d93dde7bb8b569fbf3ddc5aa4fdd9eee2d4a7edcf7716a13f667bb8b4e9faf3e6c5a34fd59f062bc27e9cf8315dd3f467c18aec9f9f3e0c5754fcd9f1e2b3a7c4cf89157d3f2e7c48abc9f173e2c5584f7f9f162aba7cacaa11f2a3dfc5494fc99f2a2a3a7e3c9750ec93f164b886809f8725d42eb4fc192ea17527dfc9710b813ef64b982869f7725cc02e4fb9928e3ede3b0889a9f6b25dc054841301ed3ece3ed840b07b53ec61f683dc9f5f0d747a84fad85060c327d5ce8d1ea13ea607d89769f4f31fc6408fa58ec60a144be4fa398be3d7c6304fa1833625e272fc97701ee397c07e4f9f91e623c44bc805512f93e7643e887f1ea5399e1738e6705dd3c2647888a49ef72b1c5648f758c0602544bf4f7796963d745a64f8596d22dac7c0c689029225e27becb59139a2d6a7bccb771eca2de27c3c62512f53e6659b8b35138a2c2a7c9cb1f01ce2c827cdcf9b16622c7c5908f8d1f363e447c18b311f262b845788b031f363e0c7c78b311f262ccc58b8b1916162bfc5778f9915bd3e3657a89c315ed3e4e5908b1f15ae26dc56c4f9b9f363e4c7c18af31f222b947c68ad51f122b147c38f791efa3e047c28f771eea38cc7188a549eeb3dd45314f779eee29c27c2cf8514f53e067c08a889efb3df454c4f799ef22aa27c3cf87156d3e4e7c18f911f1e3e247c58b0716122bd457b8af115c22b8c56b8ad915a22afc5588f931efe3dec5488a93151a2a047848a7e9f272a8454d8a9d01d23e4a7cdcf831f223e3c58d8b1d16163e5c5818af115c63e665678ac7135e2b227cbcb0b15ea26fc57b4f959f2a29f47ac8a7e9f2b3dec5404f938c8e25da7c1cae71ec62ba27c8cf8f1f1a2b4a7c7cf8f1f223e0c7bf8f7b15462a9454e8a9115262a345408f0714fd3e467c58ab29f1f3e245604f8d9f1a3e2c7c38ab49f1b3e245614f8b95563d845564f8995723d6c55d4f879ef23e0c5534f799efa3de454b4f7d9f023df45434f819f0a3e0453c4f859f0a3e1c7188e2f14a53e1e7ba8a609f0b3ddc5374f839ef23dfc54a4f799efa3de45424f7d9f023df453b4f819f023e0c7178e2d14a13e0e7ba8a5e9f033ddc5364f7f9ef23dec5414f799efa3de453a4f7d9efa3dfc7168e2b149d3dfe7ba8a5c9efb3ddc5354f7b9ef229cc7bd8f7d1c52389c5254f7d9eea29627bdcf7714cd3de67bc8f7b1c5638a45264f7b9eea296a7bcca691eef25cc5324f7592de295a7b9c009142e002a7b8c009142a002a7b7c0091426002a7b6c0091422002a7b5c0091412002a7b4c00913ce002a7b3c005133a001a7b2c0051336001a7b1c0051332001a7b0c005132e001a7afc001132a000a7aec0011326000a7adc0011322000a7acc001131e000a7abc97512e226227aac97312de261a7a9c97112ea26127a8c96f12e6260a7a7c96b00153d364b4800a9e9725940054f4992c6002a7a3c95b00153d16480800a9e8723fc0054f4190ba002a79fc85b00153cf642c800a9e771dbc0034f398eda001a79bc76b000d3cd63b480069e671d0c0014f318e82000a797c73f00053cb639e80029e571cec0014f298e72000a793c73700053c9634980069e471a440034f218c32001a78fc617000d3c762f680029e3717ac0034f198bd2001a78bc5e7000d3c562f280069e27178c0034f118bc2001a787c5df000d3c362da80029e1716cc0014f098b62000a783c5af00053c1600385ad00093c0e00385ab00093c0600385a900093bfe00385a700093bf600385a500093bee00385a300093be600185a100013bde001859f00013bd6001859d00013bce001859b00013bc6001859900013bbe001859700013bb6004859500153bae004859300153ba6004859100153b9e004858f00153b962c580089dc716240044ee18b0e002276fc58300113b762b980089db715c40044ed98ade002276bc56d00113b562b580089da7140c0044ed18a020022767c4ff00113b3627e80089d9710940044ec988460022763c42100113b1620f80089d870a740024ec18536001275fc29900093af614b80049d770a540024eb98526001275bc29100093ad614780049d670a340024eb185160012757c25900013ab612b80009d5709540004ea984a60002753c25100113a9612780089d4705740024ea182b6001274fc15900093a760ab80049d3705540024e9982a6001274bc15100093a560a780049d2705340024e9182960012747c12100013a3608f80009d1704740004e89817e0012743c0bd00093a1605d80049d0702e40024e81816e001273fc0b5000939f605980049cf702c40024e79815e001273bc0ad000939d603e80009ce701ec0004e7180f20002737c077000139b603980049cd701c40024e6980de0012733c06d0009399603580049cc701a40024e6180ce001272fc0650009397603180049cb700c40004e59805e000272bc02d0001395601580009ca700a40004e51804e0002727c025000139360028023000d392e0028021000d3926002801f000d391e002801d000d3916002801b000d390e0028019000d39060008017000538fe0008015000538f60008013000538ee0008011000538e6000800f000538de000800d0005) (ReplayFast.packedGroup 6 0x9a424b8466a2b309b429c8462a2af244c3e9897ea2ab0844105515387ce100c1f24f9589d6059425f4fd78d361a847a94f9792be170a7c1c97b1f06093439689789f071cc44bb4f918c2a194a839d07313013e3e1df882112fd3e6e189897c9fa71abc3588f529fab1aac3528f529eef3a3c7568f509f0b25dc7d489b502013de61d1839f13153df67b789b906fa15d28a6d14d1efa3de47c28fdf16ce3ddc7ea8fd31f363e3c7c88f83168e2cd45a48af51f2e3f5c57b8b370c522b227ebcacf15c63f5c57b8af5166e2cd456b8ad901c618e44bb4fd795e22b7c5778b05162e3e4c5964fd39fa62bfc7eb8f9916253f567eb8f991faa2c5c5978f9b16913df689f8b8ea29b2e845cf914d1efa2e428a6cfdf16c63f9c7f78f8ba27e2e327efcfdf1f163e24597914d1faa2c627c5cb451f122ca458f8b2116862cdc4e38b349f13453458a8b131f2e45467e88afaa29b3f447e98b009fa33f448a691511f123e2c8a78f94a2a33dec566514da2722b728a7d14f229a25dc54d85cf1539453e4be914f229a25dc54e85cd1535453e4bc8a9d00b62a6a8a6ca9b21922a728a5cc511ed2314a8a4cc8d1ece323a8a3cc9b056232728a2d14512ee358420c8d5ea28b357c83b8d60a287372426e8dcaa0bf417c6fa853d1be5417e82f89809f9b38547b88e16a28338747b98e1e9fab3f4c5828fd522723e445704fd39fa645047bd8fcca28344e456f513f970a1acc4bd513d827a06a40d1513b92f206b40259022a2732b5c0558ad8a26f2cd459b86750cde3d5a89acccd19c2338c6698cd5198e27ec65e5133811601fa898c97f068a09841bc4e9392f2066c749819ea25f3d5c896cf631ea944ae219826508d944a67af82a904c6096a893c8bd114942b61fb83ed215a18c2892cdad094636ba891c7d90bee17ba890c63b0c61447e7c080ab0de2080a88ec97f223628f43fd511b8fe625fa88cc33b06623d5288bc03f06760ba288ace95222702847aa51119a4a349c848882f12fd3d2e38e8f4b208d443e4c0890d147a24527d7c3591f5d44367ad910b010601fa885ce771cf607b2884ce891d0607b2883c525130144164c0894710e22432881c3911d6a0e5a880c86910d63d4a78fc9770cae3c7c87fc6631ead43b61088213042e3d5419690ed131543f60e381c91ea143e61778e6708d6118c76090f8a1f7249c4318916a1f33a747aa50f787ea0fdc31950f5936207c2879c16521e304b40d4817aa1df084c09681f2a1db130419782eea1d7072403f50e98efa1dfc7a950c9a192015c4bc50e7898e10cc23150e5892e12647aa50e392fe1fe451987fa9e3f25dc32b8f1f0ca543863fa897ea1bf14e4218852aa1bb084c1054e958406082474a90db842a3d5286cc6710ce6263286bc8af115622a44568f570cd619b44c650d59b5a22c46d750d3905620c47ab50d19ec2070c7688074a19f07b44d581f0a08704bc82150cd893204bc23350cb893204bc234506b868e41aa864c0590ba225f282ec56120b9431e60382271811431633b86791319430e2fb862ca18325e44be907d09d6418c186819b1d663a4c7aa50bf9bf6159c6fe505f9be637d482f892d12fd42f64bd87270da21c3285dc82510463d5a85cc69512f542de2a68370a16b27440d0506f8eae41bc859c8b3116e2632858d04d121942be43a88731ea542b62fe897ea1570c444be50a9977a2f4a853cc0704323022852c6650cce41d2851ca1d0cb9428607f8976a13f1ff44bf509d8ebe3d4a84dc54303e14266254898aa12f25e482589d32045425644f8a371145424e6ee8f6d1bbd424669283a71a4d423e6d68daf117a22fc7ab508d868e148a845c3470a49422667b8d0ca10f35b47b58d6ea0f737fc83d50858a76148a841c35b07b542064ff8526a0ff1d7479488a0a0fb25f42758310a0b7416c704507ba0b6381a832d06512fd41e645588a9131941de428841512f941d64a1893d131941ce29489df0a3d41c64a1872f12d941be44e8a49114141b630e85eea0d714e429150698a7e419e0e58524a0cb0dd44f68376a0c725e42759022a0c336b424d8daea0bf37cc2a78df4a0bb072c295505b9c063dbc7025059940a0f8a82ad05512ed414e4bb85cb20a5415e36c86d71ea541363ef904ca0ab194c5118654a0a725dc395861f0ca5414636a86d31ea5413e4388fb8a09b1f747a9504b834a25e2824c7c30f8a2632823c62d144618aa822c75b0f65410e23389ed08d140ee4c081cb20754106603821d181140fe4be87b514761eca81ec34307c53ce679c897ea07714ec293503992fa40dc4f88310a06f0c544be50359ede15d2819c40f12f940c67dc8980a05f148c4c0502d854e0a847a8502b88c611ac74e84971ea940a64bc814709ce3e82809c2b32025409e09d820ca04b0e941d08f54a047067c4bc50218f6e28dc3dd501f925624bc1b8501d90f221ec7a9501b92fa1e0447887b2a033251c4c050159036405280bc36506ce3d4279ccf390ff2405640f8f56a0270aac7a850118abe403e0518202a01b15840538202a017278c36e50098ac2147a803c7d10faa3d4a802c36306c23d42801c7b912f93ce64bf87f51e721fe2800c351069a3d427ffc2ad1f613ff61ab83551ea13fee18d83211ea93fe67128e349f473e8c6354ff79f4631a27facfa318cd3fce7d18c649fe3)) (q (ReplayFast.packedGroup 6 0x3dfa941cd231a714a066908d38a4ff348c69b527d9a4234da93dccf71a1d49e667c8d0ca4ef333c672527599a23392939ccd119cd49c67ed8cb89f4730b47d1526f985e3e8a936cc05183149ae6018c18a4d3301460d526797b62fba932cbdd17e145368a68bcaa4c745345e44fd1964a3fa27efcfdf1fa22bf27efcaf916213fe67068ff89fbb382c7fc4fe79c1a38427f7ce0b1c2149869308bb29f1749845d8514da4c245345da4feb9fd62e62930d2611f163fbc7f38fdd1fbe2d92930cfeb1739497e7f58b9a9ff3383c7fc505b9c02416a82fcdf120bd49766f7905ea32b37b48ca525b9bd64652849cdc7212549666e29092a29f370c8a752579b82453a7e4cdbf1f91451692a8d7e9eff35747bf4fcb9ab63f2a843cd59210e45146b35087a10e35d292ad25324aa354c8a28d62a4ab421c6b852539a7a4946694924f9a26493667f924b99da492666b9247998249168a38caa9fb731f47ed4fe398f63f8a7f2cc791fc93e9e63b8fe4a29331cc7f651479fe2451c8a48c711f4e320a8a4d1491921451e8a38c9e9f4731047d14ff7987e3fda7facc3d1fe945e661d8ff4a29730dc7f94ff1a4863fc48a58c3522f2311a8a5d14b18a9490e60f9241981648fe5fa923d97c248ee5e8917397763f665d38fe1a27e2e4a7f4cb3b227144fe8a1913f1fd23f845ae8b391fb144fe89f8b86a2872c8c7e6caf916193f3e5468fcea2832a2c7e74ff99ff245047e68e1aa28345047114ff99ff2450c7e68e18a28745047105093a126376c8a18dd0a127424c6f2514fa29e37648a18dcea29f424c6f14fc99f92375c8a18dcc9f93424c6f04f7f9efe45146b54f7fa10e35e27e5cfcb228a35a27e5d0871aed3dee7bd91451ac93dee8438d729fb73f6c7bd8fa719153dee8a48c989fb7451c6534fe39fc63f6c7d38c889fb7452464b4fe3a28e32927f2cfe51fc63e9c6434fe3a29232527f2d14719453fb67f68fe51f4e32127f2d14919253fb68a38ca09f473e8c7f69179189d3fb68a58c5c9fef3fdc7f6917918993fb68a58c5a9feb3fd47f6917918953fb68a58c589fe73fcc7f6917918913fb68a58c569fd73fac7f68fdd16c23f927f5d13f171544e689c8feb1fc63f6c5af5139a27e2e227e7cfcf22723dec7e58f7f1f92453a83bd077083225da8abc53b0aa215348ab50338ef61dd481983daa1d73d6c05190ea9ebb3d740b68141024544466928d27222245ca893c757224d48e67ad85f30bdd48de1af840b22c13dc67b88966a46b3d7421781290245448e7ad9122a1df3d6c30e9122a1eb084c09690f521dd41ae8358980a4673d6c053807ea1af3d6c87550438932410a87dd0fb1301437609d90dca1b322a445590d921ad48c67ad8089069201fa7b9cf7312d9430e31090c2a45f3d6c83650719ee641c2784c27f04f60a04784897ca45b0e5c4f98398a4570e6c4da8394a45318bc50f8634a44f3ae47608466a44b3d9424c813d035204bc0af522382ee27240bc52219302149c5028522a43f3d8c060521d8a4e260290dc51f1301486629489809ed33da439a521786e225fa90acf5f0e89484e7b68902a4233dbc4ae520f9ece1dc2906c7b312f9482e7b88584a4131c344bd52079ec6186a902c7fb12fd480e3fb897ea4033e044ba868aa3ff3d7c12d51fd8ff225fa7b5cf6b10bd4086810897ca3f71ef44be51f98f6a25f28fbc7b712f947d67ae8122a3e70dbc4bf51f186e625fa8f7c37512fd47b61bc897ea3d73dac21351e986ee25fa8f3cf5b00fd47967ac8032a3c706844bc51e19ece0a7a8efcf6502bd47767b68504a3b706744bc51d99ec201d28ebc30f12f947567b88966a3a70c5c4be51d1861a25f28e7c9111301473648a8980a3973dcc4b651c9921a26028e3c917130147164898980a387243c4c051c181f225da8dfc0f712ed46f62908980a37719644bb51b99eb617ba8dbc65d12ed46d632989769f1b196c4bb4f898caa25da8a8c65712ed464e7b9858c9fbb3f748c98b3f1f322cd459b8b410cd22c845928b0f22a22bd47c38af6a327464c7c48b21163e3e347c48b1f232646d48a88b1115f23f3c89c8f7b1f963dfc8a78fc91516268c5464f8d96162c3c7c69150a36b2bd40628af6a177349485d8d26a36725ec516870ca3630e5c81283a3073e06dc0dc898aa35f0adc15e8f50a35b26044a486d1221d46ae06680cb1ea146a638986010c61469e4bc816d02823e828d2c979027606a482551a392ee091c02780f6a3432edc35e8bb8a33f0d0c812837aa33b10d47a8519b81fa25da8ccc827105a26328cbc97d061a0c4413a8e6b1ea9453e8a78a9e9f133e24594505fa0be37e28cad05f1bed464e7c48b2a9ef73dec5655139a2722b6a8c8c03f1cda0ba2876c21504263d5413490ed05dd463e054918d848e080a8c5c97d11d6234c7a29002a31307bc4e781f2a30f374c47a8dd4a30b04c475181f0a307334c1918cd4a2673d6c1a89132a303301c37e8c08a2ff34944108d26a2fb397c7aa517b85ce3ae41745179988a3e0c6215177982a305c6038c0917f627945f9517599a61f1c66a5173905226328b8c3db137a0f928b7c2ef13420baa8b6d0c90b9e25da8b5c97f204a45a64bf834307da0de28b3c1a312f14596492891f1319458e1a183e0a2c30f844fb83daa2bf09b42a68462a2bb207440c898ca2b7) (q (ReplayFast.packedGroup 6 0x5d29fcc907120a226a9fbc049006a4792979c1a925e54fd69d293331ea94fce4a4887112314fc627884e711a54fbe13c93ed874248aa9e1d3c311454fae141840707354fa68dd8f1123694f9e7ba860123d14f96332866713194f8e4bb86610c1246da84fca1f213d4f867ba860120c94f7e4bb8f570b8e3c7a7eacfd512f14f764bb86610c1246ea9edc035008e47929ecc4d702664b74231803b269d4f5e27384bea45f183c91753d58ec2229a9e9c8df1ee14f4613293cca79f25f447c85cb24194f3613e91fea7970ffc41d897ea79300ec8f253c79e363c6431553c592ee185482a53c39e6a226a9e0c5530a5a14aa8b8c40722e14efe7508f54a6db33cc6858d1d26d9473e43191cea77b157c295537581324dd27b9c9451ee54eee0558202a773369c9489367276f36d46db90611b3a36829dac74724294ece19d82e4a763152490553af9b4236c29d5c4d327554eb62a09034a757151c90551399a0a3e6668c8d2e9fbf3f7c7cc9138a75333749d3ccb1198d4e964bf808f074a41929d1cbb703622ee29d0cd25076e349a9cfcf5525b200f499a5369a6d225f29cec56505060e44503839ca73736446d0539992ee4e5e05491bea72b3fbc7ee539397be2f9a9c8cfa507354e3e09981eaa71b14ec295538b90fa4e1a869cd2521a6349a9c4c13308d13dce47b8f72a70f1d2490a538585760ad47a8538392fa47dc51a9002a6cb12549b25381980e1c04604536da506452c9428d47250e3f2c9b653798dea4de29bfc75d11414df60dc91dca6f73d5c80a8755102d4de637d898ca6ef347469953758102479a9b9cc6d04de31ba9b8c05325ed4dbe767898aa6db4a2c6c3936726d736546d28db4a6d31d8447891fa9f1f3e3c7aa5367a526495c82d925b1fde41ec7ee53658926262a9b1c6f91ead4d865f38bfaa6bf17e48dc535d8bea46e29add1b7144245429acc5bb0cc618ca9abc9770cc2182c8dd53558a7e46f27cac4c71f294d4e30891b8a6a320dc2de86010e3618b29a7c2631ea14d368c7934926973e0444d53498aca051c8c753478f9a1f2c4c650ad87ea19848565345818e03247a8534391d62354469534189960104173533f840e2744104533da602459a99dc8f723954ce6475933791ae234a7a3cf4713194cd60bb89cb02f94cce4bf826b074247b2834c9810ac241a2890c5f7224248ba998c4cb02664cc40b58174a663132c0998263265605d2997c23d24114cb6109813b26054cae0b48f50a653436498685b924514c9e34e86991ea54c96217842d1ea14c8e7a890fd263d4c86093814323e94b461ae80c725a14c7e093816123e94c7617489eb05d94c6e10a93198142081a98bc5fd0cc218c298ac27925b14c4e2b0856723914c460d981b720494c3e7a890fd1eb94c3645688af1ead4c2e7c19208a61306b4983c03f24454c164d891e8a607082c4dc820ca16b25e485a9022a33b10cc8ce5301848609244c552ff92fe4b9c96c808f20c94bf609984d704da457c5058460a5f702ac3088394a5f309848ff52f7806e03240b191e4a5eb09fc8ff52f3825e05ea834d06913014bc64c0856124364bbe0ea81d31ea14bb601d92d4a5d709948ff52e98e421c3c90452e7835206b481252e584c64b8e7a881290872074c970c14123e94b7e22184411ea14b7626b813325b705cc4ea8174a5b306a40d68f54a5af024c90b52d584da135c17352d3887214ec82e52d1814e021c86b52cf8276088410352cd847a42f2965c03f035a05e2964c239024e05d2963c981124e219c8e152c58c4e46e2961c2bf05823d42960c86d10de3d4a95fc86d257b1d6c90a4f319e563cc444d52bb9e663cb444d514b9a6634d48488d1919f634127facff324d6304c9218fa3184a3fd48a4927117fe452c659923b24ee30547f28cdf255e42246148cf31a0e3fdc7f18cb51996338467a8d0924fe347c9428d33250e351c9458fcb2526361c82d8d951fce36947fc8db520f6495c92d52b99b1a367a7bdcd811aaa3dea95bcd2b1a7d4ad69248d1aa567340468d52b19a023452957ccd919dd4ab68a38cc2a47732b46614fe5995a33228a5d14b1fc945268a59148a48730346104ff1981a309a7f6d17317ed3fce5f18bf6a4972f8c5fe4fd99fb22f4a89fd13f175d494e5ca8baea4ab44fc5d45251972a2ea28a2d14524a249546c15145a28a363a928d2511ef6494c6ab5251a49e49446a0524fa49a493c696524da492493468b5249a492492c6815249a48e49246785247a48a491c66d5245a28e49146625147a28e3fcc7f68ff118e9451e8a38cae9fe749047f992431871490691f9241184548fe91e923f181d48f68b9923d17f145ce8b9923b17c945ce7ec917317a93f667f08fd9177d3f8689f8fe1175544fe7f4913f172d4aae71c8e371eb201448168032a55341dc42952a786761f243e78331225d41b63ef85f51eb61b2c308906ca54b23f434752a392b21f8a950c9590ecd4a7e4ac8682a53b25842ed529b92be230a94cc95f11c94a5e4af8840a52b10741a0505f883a0a227e6c41d00c1450e2b484469fa3160419f4fdf9fbe3f4289ccfdf164a44e48a18b3c9fd33f7c7f48fcd164d424e849905ea4b3496482f525da1264972949d25924b94a466d58dbaa51f36a46dd528d9b5636e2945cda91b714a266c48d9aa50f36246cc52859a96) (ReplayFast.packedGroup 6 0x525e2569496a86b50d44bc552f8d8217c430291b89ee721247b953ab87f64eaaa96c42d06b209fc8945253a4be494aa95c947238d54a636491c2aa4f014c8e85525924e2602a91c13303d154866a38fcaaa3f43a44be551d90ee21c48de551b80a64792a8cc4db2415545e9758f50aa2b1f4c4c055139de61f443af94f2a79f50741774fd592f225f47ea93ce9f7321c44788fb89fab1d6c7ea51d592724752a88c43708723d42850c9772336269c850550fa50a4a1aa86cca91961542ea7894f5131554267f08fd921524e8c5d1516da2da17344bc55079a5e5416a2c8d43210d540e7258e4321b6027499f5501821a19a44bb54ff8c62286431954fd8d9e1b347a954fb966e2cd4086942512ed539e73f94e6a9f31c9c4bb54f7926a4752a7accd306723352a79d1010e9a4852a78ccd5066a334aa77ccd313f6335295bd2b71ef553b63c48ca8a9d743546d094e99b163642a73ce8503d948764c091bd14064872a72c97b0e3e1c4490454e38eea1364469501b92fa1d8480d54e182fa26940bd54df8d82184c9ae4fb791e23eda9afd00726bd537675f8f54a9b707ac74081f0a9b32fec60854d7a4ae4daea2b936aa9ab44d4a0a513da27a25e2a69c03d035a05fa86dc21321b553464c0855f039648829e6c35504c20a849e650df868e158486f54cf90c64c344514f9b92fa3e6c4f790aaa99b09ec1a292eaa997251c87d50999b5a36bc8929098a87f301ca1f8c08a9930bac4f482e8a98f07040e1898aa98b02948f3549789563d5445e9496a32345ec8c88f54a98734cc6da8d471b4a3f2ca60d4571b2952fe05494b0a97b05a4a4c54bb8e2a23848ea54b993d247baa56c97f04d652b2a5bd1bf13764702a5ac6d112962462a59c947114952c61cb89ef072952be13a8f54a95b25fc8f689ad23e152ae1358f54a7231d7c9c854a980aa41f2a53c0a9072d52264bc9489294b25f44bc804d09d642ac7369062a9471c4c300862ca933132ca4c54a18d9224ac48c549f8da2252448c549d90624c34a4dcf6107623d52a4cc04102e9525e7b08f56a92b09b487c54938ebe4852a48c9291231523e10589b3040d52364bc91e3134e459aa45c23903d5522602a90c0a90f091c7d0548590c6251c48c547990c651e2734ce691cc605e2a41c13502f1520605491c0a8ff04bc24c846ca8fb02448f7547b9f5239e48df5473a8e6397c8818f54a8f3251c8268918a8ef32f44be8cdd19be45d4654923aa8eb25248e4547392ee041404f919aa2632edc5dc81bf038a3d52982c34504c24c1489850ff8cc243faa38c26d203d51be13684c505cd51b613382eea8d7172c8a85469868a09fc97c54679d863d52918c0a7246145b602d916d12f9519624b946384d21182a30ce851cfe07a29dec53b277947ce4bf809323e615344fe9216a8bf25e409e81a923c54db67b28f56a80f40f44fc9162a77320d441e898ca13f25fc84f9202a30f461c9dc5405a30e5014a038ce319ea33749b64feb9f9e2e944bc8b9127463fac5d68bc0a6cf461c9b35259a30e4962942d40525093deea0394051ef53f268c38fc8a28b3f3ca03940522824dcc8a28da2a10f5014843525f9f9e497a8a4d3732291451e7e793732282451c6644fa7a6e63e9a91fcfcf228248fc6134fe3a6e63f8a938d37324e13e2e7e78f8aa8bb3f3c7f5513fa2823f3c89f52619f9e4982924d14126e63f3c9248d14a48b3f3c9b9914124894ab68a08fcf26e64ab27f6cfcf22823fb291ecfcf228248f2926d14126e63f3c9265247a2823f3c9b9924719dd49568a08fcf24a949067e791412481516e8a08fcf247e30827eccfcf22823f627f0cfcf22823f827f4cfcf22823fa27efcfcf22823f7a7fad40726e6461ca028ff4a2e73f3c8a0917317f9499e9319266a4cb498c93252b59f9e4dcc8a092b4a527461c9495093a30e424a92ed18724b9453e8c3914ea4af461c92b5289a80e4a22943d407250d3f2ea028fca9eff50146a68f7ea8b3501c6c25457a80e361aa2ac6210c463d4aa29c83d23a9514631086231f39513e0a291f4a89b3d447d7944b84fe0e42a24c1751cca05eaa23c97f04da0fb41a19216a88b3d54872826908c9510e8538c14a883235446c898ca87f1c0c3808f56a87b3d5c9868757114147aea0e91eb131550ee41c91d4a70f1d749c354398fae1f647a951cf9292249c8e75437a85a3aec7aa5435a3b6275c8255433808208e496e543192fe0d0c8129064a85f334c9538cd4a85b0eac1d9898aa8570aa41578f50a3e725fc049854d23e550a64c086d1129647228b1c3f122c5419e4c0856120cd509e4bf83f120c9509659b8669166944e64bf8cfd212244e2a11c565028e0812a10c0ab0c1e159c104541f92f628a485e541d863a0c7c4c5541b9ff609dc8e95419811a08540f95417828e459aa0ac97d2306338281ec3f12079504ea0394051b1632fc4be8cb3198e338c67a8d091a3a34cc6a38fcb1b0e3654a078d911b0a421c6a18d2f1a3234146799411a3063372a07d1871b4e4edc948925d24ae503682d925b20f6500aa05c8f111361d747e95409880e0d0c1c8514d91b6234a931cfcf24c645349d18ba2a29b3e2c8a654079af621dc6be4fcf96b204d45ad5141a282010c7e754059aa24f2c6a754039c263fe2a00c4e5097d4ffe8d08b90a7fb00dc26393fb8266)))) (q (q (ReplayFast.packedGroup 6 0x2914abf56519d863a8c7aa4e6b9d0e39aca6e564f8822464ab26c1472605592e433914cac9304e409291f4ac8f135c1725645997a53bc65f5265ac6e2f649325177980245daa54d4a912f9590e7c19208aa7b260443891cca6234c44a9e8f78ac8318c450d8634ac7f08cc1178f54ac7b0ac47c383db0816187c4bb563b8d5a059c4bc563982524b82b1bcbcd039a2f3aa21cbf317fe510ab1ac98106b61584aef5633a5a25442aefc9812bbe486ab18c46b139e119ab17c1132381462686d9188ab8b34bcae255ff87ea57fab16c2fb05dd57862b095e0ac5700fc19094c8ac5309b4a888e5105cd589e2058976ac4b53046d25623930210c4b10c9810ac241aab0fc04305cd4cae0b5932aac2343d4b08561da4864522b0dc26d0a7211aa9d7d14f2a0a4ebab0cc0430c59585e74b8ea32605585613682eeac274ac495b5611a1b63d5404881f2ac1f0e644dc839aac1b40941a3837aa633158498c54d997be429c5f394d8ac1714ec0f8541982665062b04c4310a764e22a0cc2392831581e1f189f907c147ce1fe91f2ac0b4b64b01c12f02f1580620780c307bd57fe20795fd81860f8aafdd51f270557e62b0918e9ebb04ac7ae55f792fa13ac15c91d0abeb4b9c91155f3abde25dc58f94251fc157c686d820c9fd33fa4af7caf51f0e2bdaacbcbe917f6565a845c561211557b6a2c8ccaabd725fc41b86012235535ea9094d6a713131c9c455e981860f82af3c7770ef23d4aaf2cf512bc7029c1c855e1886215fc1ad938cabbf283c88355dd8d8a1b1c7a955db9ff608aca0e55d98afe555a7f4cfe91fbe509459055d7914228e445151f392fe09b48f955d584d2456c4e7846aa3c318cc31894ff008608f40ba554587d255129b6c3b110564db2a55d4ab204a47847aa55d392f61c4c8d951e1a1ca4782ae8c97b0d9246caae7ccd32232335289acce1226a334c66a959919621f24a1f95cda2f2304461255cb99a65726a988cd4ab8f3a2c10155c5aa0a3642ae1c39113fa0e4aae0d1392a094fbe81293ef072e027c7aa55bf860e0bfc17555bd9fca49a2addc12908c556e690b8e8323d945e69309178a29349848a44ff7a4c23fda937d26124dd3e8e9308fa2a48b498492252ada4c24ab2923d261248d3fd69308ff4ab6f153409984611416118aadac539085611aaad9c4091ef156c648d93e4a3d325fc7aa902504ce47a2ad7c56501420e529b6d36d1ea956b613991feab5721c447888d2ab530e5c1ca90771f4a47ea9b3cd9d1fb636948c392911b224d9c6c590d51b69569e066804f23c9569629785352ab9568e802902eab43051c248536b873639f41c8527999623334a6a927319ea49e4684927d1a3a543c699928b2a424dac9b354d5999a5352acfc131093211a2a01cd051a3e4a0ca87928b2526416ca01907b24b6495c6da8da529825484acecd332296566e8bf8d10a72730548bb91812725566666987cf19a9565e8538c10ab2b14dc90555939136290444e559188f23672ac7d2611b3a492c6088c2522f232c46638cdd19e6341468c8d2f2a0a3f6c6d292911fe6490c8a4923b255e4ac495b8d931b4236dc92b909320b64e5483d91951f9256366d88db321aa362c95c55739b5a36bc45f9572a90b249ca42558b842607c2ac4c1f103da08f47ba862c9d3b3a7423555878c2246d2ac2c2170422262a91cc60724714ebe6c893aeab0725f4277805523a14fce36193f2ab0313bc4be557f86be4722abec5510a724732abdd30304264452abcc0a908160e42930cc33047a30c2944d28924c255dc5d65261a4c22f12abbcbb717722e944ed8ba2aaeb33ac1af8ce8aae736b4a4b8daea1834304478897caae325f413a839b1d7e40daab7c1eb1d4a07b2ab6c26b08c155ae30f8976aad3154428391ccaacf071c21f944eaacb1a9c4bd5563812608e40f5956193ba07a2aafc97d00aa103c8e8555d835e06ac4c551b98bee46e2aadca2b11a5397e4bb840b1cbd55661f6826d1ccd555e1a184072a8555565c8925317822f0c9d18ba324a1554e1fb91fcaa870a8caa15551929e472aaa7c9570aba226aaa6c7270c3e46eaaa5cd2f1a6245fc68892b0a193150c230516da2da43244bb554992ee1c8c33291b6aa8f3e7c7d04fd79de63f5aaa2c3f31315550e1f683e4aa8350e4a79553f8bfa198431953c592ee212c9e2553d836a06e4812553b8aa23e9a7a3c97f23d226c48f6526999ba460ca3b526da4da49a46038c0917fe27945f94f4d9e9a3d1aa9cc551124e534283fce3b1c823ebc13d840707213e9e4c091c31462471a99ec97907460e7c973933ca8af25dc7d7840b220645f2732c46702f605d473290e4a50b4a14a2b4f7f9efe515a943cf7f250d45e68bc8fa69f173e2c5e25289a4c22f1aa2bd45725113f6ea2b8d96a10f421c6958d449fc73f8c9b98fdb19754d7e7f18cb6a8b33f8c65a5087a10e51627e5cd491f95430647984f512f15296a5290c0a9e73bdca794ef59dea4d7aa66cef910fa43a41379214a35f46bc7a8919d29993ca6794875d20fe289c45253d1856a0d349e855139dee544a96bc97f0a9a4b5a9c3c773270d54de20382a307c5473e8e78980a7171ddc9c552e9a5d225ea95fc7dd257d54d636385f925894c860b09320aa6726044938863121d4f3622093cca8d30aac21e9468aa631f2488c87cf26d9) (q (ReplayFast.packedGroup 6 0x4cb488a5711813a3d52b87c93d238d4d1e669934719a94ed63a993b4ae1b25240548567267e5c2e10b82112a8a489ab84c7570f9247e2804c35b20115c1e4bd95dd2ba55c163a8911aadf31b3cb7c56e1944e5b82b81cc1d2c395b8e5d196e312f13c5678a8630ae0306548df4e95a2063a529d4ccbf12fa32a48c193a8adff4f2c1ee56fd80764f240c48178adf743a495e56f98c2646e2b71d2552dc55bde9e583dea57b1d3443492bcadeb1d3495e56f3a29e5032b78d58504153f567ea897caddf17dc30892c4addb08947aa56eba68e4124b5ec2ef2d7a0baab31d093232a598ab74d3a11eaa5b9e69283b11a4d5b960e791f4a90b1f4ca4256e3a1524ffcb1b5411997e25f46598cc72821472e42691caadc33bfc78196caadbf4f749ef549b9a4a349c9d0949b21a55b762fb922eadb71d4487056d98e9a1d7490a56d78ace158487d56d58e9a4382aa0c6d70db243a482b875d2a813cd679a8fceaacf049cab352bf8e9a4afab34c23d0e2e59a2b69cf031e0243fc8db8a1d27b958fe603963f18115b4651091b6ad9f027410656cd92fa43a478d8f111fa61d7480156cba61a229484a87570d0a3d5a7ead0e91fa9587eaa2961ea3eb049c8fa56c986b641cab63c9531f6d5b163429094a6ab26041a79354a72f102c9cb56c3827e477ab60c13324f13ffe1a18ffead7f48a4021967a9fab25f44258fd4acf75904b3d8630a9ff53fc31985bf02e958b6b1683e4ad7b010c87b56bb8fa61d7c9c551e5806a4792b5cd2ad255d5ade69283ad1a4d493e45a88bb13195a5eb4b8f52a07740ec4bd4fcf92fa400c50e91faa2831f247ab5373a85a0e5a7bdd2b724c254268488cfaabdf3e944508a271e11491e37286e31135598e82d907b272949ae933926b1f4649c47f4925f25125acc5f58bff182a30a47fb9459197a332c939927b2cc63fcc921914928ee5ad46858d1d2506452ca908f7f248e341c68c8d2f2a0a4a2c7ed95eeab1b36746d0958cabdf36946c88db51b4249746d8905b229e4e5485fd25b20f53ece7d9954505dd3ece768954513163b141f24e658a5a14cc4c5503b895e12c481d813324f212d47328f870966187c4bb8fb328a242fcb3791c2a4f315444938462a17f1c2c73256a58c024d44b5181749ccb399481d86c902665a943ec87d71fa5399681d8e650fb21f5c7e95575aaea42fc93c5403a17e500a9b3d0bf26cd563e85f95752b1d58deb1b95ef2a114986aba95ef2c6e49847bd937322823f3c9278d3ea30f42fc8c3540fa17e503aa02d575217e5012a09d0bf2aea504a8a2d5752c6e57bc9309144a55f55d49575147ac6e57bc9309146a47f57bcb1b923ea4f755d493d5089aaea422289fd5ef227d4926aba95ef2c6e49849245245abde58dc92252adabde58dc9564fedabde58dc7f6523dabde58dc91e524daaea58dcaf792612499491eaf795752c6e491a92ad5ef24a94906af796372481516eaf7963728b53f66af796371fb13f86af78fe09fbf57bc7ef4ff5a17e55d47fa50a9ac6e42a28b9d6372bde45ca933d63724cd498eb1b926317b62fc295ad5752c6e57bc93092b4a0b742fc82d507ba17e41eab5ad57519e55aceb1b8bd8ad6358dc5eb56afaaea33d2b0cd545131610041f24e659cca137c35389789ccb399438296189ccb40ec09984af096212cc43896a92d595aae23396ab1cc9586681d81332d4a5864b5786a712f15866b0c86a712f15abe36c887109d625f49c38fd2ad4b12c425784b310e25ab4b54c5510a76470ab56c4632a660d6c82e522785de399c76090daac3358647ba81cd096a04cc25884af096e12cc2749639244e15242a1869f2d4e55144c582e7080200ec7d783e4a44f13a425884af096a12dc23681ed03d655bc34f8edd0476551496590ecac33073481d86d1096a04cc25884af096e12ccb0c9227096a12bc0e6903b0da2578409984b1096e12cc43389270d3e471c2b396ad2c3213a4b1c92cb2d4e5aa42368ec121b64cfc0f8910b04763d5425396a4ad5b1a9c4bc522788c6489cb5685512bc221c42749639238e5aa42b382350356090c0bf932d007e4452b56c6a712f15aae23b931aad5315242a196a4ad4f08d40d5817aad4b262caa2840105ce00ec7d783e4ad0b5a8cb4282eead4720dc2df862cad4343a4a79561985de4f2c9a0961905d55a7e099853b08d959f638991a92cfa48a2b4ec63d0c824832b4dc9770e4e43fcb4cd0a323755a5e857868711355a564be884b0b92483281dc981096212cc2b0903a9e6f4f1c80a8f571e6e4812b49c95310c25a463b088a4a3cb01148f25219930248644f091bcad1f18b47c383daad1b187c87f8636ad170f1c173568987ba5a1e4e083e4ad0b4f2cb0c5683900646e2b40d545279d4d8e37b9362acff02748e0567d808659ee9e582e6a55700ec06692aaacf33e1c9045677ab4e25dab3ac03b2b4d59ce099853b08c559c6b1a835b0816074c8d583daacdf102c8414ed992ee187c425935727bd4dbe233936f08c63b64233534187ea4d02b36d6372aea57bc92292af2c8a491aa06d0bf24ba5032b35d6372bde2f7c91e90a71fe159a609694e11d3e07c2b33c4dd02ed59961d48f54acc758dcaf79255274642a2b30cff122f1597e43891acacbb26044949528acb704f4248565993ea0b92b2bc1292cab135c0ba5653a38a) (ReplayFast.packedGroup 6 0x61c96c8eb72f655dbe60e97cf2fae25ec1ad81cb0ac2421486085771dc234ec4be84071352138c099853b27225edcbb74fbda2060e447d28fbcaf6f2e44a2e928924ca5acc5858fe92aaa5ac45f6926d1f464e8c1ad81cb0ac21a9c5d2925121522fa48bb8c291fee3f8c5f99597184a45e49af8cbf199649cca0a96af24f614ec4be84070d621abcb1d90a7106e36746de82b10eee579cab894551eb617dc76580ab014202a48dc92d912ee5e4c382905726b2490cb5193171bd240bc8a49223211e504422896b52f6d3b2e203856103960d6c99f97d9072e41fcac281ad06523b2c8ec803525c55e06b9d8f50a7231ac4357963b0d4e48bcaf38f532eda234c3a4921509ba3e949c8846107224dac76181ff04024b64825576fac7604cc26b96a7261225f415184e31352101c29d857706b63b84860914d11a64dcc23087970a265dc4bb782f124460f2c0d496fd2f014dce8a688d309ba118abebd7cf12f65f5c9b984d70a7604cc2b081cb2ea615dc1ad8ee12c764c24bef933f2fb65f62beed51102c65f72befc6b12c76135c2b080ab0152029c4bb861f2fba4884231954123725c6abeec4d708725444a1596fd1ca20f2c17357db879e0f0c200975f1da25612becd33f2fab440c86d4ec9a67e0e5c10882171d92561276dd5452ebd4dcebeb85612ea615dc1ad8ee12f9e25ec860922f26e648bcb8d5373826614ec26b84611d9e135c099963b0d5e3f4c98496a721d21d7490a8f29095212b4255898b1eaa10040509372a45f18842fb86cf245e46e44bb86f30de255e4be8cfa511355f5e2b081cb0aee3b84be7897d080e26a427182a32f0e5e94beb897d080e0a8cbe789a92f4a15840e5978709c65d4c2bb835b1dc225ec099853b09ae5f44bca902f21b63b6c0c8818d02c6083c05395109db70a8c26b979521b604cc203856106b6488cb53803b2d0254440538397285a3b6cbea8f54afaf04cc26b979521b64cfc0508f5502764cb48ef8243094e5a02beac13b23bd3b26aa28ec92ebd5c6e357971b1fa55f4e447888d21c15f4628a9279293d5f3e4bd86a712f15f36a829366af9742a47f957c986865f1e81291129caf3a5c1034e8d9d1a54449c28e5721055f166928d2727424db2897c4ad225d597eb2f8980af871a1445f9094af834abca849504ada71824b6957bf9f925ef68ca907aaebb1584bae57bb9722349469393a12dce20c4898979324864524bdcd23b2b964ababdbcd8b2f215ed66598cc6ab1f5484ac757b3ac2e5e629b6c83126d946de05591b6af6354146588d2f198e5ebe68c97ad99ba5ad468257aba8225ad2b6dc9272db55ea601d9222af4f15840e589772f4e04ecafc57a792ee091c0549115041247049848211042e044426d898aaf0f061cbc357a592fa09d418d9036af0f25f44d481ad030606a4bc4820f01423fecbc38f54af47029c7a857a18d4e25eabc7d4c11bd25e3abcfc03b02e95e769e48f50af2334446859790a2270e6c1cb827522255e06bac853b08c25e6413a97811ea95e6e04191e6af330e6c9b59466af2f09ec1c85795807e0c841755793961625dc58f94251fd95e4668e92832296543ca90928b29825e3e6d2978d9b6a5e2e92b940caf1325f410a90db1ff65e1e13a9036af0b5d142305783822e262abb9c0a923455dc617a839b2ee25dcabc0c0830136479abbfc1d10a265dd47a8508590ee21c48425777aeee2602bbec17b03d2061c0c18f75040a53fc05493e512ed5dee11e86b1130221c482b8fd32386443c997930b0bee448c48e8943224218c405590c523814ec698484f309c604ccb5393b104765a042a18557042e5de423053b182665a9c27984e302f64ec40c38183042e4c0abbcd33f094a129c8895777a14a4f9448e91c6a7635a04aa293b0aeeb09ec8ff57739d92262ab3bc23d0d623f4c82b8f5b0bee448c9978f512d4659ec31d9676aee3154c76d839aad4b1c4cb52576f80760b54bac90371eb63e9490a8fd2aedb21848a6576b846a08ecb4057698aa614c4883568185465a02bb3d36b1ff55d964308a27129e5d6abb1cfa5206d565611d9594a79f135c099853b05460d6c20393cf04765d8cb4053cf8a760a8c1ad93cf0aa63b74aef93f303e15d8e2a984a7094a3b6caef8f55072e4fcc88553cfaa8a56549e75761a7525ad2bafc2ef134a0bb2baed51127195d6e46c944120f2250445157598a7604cc26b951108c55d5e9209148aeab3b6caa2575390ee2184ba8c4d72ce55d3e06580a5237d5d3626e9672ae973aac87e574988725444ba3d42b2ce95d1625584ad1ea95d0e09990c110ee3f4ca718f5b0d9e46e4a8880ab009e46fc7c18187265e05eaba0c86111e245329d7d3af281954266838d192a965424697573f846e05dab99c8612e655cf64399386ae531d4446d9728ae77074cb1c5739839e4c7ab9bd29d0b895cd634288bf11394fce49593f2ae67249ca4f5731815252dab97c93912662632b96cf532b0f1844a9a52ada55a460c9574fd592ee25e44be8fd50b96212cac3572b87f2482aa50c871128e5282b94c67d11255c9e91d92aeae4b1d24a49572387ea0b9ab90c9812d82470aa94c981125654a2b8fc4a911495a568749694ae3b3e74887571ba1d25b62b8cc69f12f55bfeb7f8a012ded5c5e4bb884b0c2a46eab8ad261249a34448bf92b6ae27))) (q (ReplayFast.packedGroup 6 0x42248538d111b7a5e248bc8cb129aa331cb578d091a3a4a0ca87928b183a1a9c5d2979324864524a3b96b51a0a452c68c9521298236946da92572126416c9ca907b232a3f246d88da11b22541469797bb2a115e2660e8c24a52b3f94a024e8d87da06b40c381830352467c98181db2a325612ab7d1ab29895726669942f058a0b1c0d48178aaeb332c9399089195234446589575198e349469394051062334c6659273211232a46888cb12aea331c9d095c928094f3e0f689c903dd4b8e1f483f32a8a557411a94e0aef75f5c4be82a3080e420c7c397cf09e6138c4bd85612ef60a8c26b97950a7604cc203908325c65ccc9f9967308c214749e796a72ade39c474652e389ae04cc203835b2bbe41cc0e681d11d1a5d24a88897700761c9c9978174aef7072cbb75787a1522fa2bebd7cf12f64304beb898110e246b4a949787106e58ec35786b102665dec3ba973d29c64ce44698fd320ae515446f85f723724c4c8e1910f2d5202ac48e90c8aef743044bd97d72f0e5c846c58b9128ba4a24b598b0b1fd25554b588bed130221c48d6944317e654a4a6c8c2b1fee429c5ef97cf27461a9c5d2925121523fcc7f8917926be1ac4357963b24ca49b49378fe31bce34ec6ce8d111b7a25f465f8407199649cca0a96af24f657d4bbd86d90e0a1c2c82b95e7183a1d2490a88d324863e9426e914928225ad468597911a3a36b46d79283117e12b425588952a1e526c8e3941319f60d0c3f8936b2d464b8abbdd0c11a7625ecbe797d72f0e57d44c0887112fa26a4203963b2386443cb54891d1246135cbbd898110e246b44be89a9080e1abcb1d883705621ddcaf394550bee46e4055907f26121e24bd290db0c5a4cfc11e929521f95dee46988d72ef6084c4be840705464c24bc4577b9302250c5c8945d25124994b598b0b1fd25554b588bed24da21c48d6944324de2fcca9494d918563fdc7f190a717be4e8c3538ba524a242a47f98ff122f24d7c65f8ccb24e65054b57927b12fa26a486097210266362c357963b106e379c6ce8dbd183a490c8a494112d6a5e446d7889527165154bbd977ca193250c3ce91e10c5a429411e89772efa05ec12389dd0306080a971d2d924454a5601d92dcabeb2e44a2e928924ca5acc5858fe92aaa5ac45f6926d130221c48d6944324de2fcca9494d918563fdc7f190a717be4e8c3538ba524a242a47f98ff122f24d7c65f8ccb24e65054b57927b12fa101cb9081331b161ac4357963b1bce36746888dbd0ace4c4c8e386d90e0a1c2c82b85512bce30743a4921511a6490c7d284dd22921184a0896b51a165e4468e8daf250622fc256950f2936504c67d83430fe2583cb5195f4ae43260435895332eda1ddc82b5787a18225ecbeb97872f8204cc82f84d71b162e44a2e92892d662c2c7f495552d622fb44c08871235a510c5f9952929b230ac7fb8ca928b24994936926f1fc6429c5ef8de71dc25f3c9d18d3b1b3a36f4353963b174a5a9c984925121523fcc7f891791962535466696af24e649ecb9083cf0786101c20584012ebe32f44bb8b1f1da2331ca12924109ee452427d9477252a5ad4bc88dad1b5e3b0445f84ad25c55c86be08d8b1952260443891ad214e379c6ce8dbd2e42073460e924322923f9486494772d6a5e44bd98dacae434304be084d70266362c654898110e2429c6f38ee11b3a36f4b9096a908c23b3cbed81c9038e3074a15924322923f947de84f728ee13e4b5a91432f2211146d783591d5612b4bcc57dba1825f0409984d7130221c4b5484611d9e443c35791ad2a523b84bed8ecf05fe0c1c175970b2e1a5d7c02181f103da25dc9e59778afb75f6c158877d21d25c2ca2a8ecb23715f6e46997db130221c488789432386248cb1d80ab015225dc30f90ef1fa61d7490a8fcf0fd21fbc7a2977723c15f6e99f97d907aa5c2a971d2a706795ece6d784ad0956436c7aa80a1267d432626b81331dc2138c17f83072ebe3ef486495449f7b3b3c77082ff06125d7c1e29545094e5e62765c0ab267d5de611e8f75208d417ebe084d7130221c48d685672626471c36c86d70aa2248c87484610d4e234c7e9875d114a226c45f88b524024a6647192990d195f064c088712a661b64b8d578796163fa4beb897b1dc25f3c69d898110e254a48d6897d09c604cc26b840713520a8cbd2979521b65dac5c8945d25124994b5995552d622fb4936944324de2fcca6c8c2b1fee3f8c8c18cbf24ee32a4a2c8ccb19c25abc93d90a717be379c9d18d111b7a1a9cb1d8ba524a242a47f98ff122f24ea4b5a8d0b1a3a4a0c8a595211efe5e1c0e69533183a362c92194c122925f04a07576f92fa101c4d482a32f4a135cbca90db267e5e1c050819121ba3d52be0d23b2f823642bc3c13309ae5a9c4be840713520a8cbd2979521b6138cbc3933f29c2028411d8f552d0204ec25391deaed7155c2b39313238e07342a8976b03e15f5e77097cf12f643041ad85772fae072c2b090852c765dbc3ba973d29c65db47e996731eb648bc284843702665444b5384611d9e417c1e983cf08024f6cac297791315417e76790c106b615840e590852e7a3f4c91785f70d5e5154b1d905f1d9e17dc7ad856106b626a41848ecb26d60e6c0558ec323724b6438296a32445417e27b84fb20be3ef405580a123721c14b519223035a) (q (ReplayFast.packedGroup 6 0x342cbc88d1d1b5a36bc9418449117e12b4254950f2d4e526ca098cfb22a60fbc4c552e3a5c60d0c67d963d2292307492152e392fa13cc271840725c60aec15a830321fa0e44b1c97a2a5c725f420390a71a760f949719149183a490a971d4152d5e362c0998d9d28225ad4bc88dad1b5e12a4971563d9b165054b578d091a223474941950f1b3a5044a0996b51a4a349c9d09791106255ca819cec325b205ec0bc88bf292e08f42fe96a29cd339a40815405a0be3f4a82ec5612fae5dec29d835b026643044be905d280a14ac0e781d126e64e14819977523554176beb853b06b641744be84070ac20d6c21c963d06064e140538390ac7b25ecbe797d72ef610e421b89770c3e43042b0897d2c7a13cc27189a9080e14ec1ad813321065dc44bd97cf2fae5dec4be8407210630741ad83e50ac226a486084f309c614ec0998d3b03964e44b1d97b709aa3b7cb52577191a6137423081cb20ce58ecb5396a5047659dcbb8976327155016203835b086e10e48d583db06064e14728c0a5072158f629d835b20ba101cbb682b121060d6cb1e87770a7604cc21b843908a2072c833963b2cee5a967c381752d4a07ac7288e712a21417e36796dc9e433c843ff57c1847a5902ba0c7752e815deebeb97cf12f65dec4c08871235a04cc26b97c120be501412380a92e8e0634b99918eae8f5ecc26b813325965d1c054840b2af24584bec80cd039a43f4b548eab2d5950164bd97cf2ef62c2c7f48d3b0266135cbe08d8b19522e44a2e92892d665554b588bed130221c48d694432a522fcca6c8c2b1fee5164932926d24de49c45ef8be7214e379cbeb93a31b7a25dc58f95f32f12509485491791962535466696af24e649eca0292452efa36f45858d3b2f9e5f5c654977b1bce25ec4c08871235a2fcca948bdf214e3fa4be08d8b163e25dca1295552d625364bc4917919622e44a2e92892d662fb4a218c2b1fee5164a6a96af24ca49b49379271199a49cc93d924517ce135c9d195f3215250146ce854d2d5233ec0e693b1197a4e543538dad174a5d5caba577d88c25df41ae8359068633ecbb581c721fa50acb7e576b9b7a2c2c6548bf3214e362c58f8977284a32c4a6a96af1722517494492652d663fa4aaa96b117da49b4a21926f24e23334939927b248a135c9d193b1197a5daabbecb0b1fd234ec4bd97cf2ef604cc26b97c108c23b3c6de97d71bce260443891ad2a522f7caaa96b117ce362c82f93a3172257cc85490a717e65364bc491791952517494496b317da510c6158ff728b232c466694d52d5e4994936926f24e249cc93d94051fe625dc30f96a72efa07340e481c723863074a15924322923f947468d3b1b3a555c3f687f128ee4784b5a976e9d1b33ecaba8cbd080e13cc184962d2eaa583abbec13309ae11846de8bdf16163fa4aaa96b117ce362c9d18b912be642a48538bf329b25e248bc8ca928ba4a24b598bed288630ac7fb945919623334a6a96af24ca49b4937927124e649eca028977284a2c7c69d8d9d276232f4663977d0266135c9658977284a2c7c8538bdf17e64e8c69d8b911b7a3a3415482af0d4e2e947d980a722660f44bec4fb39ea249040a09149263651dcb5a958f2f213a361f684d702665a9c7678e8d244e0f946d781f11dca12a411d8fb29d1b0fb4baf8ed107ca1004772907719522e44a2e928924ca5acc7f495552d622fb4936944324de49c45f993a32be642a4acb8c2b1fee516465e8ccb24e625dca128b1f214e34ec6888dbd1d1a272409695192b0a4cfc05580a106fa414c88c837b174a33540f38ce117be59acb57924122f249ec8a48cb125293a361f683e51dca1004baf8ed11d1a32a45c8945d25125acc7f495552d622fb4a218c2b1fee51648488bf3214e32f49d18d3b1a22538460e8235047630947bc917906f632c40f194d5198e2f7c35396af174a49aabbeccfb2ed55cce4ee8204af67071cb45c141231d5d1e1ae97471f5d5bf6b7e803b2d1549169d18d111722064c60e8ba5228e59b49228cdf2d6a342ca848d1d2a0a4a0c8a5950f2a424d9abb7c6610cc6423cbc8576baaea452492086a71749563eba28daea80b32a465890a717e634ec6ce8d1112fa32fc9d495572306331cb5a8cfb280a342c6d68daf1a3a307445f84ad2506452ca4d950f2b1d417e4c088712a524304771856720be471c4be855109c60a8cbb5970b08c15f064c08871235a54ccbe096d7039a25f4279976eaef75f5c1ad853b25a6417421b97cd0a760d6cbeb905d20ce4b4c2b081cb2ef65f3c4bd8d3b1b3a25dc30f97b309ae04ccb9993f3259a11840f892dd230a536c0fb803f1eaa594475b8394af675eccba9977d1eb65c6abbec61f09ae5d4ca88942b1eb200ecaa082e725ba4f2c11e932f22425c6abd9d7b3032206340b1900d2eb95ece09984d70a7611846c5835b20ba4b4c2b081cb25965eec9d88cfb2f664e52be6c40b23564582bddc13309ae4b2c2b081cb0a760fb4bdd80a701164cfc109960caf770fb426b97baaaeb32a46588ccd24e65354b57927b1a12344468e92832a1e3f946ce923b2aea337c6d796b5117e12b4682914b29363464a908d2f2f995eeea88942b2c525bf29cacca91722517494492652d662c2c7f495552d622fb4936944324de49c45f993a32be642a4acb8c2b1fee516465e8ccb24e6) (ReplayFast.packedGroup 6 0x32a4ade4f159e2a18b2ae1cfa52b855f3e45f9496a8ef25e45d293a3247941765c88979174a4e8c82e54efad6a53bca3b4fa79f4e21c4be7563d998e5d0abe7d7cf2c7a25ec7d396ab2a765604353897909de25f43ba84ed13a61ac4b1d813320be1594860974d29c658c476496a726de11d424b81cd20ae1004b1c931b1ebe439496c95e5006a488aa9dc4812f9d3e9ebe78981085614eca685665ac1e4dacb3251718eea0ac48b8897ca0bf5f3cb1e897b20be5aac0998fa721821a9c4bc84ef12fa1dd4438953aab0304cc26a854908c53e9e860887708563e9ca7186a72b015e268538c10ad574304433914d0d4e1dd4ac0553bae9a54ea82fc9812f9e10ac29d94d0a82b4b6499a5101a202234a728c40b1ca156466928d27075a0ed44c5565580825952b64c9810aba5b22adbc3431ef20e6a79acf3b1e694dce7b28f54a0a321f482896dd1f3954eea9d9372ae9b4534ba688d2a2ab090c8aa53f798523fda983d7d7260e5ba2b26c091233d58f6be7897b09ae58f4b26952d27ee135cbe7964d2b6e33eca96813320c25644a0a8d8b2c7a379c4bd8ca91722517494496b324ca36f4353963b0d6225e45d28feb259613bc4e993a309da50ccb5396b1197a2c2c5f68fe924da34ec92890a917d245dc937927120be2fccacb8c2b1fee5164665927321125aac0e6931b2f1243948bc8461196215242a194d5198e542cbc853f792ee102c09986a72c7625e427089d309da4c24b5393f726920734b5553f7826650544c086d11f4e4fdc866963108c63d5423a8549013e50b41c95791ad5e5e42b55c133282a3b249fb8877219a118cb558f5503b24c6a82fc9810da2417ab26d64d2c7a26044bd97cf258e249c43386d9238e1ac47e9889929e5593626b963d12f65f3cb26951ead5704cca0a81752d5600ec87e5591ab221204b18551f93021a9c35788cd12f23b2427786d92a3d59364bd963d13025f3c96386d90dae43a44be84ef0d4e25e2764c1331302470cb5496c108de11829fbd15b092e21dcb548460a0bf4b1c4c0905f1f4e3e74b6091c2ac7b135caca897b2f9e4eecb1e93f709de25f4764964d10d25b62764c97b2f9e135c9dd963d0d6258ec9fb89d309de1574764897d277648bc43496d8a45f58ec984855d1fa6417c0e5931b20653b264bb8ec91ebe53cc7d2922f2ee259d4bd197391ea13b2676486af2c76274c7e994551eb65dc4a094f7d8d7e1c4c904536d876e4db2b26c40b12ee187c20086b109da13842ae8fd320be072cac2933f2c9a02ac1be9301237214c481a905708de4882764c1cb26915dc64e982af28565e8cb9c50a3adbe43fc851563daf9e4fdc277897d09da274c270855d09ae25ec158877d06b658f4205840112ee5dc40e595951d925614053964d030e4c042988f7d08de4bd499181912f5156562bb83f32b295dc682f8fd2a1074b7ca6857a38aba11fc91792deac7b135c15897cf27ee13bc4be897b0efa274c2ae963b0d5e3f4c98494552826072c98d9032a8273d6c2ae905f0d9e25dc8dc967501564b7cb9c944ca7ef25ec3538978a06710ac872969eac1704ccb05515380825c8aac0d58112f14b8e20583e29d933b2410384012b09512e2ae8f51200a512a736ce6d29b943265e096b09cd339a417355f5a8564bd2af2cfaf2bc94c4e18d946c9f4f21dc2378fa70aa21182a0ac47d08e658c2a6cd49b256d4eee2159672a45f0d8c728508d8a7e4232af1c3632bc5394e26b969eaf235e44ba1ccdd2d695f3ebe7897b0d4e50cc4bc5405848e3ed2734c2f305c942160e58561210959de1969584a0bb494485457218126467abbdc1cf03a23d42bbfc1cf0a2e5dfabebcd251a4e5ba41da83ad298d5f3e5c8945d25125acc93290c116163fa4aaa96b117da49b469d897b2f9e4e8cbeb977b106e04ccb9097d706b6158482e887710e241ca82ec56112f65f3cbbd835b0266430482e87752e7a5d0446984dd2ce610dc21c9677081646ac73494052e7a1abcb1d94552e8539a60e58247015257e474a818d032a39a2b3bc97b2ef64174ba090c10eea234c26e96732e7a5f5c29d835b026620dc4bb861f2cee419cb1d86b11fa6415c7ad95111ca605d411e9121265d59debe7897b12ee187cbeb977b20ba5d04860877511a61374b398439086e04cc29d973d0ac20d6c0e590672c761ac47e9967702f6415c91790ef030e060c9dd57219302379c43897210d4e46b4a948ba52c761abc3588bf328862f7ca6c9251214e49bc61590a91fee3fcc7f18ff122f24d7ca0a898110e21ac498995f52e7a415aa0ad4150eea5cf4ad594e31fa64ce4a2a905711be17dc8e1910f2d5246e448e80ab219150565f993a316163fa45c886a7174a49448548ff3214e58ec69d8dbd197e332c93994152d5e49ec97194152d5e25f44d48bf327462c2c7f48b910d4e2e9492890a91fe6429cb1d8d8b026634ec6888dbd22a60d741ac834319f6342468e92832a1e40ccbd982471ea246ac8d28c1d248645249c293f72dd2504a819cd8b282a5abc6848d111a3a4a0ca8793a3161636745c88977163e509430f924122925044a0996b51a4a4e84bc88dad1b5e1124819515392fa13cc27190a72c761a9c5d28b0b1b7a0a8c9d18fe9172249448548ff322a6452460e9242a2a725f420383e5282a5abc6c581331a76367468894112d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x430479390411dc7135c29d813308c25654151979509c613cc0e58ee32e16582c99f823522165a0425384a51ea9410626b853b02661184aca89532df25c7e09984d72c763f4cb53875f2e3e5a02bd3c091243d3c9e7d3897d2c5a5a14c0084e309e63c9c15189a912f643046de963b0d5e1ac446297a721aa36748bf8cbf12fa460c6548b9128ba4a2493296b31fd65ac45f6926d16163fa482e8be922ee49bc938927717be492cbc48c2b1fee51646658ce12d5e49ec27184f320822fcc7f98ff122f24ea4b5a8d0b24fe5c0c6998d3b2a423dfc94581cb27464904798897d13524e8c5ef84e309e641047f596b116163fa482e8be924965e245f98ff31fe245e49d496b51a7645fc8c18cbf19522e44a2e92892d662fb48bb8c2b1fee51646658ce12d5e342cb818d332a4243546ce926524da49bc938927724f649fc7bf928b2482091c8d288af115a43fc0e5897d09c613cc15184d72b2a5b3c021813324525a9c11e9681042e582a798d5d71f0257e2bd3c977081e5e9a920d4251a762fcc86a8b0b174a36748bf8b91163e490469795051fb63694bc58db50ebe495ca068de9128e521449388a51e621c14383943b115e22a445588ad23964804b6893e50d1a48a47cb80431e1e3efa793d0c11f4e25ec7939800b01f10e421b91ab07b60d9c80b81632e9149064be9183197e32a492091492a76341c60e92b49e4f5be44a9897d054658ec7e98f5f0ebe3c9c79888a51162603c4a996f91fa61d7c452872723961ba430a87271152254c90494e50e32537c8ae980cb01f25dc20792ab110e394c21c97492356405cbfc905921c23dd4875580d908a205aa6fc7190e2241e2ac7d58f1b595e0645a8daead0b25f44bd82a3300226a4b1d86af2d0a3e1c30f9455279225dc7af840f048e46fc05197492f015a164bd87130d621abcb1d897d1f4e60048608edd118a25ec35886af2c7625f47d382a33002138c27989a921825a14389893b2876254ca6f8f530ebe3c9c45288a911561afc389860124125394394980d13195a16b428f27301e24ec09981cb0e260a8c26b967d2b2a5a9c33186612d024c3410b85552bae224c7c086db2616082ac07c977081e5e9ab42d63b12fa0a8c7e9958712ee103cbd351d59072475276ec2a309ae5e5430084e309e65d44099853b2b2a1184b5396811daa3b7425384a509523d54aeb8f81213a072c99f820b0132061cbee9684a13b254ca6f909d114959fe4bb95012cfd5c0e68f8d072e0654eac06d15d10661ffab67c2472f2a0bac911831b1ff6060c86d96ceb0175be4b4b580992fa600427184f3135225ec7d3963b1fa65be4bd3578ba1aa5fdc6da8de92f1558b6353897aad0b0a8cba89223087200ecb42901705a258b2c03d541290960167098ff8adef39bc0f6580386ce600a82cc3f720b25bdac01d0172a22547ac00c97b0d4e25e2bffd68505d55ff617f96852b7d5fee6089660aff30d3c7465053a0a6565a771cecf09ae56540e582a31dc61554b859681046a582ab3bd67721b55de680a930d2ef23d5abfbd05729093f564bc89770e563f527d8c34f1f6148fe91f9178afeb14e47fe9218afe74c3445257f18eea4e0abf7c53b2a2246f2b4ac97d0ec25a529eec9770c2a254c9ee91bb27d24c34aeb88a50d0a1d6487f4f1f8ac25c4abd3d7a52f4d5b464bb90ff2da23c7a9c7c53b271d5fb6af397251ea55faea889672a40b207c90257e9a152492abf3cfed214e490abf2c9812eb222c4bf1d5111ca55f861a79542aeef248c8e356639b62495c7e496629d97495c8ca57798eb2483e3a7920e9f333e647e5570d82f6267c0bc51439fd65ac29cec40727393ef666f96b4a203236c35786b12bce4402bedc61f0e4e3df2b50c6b12d423f4a935c8911102234a94ac83323514e064c08f9d2a5149a666e9269285e45249c09242a72b4d949ca566b996258f2829d413182154661fa82f09f6725e45d293a32cd95dbe1a18e8d87da0f8ab7ec8df0e3a514abb5d42b279155d613c922aaecf0a0cbb353959cca5df29d8cb3702262cd28a6c867229946568498fc920b646547f3907b1ff15df623589cb08c9531ea638f54a48b1c8490456ad89aa14cc1fc824124155d1e21c9511270a4bdab9dc2bb2e764e129c5c1ad23b15e0e59a81152f055d8e9b186e10dbe4f0ab52d1b91ea53b7e3a8867b11255ede4c0835b2bbd4e469f29640a80b50144bb5413a3022fca764cec9229144b66d68daf211e12b4255912cae775444b9d54b7a96e25dab98d73112ed5ce6053942a9e6b1d5c79a88a4af473e044515771807e591ab76cc0718120884b76522f915a1d5c452551f82c25ceaafec40b2bf9431e20594a69eef091c8df52f193020d6cb1a92f103aa3dda820c2a32082431ca8f8edaa96f02a412394b6a87b3c1477f8f0328795e366d2940f252236446c590d52f19547e6038c09044a08847fd55e9881657a2963c75d1fa55cfe0d5973ea19b3f6c6d257919f0e187cb1391609f8745b47e15639895240d29b7ccd30f963352764d7cb2485417ea018d05229636b46d78d192a4212b445f94c129365714a07558188ce283c2305129aa2244a2a9dcca912fa32fc8c19726ab7b2e44ade953b22923c047819243226e58dc7f9553b972256f466e914919a6335492195311fe653ecb1b514199a63354acc9140ab7b) (ReplayFast.packedGroup 6 0x49b45f4917724de49c46148ff728b2332c939968517f644d4b57927b1f4e25eca508de908720abc80b84d7300258ec9848ecf086e565469d8ba5274636748bf90c11096406c2e3912d2fbe3d942b088bf2bbe575c7708f81300a5ad466e926919a65e4cb3b948e9e532f7c9259789184a45e465894d5198e5abc93d8f2917e63fd485389771642091c8d580a32b7a443477196b52b1e436cc0284ab296637a2772d6cd12f64fa4c0097510266073477296cd12f6602c9f484d7300258ec98487050a7604cc2309751039a5ff4b428fa70c021afcb3e97ff1d82436cbee876121823f3c33085612a62028499f57dd92ee091cba480a31dc53b967728f5b0db25f74b1a4f29ad8e1a147948ed9095612b48d593a8b00b10e46de8d0b24fe543c945929320b6601483d925b24ae36d46d294c12a4234cc68f8d052f7633eab66d6cd12f65a149f497510872601ca1581d11eb60abc80b84d70a7604cc23084373016362cbfe962d16163fa482e8fa70ec26004860963b1fa64c24a498c1d1cd204cc79484ab095a3d54a6d910d265e032ca7c4e699fea25dc12391ab014643ac77190db03b612aca7088a5030658064aa82029feb429c5f9897b1eb643047e993b509ae6004b1d930903a25a144fb962d1fd65ac45f48bdf249614ec0998cbd1f4e34ec3b08b9128ba4a24b598bed195236748bf92651b7a212c7e7901b0b8e44b4bef8f011eca158445f88a5128e37a4aef83d9221a54c47aa8cd31d863fd467d808b06f55f7e42582af0a7604cc3b090ff202a3d5c2b0860b0bfa205c903894725e25f7c10c933eb00f5b349f49751087210dc4bd8fa73002601c772d7fd27d2135c29d813308c23b3cba8980b12f63e9cb429801218258ec7e99309276a524c77296c70d0a3ca425584ad1eaa580421c84370a7604ccb3a91ab2e92405c0e8910c9dcb072c77281cb1d9e14ec09984d71f4e5a143b098012182158445f88a5128e39a477096f69dcb3b940e5853b0266135c3b090c110963f3c90685c721fe40547ab85610c1617f440b92072d7a251cb1a97df259e4a9a772c977048e5d240518ee32e1615ec772980ea0ab25dc12391ab20a958064bb87271db15b364bd90c13016234c9f497fd2d0a3e9cc0086af2d9a0abc358963b0e26135c86081330a764c24bac846124123d6c0e883671f063f4ca499601213a5f6c25584ad12ee5c6c7aa5601ac0225dc0659054ad9b25ecc0586af0e2618049f484d72ffa3e9cb4298012cfa5ffc358963b0e26135c3b090c12ea204cc29d9309086e10e423098071d823f4cb6693b52fca254c84e9735225d5f9698581cb21b63b8c904969d12ee028cba45055814643ac0ef8ee2ac031d844258fcf2d3a1c84397901b1e8a46a4324883310721f9c4c6893f102d5c6e065979b812e5e6ac05d3e909ae25ec7d396850ec2600486082b10efe1df4c05971b039a577482b9751026614ec2308ecf1cd23b8428696f6ae373e9c4bd96850efa0ac49f498012ea210dc21c98071fa55bdebee970b2dee4cfac03cf5b2dde3d44b3a8976a7d325ec7d39685300243049f4962d12f63e9cb42980121821dfc3be98071cd23b84b8d8fd305621dfcc0387610efa602c7348a050aee3d6cb0088c520a95c6e4bd968521823e9cc0082b10efe601c0e5971b0ec23d6c8dc96ef12ee091c88f96752fc94fa646984dd11aa2364a8993e91eb63bbc78e963b0e0e1c14aa096bf2856050421c96e4ad7f17dcb7c8f5b0ec25804b5f90e30cca5bac45253e991a61d84a8991b92dde25dc0e58247110a447a82acf1d0ec21dfc3be980b2c761c1c38294f703960ac43b090e32bae22947c08955129a24fc82a8247291e080c10b80f101da03cc82583e307d2557282ac84b26ae46ec82a93e927ca1e7c9098f232ef158060e589772cea5f94aeb8f812bf1438e42585f7039622bc45690ff1db2197c2e3930d202a481c2b0821901524cfaa7bc83929ed39a60e59634add7212c4a6893f22ba26349f288332dd63daa88fd5d7114a255488f580b92a6602aadfc16302c23d42a2dd45b22913b8e2b08208affb25ecb428fa70ec2600486084f309c60c1c17f975f07e65ff4771897b2d0a0c1c17f975f07da3e9c1fb8761218256fcb42877d0f521e9c7d3897b060e0bfcbaf83ed300243041fb8e6903961d847e985f721c615844038805269a58048dc55bf91a61374adf804311a6544c2fb90c3110a438c382968311493b8e77184d7026614ec4a995bf2f2a1184452803b095a12ac25497591eaa5a040e8823529b5490e60e9242ac031c1c8da4e69adf25c6abfec3070c021c4c26b97fcad0b5a14020897d07ea135c73455ff85460fd4aff8a052c01544ea898fd2ad0b60044be89a912f65a14820897d1f0e187c4bb840f2c764aac12391bf01465d62820d685300225f427184f312f63e9c860904112f64304358963b0d5e5a144be98011f4e1c4c76e5041a0823b8ab42d68512f63e9ca8998090d5e5152c04c97d300213cc27190c112f65a1446984dd1f4e544c1518fd330125be40e585f712fa565415197952dde1c14bff96bf064659dc3318661261a5de4aeb8f651f024c647fd580992ee103cc04567582c659d2b42c97d12f65a147c3861f300226a4a0253a9a21a3d52793c9532bae2294343875f28a95a164be96853002138c279897b1f4e)) (q (ReplayFast.packedGroup 6 0x3e0c425861f1ee646ec332866728824fc43be90e920ae46e295ec2b1055e0aa495e8fd31eb64b7c99153c98abe274c0e5915509c23b14ac2898b267e082c298819929a24f2405392de9d8b0fa41f18ec52ebd55569f4897b12fa13bc3538978a38f25ec7d396f927d2447c8e395550efa3f4a8e3d3e912f625f427786a712f15be631096f8aaab1abc95e8fd328aa5be2729c42b1ca614ec2399220a23f10acba8527ba02e45827f1ceef1fa55b4eb698976a4df49bc7f14fa39f463f8a938d26f24e13f9e7d19270a0b7416c7f34fefa0b63fbab57d6af24f54da6b578d0aad675abc6844f8b9f165aca944d2892d653fde6158ff6ad632f0cb584f379e6e25fab90c3f12e41428e8518976aebb072cbae56bb86b65e42bfad7f513013cd679a897cabdf09fcaf755a9a96256a27becf7d12f55b6eb6d897eae9f5d3c4bb5769aed22602846d08d130159ce7be897aadb32194b6c56f58fa25bd2b29d6531301422e8458980abc3072caf0554daa9a25da7ebceef1fad5d4e1d285650686101c0508283073953ce77994f29deb3bbc77a54cd9dee5332982d30512fd49962148165098e4f5ab2ac2b10f05475638e91d4afb75f6c4bd551f8872547ab56c5772d59565626d9594ac873e1cb2153d1885a4f427ddd16d1f753f1609a8fc49f8345b47e04ecfa2da25d42e94fc79f4a3f1aa84d509227159467449650a2935d14ac057e7afce4522bf6d0af2fd93b367668ecf2b014fa609993e9047258ecb2a58039ec2563aa7cc0c329f248229f4d3e912f63e9cc0186210c4642bc35797ecb0074fa44bd98032e7a4994ba99265039a14ecb39887710e21584910567392f64fa4c01973d24ca43043ba88d30e0a20dc7e9879d21855d4e4c086d91fa5499693288712ea62602932d26521823e9c4bd93e930061dd446984dd2ce6251c48c91052d765b02b39d3e92182600c4bd92651f4e26043ba88d309ba5d04b3996bb887210dc3ba88d32e7a20dc7e991b92dde430c98580ab12ee5aec3c791ab26d14996932887710e2260429d81cb0ac24882932c97b27d2600cba08713026608f48608fa70eea234c26e9265128e455c88284610396536c88f526592f61c4c9f498032e82260429d823d026643047d381cb29b61dd446984dd08c2447e860877511a61374099823d2e7a1d843538fd32c7625e48dc817b2892061cba2911ea49f493c6d7573b906e528c2db95dcad773d6c8dc80ab12ee103c21b84392a2246ac02891bf1f064822c01c97d27d225ec6ce8fa72182600c4d496bb2e76499443b88710a76072c2b09220a4cb2e44a2e928924ca5acc5858fe92aaa5ac45f6926d12fa471c5ef8be722ee49bc69d87790eee0ac49d18cbf106e45fc6de86a7174a4174b1d8fd324963d6cb7c85f72f122fcc61590a703963fcc7fb8ff124863f8c8bc914926be32cca088ccb29aa5ad493996af1a1649ec93f92e1197e25f468f8d070ac24abc38290c323066002957d6f923725bbc4098815269a25da970cd332a423dfc97086d90e0a37a460e96a32186460ca76923b255e341c8ff978aae7714ecb9d887710e2072c2b09220ae7725f4b9d86a70d6258ec357883711a65fb4ba68f5b08724e1497087050f3a430ab5dc981220a5aecbbb580392f61a9c4bc57778db23f4ab9dc8370e261804a5191a92d4616dcb9d887710e642bcaee8f5b26ba561c05589772616547c2079385238246fc08980cd23565ddcc0190faae771c4c35786a72e4a5fb4b1d95dd1eb64d74ac380ab12ee5cec7a1578b9a5e54147ed8da5281e4a446c8978b1b1547fe58592b319f6158483595112b4e25dc58f942525694b8629d8133039617dc7ad91b92dde02ac4bb840f048e46fc8d291c1019a600ca8892e129ce3d448ff82711eaa4b6473181132f824cd2c00d4ed2e4d471e41b87130c0246a4b5187790eee577438982b10d4e58ec7e98f5b26ba561c05589771e874c2c20795a7234a4704b3f98032a22044ca8f8f551ea243ee13891fea7d34fa4438975313014da69c1936922da41dc8df57778d4e58ec7e991a52dde59fc7aa53e992f63e9c86093e91302251cbbb90fb221e50a436c86d709ae3d0c9f48fa71302251c4bd90fb09ae54a409991c70aa211847679801221e1b640e690c109e60a8cb85971f047607c27a1c97d0ec2413c87488a51e4a234c3538f42ad0b600cb3ac2af2ce95c064bb840b01525c048d192eea7d34fa44bd861f12ee1884b428f871f4e1d84c0090c13016234ca8984dd2c765d4498481330a765d2423081d106ce5e6c12380a32e8a575c79388a51f025802875c08b21d55ff61ad97ccb0173e9cb42897b27d2188487496cd30023e1c30f81cb2e0325dc2059700ad9b1a1cb63529983a60754a1552e386b64b8a9f4d3e928666002964c16125915c064bb824701525c04afc53b3807e4eca7a1d2011e864a629f4d3e909ae14ec09984612ea210e421b96cd039a602c6c597fd197a32a45c8945d25124994b59962d1fd65ac45f6926d16163fa482e8be922ee49bc938897b1f4e5a1469d8761300236748bf90c12c761c1c9848c1d18523fdca2c8ccb24e63b94157942b202e3d6c7e993b529263ca44bd8439055e405ca158c1d086e0734c0086bf20aa32f4654962d1fd65ac45858fe920ba2fccacb8c2522f232c46638b9128ba4a2493296b317da) (q (ReplayFast.packedGroup 6 0x45ce7f4925f175a43245f4917320a642a2c1ccdb5281b495ca065837930214ec21591bcb06b04ec1098207040a073498555c5a9365712c19c78f0c5d3c862fe8f210c6157a61a195e8b0634b44c075413a47a504aa2dcbf328b5493e9278dacb05f212c30588169eef25dc0518f76b01f4674c07582d86564772c15ce371ffa60a604591e6a37f02ac32591beaa4708f4a914e99839614441044ea39d463a5c102518f8276463aa3ac9810da251d2748ce911d325232c13c23d026605d2a37c3ed28dd60962b380a92205608e0e686c9279d60864be877511e25e22c0fc397303b41dc90653fd84724ff2c0dc1ad009a42d2b01d02525ce580a9e9c71912424f4abc4c97d0ec2212c9064fa992ee43949b2804b048a043c7d450a99fd2497c5d690c924a242a4bc48bdf247a429cb3058198abe40bac0bc8370b7a18aac0ac13109321192bf2c981124e5f92c09c5432069565e99696bf2b2d5cae2618579047e5caaa45c133291560460c790aaafcb4b048e1501d93024074bf257eda00e5fb274ece9d08c560368558eb323a13e5e13b8490b00f3e0cc0356cf80a63d42a9bc3f5268a54da798d05723855ad61ac96b4a483027c8e056bf86365afa98cd08924f960260e5933e9dbb05048d550419eaa09d418c5683a1b641eaaedc31b0642576a791c13b1ea9484e86d83292b095bae0b292d9034d438e9a283dcac9f0924b2755dba4b6576ab5fc27523a5469e12391a6a87b2194a1e50b9a1722e92aa0cfa50ec2557a78ec40700aa02a412391ab02055c2e4c086c912563cbab3fc9772cfe5c2a897d54523d55cd63ae94cca13b159484e57e5928e443a7aec1c71eb93e267c68a251f11427614195a0a43f023490f580f9ea243f47ae500f848e403a953c04d21554b3e8d583e2a99726043e994caad7b014c87e56f79eaa3fec0268318ae5b401cb964e699d2e3a84a4658079f021adc7d057bb894e40d292dc231045a3d5276bc4a123b93b5676a8ed723bd41ee09d820ea4d3091c9345321839e4c829d4d3a3219144d64bb8055048e44d2beec7af0f565a1aa59cebb21b53b8e2ac898aab7b072c2b0902eac9f1564b274ff5a2da01548da52698abe051c1014f918e4e3e42ad1c5612b45601680e9492afbf3ac475c91d69dcb084c772513592ee104cb985597a0aa4452bc0d7811b59415602683211f353ca64bb80550ac25014054907f23553b9609890cea70f21e49c34f2fa38a29248e1547392ee030c4bb82470152102ca394f339e663cbc4694feb9302218c8d6562d98223fdaafad5f51ea158067ef97db16415a1e4528a2711413c9e79382cb05c25a1a793c2cb05c20f72a89d7371f853f7677e867d1fb9602e46d877511a55b8643096e0ae3f16ec331862eaa73188ca9c570b82263d52be0c61f2ce55b7e4bb87272dbd3d0e1f584012c0d5dde8248fceae9b260436889492a795e2e7228e431c8e4e7a7bdcce12d5d4f769ee8976a29b1dd48a65181ac3a46047295249a4923dea9f4d03b27d147fe4c0842b0aba40bac00d17519514abe0d494e0a5c31e74469549984725262b5ac2b52ee94e562159394a9ab5154b3954119df6434a8bcc3f52a6d58f64be8cbf230658f2921c40b280d3fc6bcd8f50a7f708e49fd4ff9898e04cc2a6846cae571524b95505ba0b63fe291fc551125648629eec84b27b94fc61ad93f0af075e0c59b5413acc2504c91f551980825462b64d03b2d914c8e7d287612af14fc620594a6a98f0ec4a634f739a5e3f2a7b7d5091f95523e3888630a7934d7c6654edb807a488a95ecd311f95531680294c4a40b17f4902556782d2559aa53c561294d5a2e2b081d32d1550f63a69492a6830ab49a04fdd8d7e4d8c36e5691928e5a427f7cfef1fb95b86b70943ca2ab091c054840b1d29578e2b095e2a1c317dc8705539906e16dca5152078bfe183490356f590d25bd29aacfdf24a14afe67096b2ad570d3cb44c3ed2d115b269f48ec52d925aac4bd56c9a7d23e9cb64897b257e25ec9f4897d09de1a9c4bc56abad56430441b8751220217dc0e5842b26aa54e487052bfa57e249c43394b50abe56540e586af0d621a9c7e9945520ae25e489184e109da274c8aa92bd01564cfc10b96771db54afe3be92bead934fa424093e91d8a5b22accd7431f7a566491d943f2c394f164bb85cb0e664f12a63c3b7075a531a762c4b31d8946366c98da11b6e495c849905b1ff25ef47e490611b615bbe7618275072551461a38f79072d4eee4a987612b255e265ef8be724965e228e3cd1f1a65468e8d591a2a32b36c48ca54d1885614eca684ec5a7d23b1421591c712f643047d393bb0a765df4239847728a24fa44bd84ef0d4e25e2a28c97d29c61ac4353897928a25be47ce94d0a8a3072ca688f9d28a224248dc96ef015646344bb4ec5a7d225ec8e386a712f213bcba0897c9ca72f7c91e90a72c3940460ea9010a677254499d51c7a38e25ec7c38fa727d23b8488f86b10d4e25e427784e112fa5bec2bb83d907963bdcb7c975f0abe072cb3b933f015646e482b8e52acef56141999676abb7576c114941cadf71abcb7d8fd2a023091c80855558266118a8e3d3e9238e157c502857712f63e9c770911f0396555476286a712f53b164bc89d309c2455435786b12c764af476293c92b0a262c433933f291e082c7b780ab12ee) (ReplayFast.packedGroup 6 0x21ccb92591b92fa25e4125991a9d0b25e48b389a9209539e673c8e850409646e4bc84f300aa106c8558ffb1d423a5c8ed590f90ce643ac8cc40b2edd52660b29498b22f25fc1f89430a5834b044c05915a09a52d2c89c34723855f964c087d72fc964464bb80a51cbd4b06960990f925262f28f3c085012e479ac86c04b1f09642e05495f0b21348c47a859078aa2142c8e6590586b655fa8e7c35f0686473c4bf5903ac764304517981ab203260429c842b303163fe1a7897ea837506c7aa58fd91e25a42c7dc2a3203563e64bf834330ed5cceb9982029ddf3bcc7778fd2b1e30734c7858f789123e82accd7432b321f2466958f5ae863414c3858f3aa0a424469758f18a3a4722bd3c0a12f4d5bd63be96f4b1df10acc76cf5521ca623ac75c9770ac202a412391032382611c7aa58e98ace1574ac94f1f83963c7ac73c6c90e264c2ac72c5652bc9638e75d8ec308c141c647d9070a2431f6489058e1848e01540d358dfb0ae4092c69c57d31a563762fa9640b1b70ab4aac5071909e41c2a0bc97909ce505ac6ccfa50ec2583ab13cf870c3e589cb0358d7808618d2c6ac61f2c4e61e281ac2172069634e2049192a06b129481a4e4fa446393c85a58d189423de2c21c97f0686610c34f86a712f258ec26398cd12fe1534c684ee38aa63b8ac68c3f127e9633e2b09112b087610c4bf58cd825e06a4b8658438d3e1a9c4bc834307e24e947239842b1972604a1c9528b19326048269104b1031534c405815ab3e27acc0a58c79f5e5f32748c5bd0e2e18da8abc53b22ae2602734ce691d2211827c5cf8b176e4a24a2e8b9113b22ee2c62c97f07da20fac61c97f06961f82c60c4d911c53efe0218fbeab2f565c4be56698e2659a2badca432eb53c8e7918978a827504c854567f8cd259faafacfaf2be945ce353897aa77b072c9de4fd99fb245ca7eecfd312f55356a6a897aafdf5fbc4c055a3ab462602782cf051fb9601677b9804a9f33e1ca7c572992765ca27f1cef31fc5396e0e48e5aad2b3bbcb4a58bf9dde3f4ac3bd87712fd60964a39824b037606c4bc582b83a260aac2bd85712f1548e3899522b04f1c5cc13586590ca6192c25c8f130954f4e41e93d2a13b13bc84e56bfad7e25f2aded5bd13013e467c88976a0ab41544be5205a40a25fab84d70912f946368c68ecaae4b1f44b9254a18fa6528290dd0c109ed42064c09081243562f64c091cd147e470ac5dc917130146fe7c191be9ebb10d47ae4f899f1225da9b8c2bb26e14e1e3eb9386adfb2494b7e54d1a9a22602b7cc7d52df1561e3ea95869f1f3e3c69258b987da4bb2c5bc091297154aea958980b16b15fc15696aaa1633bcc77c8981128e42c2c59ce471c8644c2c58ce4d1c9244c2c57d0fd2be162b63c88ca8b15725fc13383a11e8d523e332948ea66f23a499b54ff8c6208f4a7f5773aee625dac54c977048e62a2bead7d5041d3eae812960e9cb7029c89953bf88d24efc0bd4ead9d5a396c7d558a992ee02a472f4e739ce239cc9e755c78266571ac53c9dd03d5629601f98a4acbb219cb2e55c789ae457a747ce8f2b8d6296190931ca1773d9485d55b1924256c2c51c931126a2632c50ceab3139627e7fd989c9e633cc44c0589d92fa40dc4d491d29e5f3cbc4c0589b84ba56b2ae9c97b0d92574ac4cc54d04ca439ac4bcdb11bce5bcac4ac4311f29624e6ce8d932b1a36846db96f2b1230fbc1f3955c9cfb3a2473e8204b11f09acbbe588d842606a48ef556dae8a55b47aa588b84264892c3fc21530fd3fe62148f5521ca09ac7fc4f8f9a4e4e847c754cf9f02533ac2cc97d0eaa40fc8fc87c905dd59a638b966930b16226364892923994efea2493beb10f09848d552d792fe09b496b555f92fa0ae4aaf5885809a408aaafc4eb2abd620e4bb840f00aa51ea905c5792415620604881ecb0ff02440f4547d92fe15141e0947cad2b25f44789694af835f044bd52cf881e4b3a791d0b522ce0134791587d91e22184aad4e61a2ce39847d053fb847204cc9fd89d502e5601ec03987b93aa476ac3ccf8707c561de048940f874a47ba8ebc97d09de01548eb95829cdb56e473691ecac2b1314b0a54e99bce3f6ca6594e9281d61d67fd95db30e702449e758719a3e4a0ca87928b2526416c85f92571b6a3694a60952130df4244699586d8aa214fc8e6586b9c8238ec8028561072161a691486350c5e3dd49e59216b0cf25ec30f95d2aee30c84bb858658e96524ac31cfa50ec20e52a36ceb328d940ae7aa8269205561867d292eab0bf34c4a8254918d92524283dc21320f55ffe7ba92169cbb398c72e91c0a2df45bcbff567784260854b3b832f066e3d52c2ec3252b093b6e76d8f54b0b725e496c8f55027a5232c2cd3091ea9531e1da94c6add704ecb755857835204ec8b358558276409299ec979267a4092c29d5b921f161460b286a912f14cf609d933cb09f25e40b284eb3035613611a81f0a1cf04cc8734ecb9b3a364c6d0958d1b6e3b2ac0cd8191301469e4bc84eb00aa469ac25c97d21823e7c8e891d793ea475ac24c261205a5dd2c23ce871cf20e5aa5cc97f297247c29c9cbe7288630049c958459c92390c04f9025072d610e263813325b20594b865841a0ee0f82c1fc565073960f687296c39eaa436cb61583b880e0a0c9b5505392ee027c9168e872381)))) (q (q (ReplayFast.packedGroup 6 0x4d32b80c61f1f0e50143538978a9e73e1c30f94f312fa50143538978a80b25dc02a9404a9e725244a3861f12ee4fc43108f8729e65c0472b857f2d75395ea798e49128e187c4bb8567333e3e94054840b0c4224145248f8711e2395c7e986a72ab653344bc8fa72a3e5dcc0b389790ac2091cc2b9456ae0325fc7e986a71ebe25e4973963b02765c04a464e578efa3f4aa79c9470c3e25dc2b3999f1f4a0d6c9f88621120a3e1cbc8857f0a2a142ca7990253152395aa79c97f29e61df47e95555b35a3d52a79cfd32b5653cca6684dd2aa9395e35389789d7709d475d8392aca3391409795812ca2395acf3d11905c93af675e8462b3cb072c9c6514984de4522918c407207a48c49c259e392fe0d0cc55587b8d6225eaa43c97909de051ca43824700aa61eab82c93b2e09601677c904d3009678668891389e273c4c90659df92f6187ca0f54efa74625e2b1ed63d29de5d0abd3c215074a5e9a86fc57f21bd557e4bb897d2abe0154a02827b23553fc67d78ff0b3bb25e4aae8165291948ee4c0853b0856072cc0c4fbdae863ef4b22923aa5af25fc1fe92d6a90f25e402a84ef290d676e2778facb3b31a7c4bd59d7930214ec8ff59d39c7e674aceac1d12ef6674e1319758adbb1b54b6e50b792fe022c85b51fb912e22648fd59d1877a0ee4aae520b8a9608ec1f7920ab39f0ab42bf84bea3ef1e1c3c691f6aadf38fc71e956eb39b015483154fb966e2cd4a7d866f2b95672e7ba80870c61466e4bb840b2335672626b897f04da56ec1f698b92002614ace3d6751ea16716c3d8fa0b38732fc4be918324ed67061348f54b0735304c1c59bf8a7656f2cded0c111e623c47cf90b523a225e48558eb325b147f6193985c9f5b25f42038faca23b25fc88e91fd04de5b02cb7c97d081e65ba962c6d9258966ee4be827b056e4742cdcc97917464684ccc59b7a7264fdacdac2df05b2118acd9c5670a1e4722c32c77730c93e3633388471f1966c64be84072b2d5c8e22c845d2e4560be40f982e9d3704b474d81f0b35f154429f974cb16f4094c5b8f54adc75b8c7f9543b9f1e50eacb8d97133571584cd559ad814239ec10459ab868e5f1a93ad97112f13abe13d8eaf2c1d3e3e3888719131939563d395aa9cb3396472a50bba1763e3aa48c86329214c862219320a4e749cc93a9645199551aea358976b2c71dd43b0991d32c566a6b7c97ecaf2f015427591d0a00b3d448029796b0d7104c054827b30d549467f49250b34f1854425865eb34b051ccb34f058e26180449d8f04b34703647c259a1839a4822822d58721d2411293dd67524f5657eaca995eb33f0d6cabc548792f2051ca43599d8bea411accdcfa52d0d3ac67588ebb07354dcea7d93b126e644daccccbad2191438ea1583f521c5665e2258dacb32b1ca49bc598992fa392c7269988b1df392c7268e470a7263bac09c35b2645593e2bd964e9ddb3bb4ac29812a08b25f442590452e595756aea90dab3273a5c26b95bb2855664644f8a471139663e4bd87272411500615294009d132ffc60a4e7b9cf63a241cb4e559caa4742cc6c47d09063e82b29c35f068e594a7d5c3431f55662e20396beb313101cc4f598797be429cbab5985826e412acc1c6010c6d42a65d28979172242a2cc0d0ff32a163de24098f6b2ff21dc8608481114965f69869686b2f74ee4b8f5979ac565f1acbbcec32ded65d613d92f8b2e7159c2b091ccb2e304ec0d48e849d3f0984afa5009a0122602a29d0491242514a74dce9b1d3e05eaca8c71332a165be4be827d2b05659ecb38978b2db1c64a7b4f139e2647ea917c863245d65ae34288af10c2227acb4c9790286659e2778fa0a10326042af9080b2cb0984baf541b82824c7a953c97d1ff613bc953941ab2c7254cb4bd6f92d2d43c626e88dd21e165862799192acc3137446e9308a37725dc333884523753fb67f690a72cc139f64bc8e851cfa4b629add35b12ed39b6ad28e6cb0d3010cc3451cb929a1cbc47791cab21f643c4c05547a182551a813c213204d657eaae94e09ceb25fc1368a0f2c5239d47389216a1534e8c854558b8262562acaec26d22d5656e33185bb30d15f2620397c8b2b320dcb7e90a52351627e4be82a3313d55a62b39568a86b04bc230595789ae655aa5cc97f204a52e2730c979204a398402584e9262250d2cabd2f325ce409401f9334b2ab3dd4a1859538aa214ec79759518bf65902ca7c5fb1ead58be4bb804b2c5d50062629400b29b13149eb594b8bea18b2ca4c7df26a5651e2a8853931793a5e1fe804125a959eec6b967a9d433a8474b8e84b28b4b64811588592f206b4c42594384da45a2ca0c2652d6964fe4bf8343266564f6262903b097d43ee12f90fab2770d6cbae5939880e0f92ad6c25f2b5964dea6d93beb26b14e48ac826d116211b2a27c12b289d64ce86088f11f3564c634f897aa7eb25fc29c93f4a81f25fc047940eb25f0504afc505d998e5666ba1959919a95806b00905cb25b132c0d49222b07336949469838b25700ec8d7592984c6439aa26c56528995e7e265919d02665e7ac93c97925ce3a12c92d0772c0d47ce8f9897eb24725dc4258f90b2430d1c812839cb23f54447a890052eeb098cbba52078c0245bac0bc42b26ca11a29a8d3510e3618045119816a6c74d8c80a92071ead5226a44897cb23b) (q (ReplayFast.packedGroup 6 0x4c22d20c0432445673e26599ceb47f3444a845577a282460c4be542993021f74a1458a79ef6548cb5752458c3e1c4492259b99fd266e45c85873842a61cab59d2bf2d66548eb228cc6a75b3de42ab93ac9d033a0499f5829814e0d24c144ebba83a0baab77c0a10aae088c10450e192fe1f6487053ad843e129c9d65461808648a2a99c31b04d20baa7dac56106b60e5acb7c97d1c8238fc9c2996eabab085487295d4b21b25dc083990cab4f131c099963108c221dc2a8952a9cc74b647aa8e6324454796b99839d027639aaa11c0a926922774a1156b1ad6225eacd9d0c111e63a4c8cb57bba83a576cbdd5529a1d2556ab58c69f06b60d0c4bf96b1048e54a40e689812cbe0d7c99686d906ba0d6402a8413054659d47a897b302820e1c9818215313e3fec7e9875d063253349f4552986b62604438834312fe54a44bd965f320a159cbd981631f5d54a64bd96ff2a520f541ad898110e264144a4835f33660d0c4bf91c312565ecc7d791e52b4e02a4b99813b00aa104c0818fb50aa24414a99861f01aa19a40219229047a04cca308f552dde3aec26b8460adff0d6c4c08871068625fc1ac91ab12f6597cc8285672f6554a61ad898110e20d0c4bf835f06ba0154209897b2cbe54a4c8291c30ace15440548fb52f66040c9c28faf2b4e187c33496ff01aa010c31992291eea08f4a918133314d54ce1a1897f06b60d7ca9956b192f60d0c4bf835b028e091c2b2965f01525ccab66c87708565b327f4cfe921925ac4abb9250a0571a9c4bd50cba19640aad1ed2d128556716ce28978b4774b44a155a3989ae488ace8d9d125b168de968942ab46b07fc100904aa9134b44a1555a384de23c4aad86a71fa658ec4bc875d25b24854b8699f108b6114cad1588392ee103c4bb897d12f2620ca445a338d3e25ead18cf7f2a0a5e32d17d7e9214e5732d15c977163e68aad16d04d2a5568aea129254b4534e8c864578d9fb65e32d13c4071c8e09d47d55a25814e4e12d11c40705465dbad10d16520ea4732d0fd3a32f956156c2a9732a90325dc1239480b31725f4151998aaac71534ab15a1d835a06a4be45a1b924e67c4a4f5575a5b255d4d0cd2d907520ebcaae5a17997a25f489895cb2fce5c9a901c97f1276480a934d2ef24d1484e4c0855d21196176c2e832b21b56176c2e9212b42b3bb4a215a13a4a25f2ad08c97922ce408c09e804b2049426e4c59585213566de4bf834328624ccc73f8f54a8cf11a44f58464ac37586c74e9466a9df2fcc8538bfb2c593f7e7ef90c92d6255dc9aa51a1a4a65e1c5c891a129dd499e93399b6b417492c776926d2886682acb8d97112f144fed03913ead67338cb59536999c64da2b57cce32d5d49ce6709368a6bf4d7c9395a0fa6be3332a2cd45924e53fb6a2c8ccc9fef304c7fb4f8b9f162fb2931cf8b24c54a269448bea9ddb4a245f6524ba512498ab1bd63724953fceb1b8ff2a4a758dc5f44fe99fd2494a92fcfe924bd3f7e7ef92529fe346ac7f8520f9dfe4db49074ee79dce3bb2c5bd8b712fd3a7e71f8e9e9fb33f647f65a0d93a625f47d6814327094bd671f92f4b09338fcc2458138ac2604aca6c4293299647e816991ea8273f64a0959f58ac267d2d02c6a312f55dce4399772a3b723cc8ed5193882e464ab82d70512fd3e367c68976b39b67344bc564f89e6593ac44d8891301513e0e3944eaeeb0a84bba560190e2527a81ac543206952ee49b94baa39f0d6c8e757e59dee5f929dec42b27795976b2e8980a8eb51d44c0523582c248d291cc7d5247143ae06590eaad2b1a7c4bd5699ad3225dac02cef3300955be1ae956ea2a345b47c180f522a15b763ec96dcb3a738ecce9541b838e506ac78c87731e164763bb991c9de33bc4b4a58bf9de662faa1ec7d1287968267ad90aeb4032e947c59143340230747d193f734125804d0259b7a4da66dad05d3f71f4566decdb8fa2b4132fb4a215a079fbe497ad02cbed17d245da744cbf3214e3a22d01d2893403498c5f6926cb3ff4134a14547590e251d2cfed2e52eb165d61a29974b3f725ecbe0c7272f8167e64bf834f25ad51362a8853b31755f5ebeb81bb037a5642ab3d567289967de4319972b3eb159ca9e59f3aaba05da96dc23d25b5611e4bb809f308e4702cf8c7d90fae3f4c4bd59ef82c2050482556f18d4625e2acbc40707d2565c271818d2de14bd696f92f4b3db5d0c7de942f31625f9aa6cd61729b15df6bbe945b91e25db291ac143246948f691e945ab3d732f4663963ca1d70d4487556c192ee103cb6059e9a232591a975c47b25d55dce3be9492aa8f4394ba298fca3b73e7c860897923b62754aa3580792f23e0c7c09806aff30a8cbfc4e579ec6563abcbd79712f960ae4bf826d069e614acb0c24b08366582a2dd18128b54d2e28a851b07b95b064bb80551eed53ce3578f52ae035c0430f8976ae033e1cb80861f29e650144be54f38d4e25e28c9c24b0ab215ec8c953bfb3c25412a56d4ad12fd5c064389701277e25fca79875d0fae527ca6684d72d821454b5d54f38c423f4a9dfc6af28aa0d1c7c3840b22c2145447893bf055258eca79875d0d4e25e4b3a934b1ea20294c15534b90e24d2a9dfcf8732315b961589918a6974c849a596e4a95b0e84a564ebd9d7a4efab80c6a712f25c044be88f110e21584a7998130396) (ReplayFast.packedGroup 6 0x6854a1287210e5e0d0c8488cfd1a765bf40b386af234a3074d0092c127ee4d7c844887111e269dc0b391a512fe1c4c29c94ad2c823dd4a235a779bce6324688927d2a1e69dc99b9a21106a1f0c7b583a7262a4694d3198f7334a425c8fd95af035a55f4c765315a62a101c3d6960f0612601cc0d916311354c56ad587131f9e1d747e985f50f3a18daad9c981039658d28b1c5672f9169de6888b1f12fe424467e8d3b174a40a4c218d9d16166544bf3908f19664a2cb598d1d1a665484a608da51b6a5bcc6d88da11b225414d3b99e0a95b25fc29c834307e25ab4a5693f525fe5e2c01e902301ba033c06b8237284e458c86895b29dbb25f413d82b5073a39acc4e54bf92ee102c1a180a9273267dca5f907f1dba649ac75c97701524694b1798eab0c361848d54e79a2da3e0c35d9a0cb07f25dc0549481028e1594c1f8e792629650621b9940b41b25dc205974f341a65bcadf59218dd6604c44d577d8a7225dc2058fdd015252042b0843704ca5df4b1799211d6e59fa769c1672e0225fc29c897708160d0c7c187132c8263747ba8fd31ebe3f744a4940b1f02601c8258ed325ce06ac0d691f127c209bc13583e707de60147aa8ee3308d3f764bb840b2d1646ac9cc5a4fab5a59fac77c97f0a721574c77909712ee102c4bf834325b24b9c0d681a9013e414ca80947b2382693c7c38e7f1f4a63748f88fdd0fba5332793d16d1f0625dc205974f246e25fcb44942b2bd20b3415483431e4e0fb435d99312b7e04a4cc296572596078ca1855e9a46e25fc1a186bb174a498c7c1916d19520fb4af4864f0c7a1c9c58f8bf3340e2eb4d148f8b342a49b493891872d2a2e449d193552f0e2fec9b3897f07da0d0c7c193faa6cf379cc87936712fe3e0cd318167234a425c97381ad2b5e62ac7aa5367a6ce059c8d2536792fe555c4be8d11174a2e443938bf3197a0fb46548343212233f469d936712fe0d0cbc8871332a94d9e6de8c1d25824fdc9af8cb121125acc663927d1a3a34cca908f7f26ce5414cf09743327656628c3c6bb174a57a43278b1f340e2eb4d148727342a2fcc91b897f2aae25f42e4863d197a34ec7c1916d1b165a548c3897f07da0d0c9fd51879bce509458f8ba5340e2eb4d148b9123e62fec9d192631f1649b4654927112fe0fb41a19791212233f43898c1d25824fdc0b386af26be32c48d298c921125acc66399551a2249fc6de8d1d2a1e34cca9094c1230e3644a8299e12e864174c9dd5cf274a5e4a9fdc16733cb25fcd3492e7234a409401f9a38abd348dc4bf916d0d760d0c4bb83ed2bd25a241548f8308165d3ca1597910e2609b4c9895132b7e661426b8129259640948b59a6927c215444c0953d0c6a6094a808f54a46f1c4c3009237144a18f4cf2883733065904748804309ae4feacf2d2370c92679491b87270c7a28943008f830e2664ec31898d725a6072cb1a59e5930243bcb8587d71fa54b4e9e5856106b624ac4389a6125a667940e5869f25ba135c09981dd1d32059c9654e999d324ff4053942b22f564ee1ad92d132764b4c71d90e2a7e767c49f95237a2da3e0c91b897708165d3cb9893992a720334357993b34e948de8b68f8312ee48dcb7f897708165d3c4c0835b22c20334c9d56ff92ee102c35d8f830e2645b4495887134c25cc49cc94812dfe5c64c12951302ce48a48d2967eaa0325dc04f95012381544e7839512a46f3e1c31186212d7648dc9c05a77aaae67aab59da0f2d654efe2fa8636b30720dccc1597b9b5a36bcbc0908f117665ea960cc1d34b561be6f38cfd12fe341468f986f30e254846c58f7f2f1a4b049df573f80825e2c19b973eb2ab1314156897f07da3a5c13698db32aa59ead3ac98128725c2acc2c1a933094906cdb9240ad130d0cb445a73a3566462a61d28b298569c63ec970ab4df55a41cb51f3a4a647cc58559678dde1bacc099592b01302a42b09808b41b25f4d0699669f7f3c447879982ae6f19bcca855139e1e544acd1c0d133453d3699b88d31136228446f8f4cab7710e4add4fc19f825cdc7df5a6d9e1e18d2a5bc98110c66222b9fc97f01ba5cfc8325783af064ab2d1ad1a5346a52dc7aa962f2c815cfeb9f82411ef169ae4bb809f021610148e05013a02612fad34c97f04da14e48f652e18f124b82a89d5131f7d475e4be82830826475a831c16520c5699e4bf826d0a72485ad32c53f316d698e246848f3389466ea1598b8a3733f4c38391b8a107420c4c04fa7a182556c7d34e8792ee02749f88e8723354ff62b390dd222966fecdf8980a6573d4499593fca8d71caca355a1b90c6686ad30d9f112313b265f990a71d91697e8c192bea987530ca065a5d97f6696e85395ccb4b3543ca909838b4af2f7cd17573192ee102cb985a5584da0bc2d29ccb3197e5eac6638d0526d2347c94192871a6634d48bf8d111a31694676082f0b49f40941a1839cb1bb1c4cc6e5a4d835a01348ec4fed99623fb2cc1c7133305486629c9218a9a708e409984c702ca534ad25cffb2dde5072d24d2512f96587465e897d2e4e53ecb36582b92fe14e41f6982aa267029489953d392fa41c4478924527a65ddacf6cca917e62e449d197e733da3f64d23ccb31fc96916cf896d8abe307249194ed7837a3b5aad0c4e72b415c46b8895f0adb720dcb6d5449898e5122d21c1650996))) (q (ReplayFast.packedGroup 6 0x408c06f80d7019e476417983e2a00b158405099ad03aa4012a61d5872fd968e696c9a38b49f4afc68e92832a1e693c72396e72985693e8d28239273d530eac794c2b0334bbcc0c51b99c86392c78f4e79a4c648dc35d8f8322da39e44c0835b237225fc29c8709349e0f2c99989770186059c2059481234a547cb3f91ab31ba3d7c7e95a4fa2da3e0c4bb840b273146e691b92631cf226041ad86bb22da3e0c4bb840b2e9e20dc3848f0b0d5e059c8dc80cd01860f64a8891a9349e66a4c7551b99f0625dc2059398ab3b32fc65997ab314e331c9b48d1d25065674d2c5a4f86b625dc2058fdd29024694d27573d8e125cf48dc577db4c6425c2ae9a19073539e635d92631b1648dc69d8f8322da21c4829897f06861c2478586af02ce39e46ce977d1d9e177495094f922da1aec91b926320a65df44be897f12ee6504d19951f235553e66f398c929f20f2c8d88f8b129251d4c83933324824b64860904b1f02226c9e192bb1f8d3e2e7c591a52b9d53e64bb840b1f064e628d8c9770816392404f91b1238168ce4bb840b1f064e62bbece791b3a1aec931923702ce1abc785870922da414c6c58d3b1f061c4c8ba977d1bce63247c59475346653e41e588711292641c829897f06864ccc478897708163e0ca4086eb234a59fc95d98dd1fa568ce8b68f8312ee102c9cc524192fe0d0c9998977081644ec74992411ea93e2e6888ba51642681c5d69a291f1668cc9d18b9126aa5e1c8bb8c1d27ee68044bf909119fa21c44bb840b17e65cc40549399290246945fd8b0b07965cdc960935f211249f4a8799b71b7a46c4ab9928b281a36d46d294c12a4234cc68e96b3257e32cc9e497e7197a09b49d89158a363390c73f9430b36f25fc1a1840b096615e42be913b204666dcab491b0aefb23c493187751cf248dc8b686bb20a621c44bb857f0a32143cbbe894932415df64bf89771f06463cb98977d1da539e6931923702ce1abc785916d0d76414c4bf834310e225dc2058f831cf263dc84b84d7208606b49739917307e63bccff505392ee102c7c194a1106e5cc49cc95390e121abc0b383d7235263acd3a591792ee030cc8b80d31f0967fe84b81a9035a25dccff905327de4b64872998d2ad2623a931d2370d762e949318f8322da32a4ca3872f0c9e1c8451294250c7a1c9c58f8bf3340e2eb4d148f8b342a49b4938931112fa32fc8c182a324ee59f4ca38727262225f4203916d05465e9491b86bb1f0621c4b4a84d71e4e135c438892b294204cccb9987b0d5e059cc6591a525960d6c28c95549e4f25fc793826d2ab23c2c357816731924562b3ec9811bd20d6c2bf8c1d326236f426b93f7172257b49d195b32a3e4d547bd8d9d2f0e2fec9608cb12ec2331c9b4967d12fe60ac1f68e75344559f61518ca91b1634ecb3e826304da54dc67d8b0b23525f9c41988391fca3ef49279402a6231aec5d299470c9e2c7cd038bad345232a43939a1517e6192431e92371a763e0c8b685c92622651c2e485c70d762e94931864f163e681c5d69a291f1649b46548727342a49c45f986490c7a50945128d8b246e34ec7c1871322da135c8f9887109ae43bc09986af1fa650e4c65875d299a14542858462a3e725fc67e909106860fb41369695172247cc5fd86af02ce307496091a527ee4d7c658995521125acc6de927f2a1e67940a398f71f4211e4b1859e59b3a67946f398c91a223474699952129825e346d2950525226784a068db51b5a36bc89688bf035a00fccf690232c8e2c2c770973ea62326046f4835b0aee15ec60e993109ae4fdc5c893a302ce4d548d2978717f64b046589a0f26222e949319a07175a68a47c5926d19521c9cd0a927127ee5164c53871302ce547c9d18b9109ae1abc2bf8dbd0ac215ec2bb835b17e6509451287210e5e362c7c1860128a246940a39a63212e63dc7d081af035606b423c963104de09a4a1b92d92b5e5cb48039772a8a33674a448b0b2352635cbf393cb106620e47f28fbd249e4da4a018cfb25aa1f943f59a39079e50ac8dc9773035e06aca28531192fe0fb4136853934d245ac988803f244551460539450a913547ca44915325ee568cd0492e4ab47098c134951f268a4bdc97292ef1eb64dd487495a2acfb454cb3e515992fe4694be4956922d53c9e28a982ab28f45b47c1897708165d3cca3898106b6135cb3a95111e4e45641f6826d0a7204a4cc9942b31aa60acb3e950121f13c9e35d9237328e26048b68f830d3e25dcb3a95130e2625fc384816712ee102cba7951106b65cc49cc94812a3e469491483d9349e3d427d4c97721ca04447d4594792ee102c91b86bb1f0645b405493990e12135c1eb83d902ce4694b7f887112fe09b4aac902522d655a4ca38396a46f48dc4bf83431e4e41a2ad9c14709de6712793cf272b6624a4cfb95e90c7a289491b897f06861aec7c1916d20c645b47c186bb246e25fcaf48f27144a18f434f95b310ce1dd40b391a53112059c4bf87130a7252b4b208f75288d6226b2e98892e8224f4c2198dd1fa63cb4aab93d2a0c725f40b38f0b0d5e51e48d29a1d2f92418cc81964b220245c4c6e55b3a46e25fc1a195b312fa101caa155b3ab663c9c2e485c72bd21dd43938bf30d762e943278b1f22da3e0c91b897f144a18f4326869f17224d54d038bad34524e8cbc38bfb1b16) (q (ReplayFast.packedGroup 6 0xfd48d45825ab66425cc12897ca3231c4cbad8a250c7a48dc34f8601337a1aec3938f8322da059c8d283cf078652fccdb84d7232166de26b9222b37b0104c6b54bf9c86392c78f5825835a1584c129a1925b209e41cd9053adea5cb2c12ce4b1e3d5d6e93192370d763e0c8b6897708165d6c4c0965d321e24a4433835f239a159cc23982520a625fc05493992902059c1e583d9297e4694cde99b7229a25f2c12c977081645b491b92632eb6643c7c1965d06be26044338929239a159cc23974f0d766094054939929020e5c38480cd07960f64b7f897f25b2059c82591a5028239accb28f50aeb725dc2059263246e1aec7c1916d06b615fc2bd86af02ce5d6cc86974112fa40f42fa91012bce4304c428e9320464f9c1e5947b33154f9e4bf90251eea47bc9f395a52fbe69aa81ed16d1f061aec931835b02ce5d6c91b857f321a5d0481e8edd0e521c7c7858ecf0bba4a8c9509a0d10c21c2438996412a0206a4749904b21823e048808ef72772575c45189490dda630aa80cf8312ee102c384871302ce5d0481e96412a021ca4d0688611c8e4f2c1e583c929763e148df90d9022666ccb438f5522023d9c77b935d10123f1a723cf8312ee102c38487132e8240f4b20950112fa391c0d682a31d71391e7c1897708161c2438981672e8240f4b20950112fa0a8c75c8e47346969aed358f54a77322a445590d9277252eac61d8c326b93ae64be897f1eaa409413a8f471d72627281ec97d12fe25dc20580c3054640f276ec35b12ee102c7ee80a9290215848d28edcb21b5d6c4bf835b07da64347ba9a66b21b45b47c186bb06b61a7c0b3975b321a47944bf83ed12ee59d4a89926310c21abc7858709246e15fc205974f0e2618d43168f112a023cfc7e185d90bba4a7494b92a30f0a63147a488d931564b6484b902320963e04b2a886111e2234c3d2877d21d265f4a9793bb27f2630ab2ad0c111a659547af8f2b1e6614fc7a8977b31d2527c745902eb21b25fc1f6897708165d3c061990d207a3e14a3d942b01a666148f451e58d3e059c3849263246e3e0c389916d1fba3d7c7e985f523c95d6e34f81670d5e3c2c38492370afe45b47c192630d761c4c30091e52eb6498c38992370e121a7c0b38601127645b47c186bb0aee15ec78591e51e0a1ca438f88610afe0d6c4bb840b11e25d04d0395132efa23c44bb840b2e9e668c061804107c60ac4a1588610d3e234c26e92c8aefb528c31a883310723c44a8090d92efa5a1cb7097630f4a3d5c9a188d323322634bb29210aeb75d6ccd4835b12ee102cb9898eb2c815d6e35d8ecf253a1e148b68f83341a25f4394871f10c218044bb840b0e26544caff82a3294618d4bd288331072540486c92d92046412c8608f812d0e5d6c4698f2b2ca9662e4be976d21826214749998b1ea947962bf835b12ee102c35d8f8322da3f74b9880a9273252042b091a507960f6476e97412a2618d4b3f825d04e64794baf5a078d5e5be473cd0072df5498e91b8d3b0d762e947c1871322da362c9318e790e5e193c3908a25284a18f4393864d163e2fccd038bad34526854d19897f19fa424497f8de71e161a7c3578c1d34022e449fb93a302ce46949aa978717f64b049af90893192344493e950f274a25fc8488cfd340e1c9c5d28bad3452685460e93f70d3e68045c8935517e64e8cbc38bfb25824d7c8448d1124fa543c4c088711f06059cb7e8de7284a2894390872f0e261dd4478984316166374ca897e71fa665ec659875d2d663474699952129824a348148dbd26725034d108db50f863694bbb8fcea74b25f465f95b3344e4f246ce9a5f1a3a34cca9094c11b4a4a449d28b0b32a25f9ccbd97ab1b6a67849d753a5880e25fc1a183f1274a3d5401e94f8aeef56cc6ce502991e21dd44388f83234a40a425998072046226c0d68567127a5f24bbb584393021dd443896fd12fe0d0cc219339344220d43e18f6b074e024ca1352ffb46625fc73c86bb0c7a289493192371f061c4c8b685770af614e434f8167234a4fd4b208f75288d4fd64bf83f112fe14e41a1933327ea4bfcbc5803d2046035c06e823721a23de4a135a339cf218f4512926333063c1cd19916d0d7648dc9318e790c7a19243278b1f340e1c9c5d28bad3452685451299831e0e180441b8e9117224d545f993a32f0e2fec02191a91b163e0c1ad857f0aee15ec2b0951f1b7a1abc0b38c1d34024b048d293f726be40148b68f830d7639e439392630c7a289430088371d220d6c91b857b02ce10041e791a925ee34ec324864f163e681c5d28bad34526854cc18f0717224d545f993a32f0e2fec203897d2e7a67c46c5857f1b7a307496093f7197a4f24357900722ea68049af8f7b2372693c2159097035e06ac96c8e652b5a6062d27cd9d1a2237a48d28043349e33ec29c9a391c8e09acb905005a00a3e0c5128601106e3a443938167234a1abc2b0835b3306010c8d4973d33e2401c6f4939f1c86392c78f539fa73e33ec29c9a391c8e3ac4b90539f86b65df46ce8d1122ea547c2b08d3b21124e7c72396e72206563c93e80a72a1e4a2ca068db51b4a5304a908d331a3a4afc9e48cbd2e8e4e14c4d9536a73f45d48d292d91eaa4e7c81180d723b20bfc65e93c9349d40164be937129864014a7c9571344a440ad19c6af34e953e696c8f55273e) (ReplayFast.packedGroup 6 0x307469d8ca91b3a1ad434f8ba51722450cd0093a328ba685493b93f7211257b493e92bf1a3a34cca908f7f2f1a54146978d191a0a5d84d2e935524a22c7caff8b0ab4bb2fccd2e56bbad761c4c99a96ff24121b24b1a54718ec223c44528f251f6d51d69d197869e0f3c1c78759e9b3d2188436393350e264822cf4d9e907da51d4cf497db12ee4cd47e98f7d1f0e59d42058f5f22da3ddaa3ac98128ea5d349f9835f0aa251c413691ed0d3e059c0f199569eef547c7bb8f50b3d345b4cf48f870c3e25dc1239396b3d34cd438999e9266a1c4caec88f12dfe414c9048f0b0d3e1abc7e986c9215e43a426b8fb50e26059c26b857f11a61d747af86b50af615dc8b6888f110a5884a8f9215114a5d2440589772b6e3f3c88b83d9305250aa7dac6b5340232a460e8b9128ba450c776944327ee51640b393a31bd21d747af8ba51e165bfc4788bf31a7636748b696212e9225dc58f8a1d26aa5e1c5fd92c11962683cc538fb50b8e68046548c1d172251748a18eed28864fdca2c8ba5163e4d545f993a32f0e2fec9608cb1341e629c4bb951f2dfe362c0b38de91ebe15fc6de8577069e34ec6ce9357211e60ac1a783ed05464fa4d11582b997a331cc159a3d28565e4c82e936930e250fc1ec9233010a572ac15c3ed30563a5c96a860124c6010c3f590469f6b32a4658951f04da362c60e8b9128ba450c776944327ee15fc6de857b0aee15841a783ed2b6e32f47e78cc7222e0f641e7942b2466029c99f8fb506d60e7cb28995731ea3a9484c58f599fa56e4b5995cf31e9414e3899335069e48243649068b3d326043649208a22f09b429c83ed25da61a488b975f1ea21984a988e49010a5832adbc2a3080e56daba4d51f04da15841a783ed22da102c123918f2e9246ac9cc91e72ade688c31f8f751f9e66f4cf456ff839a4822a1fcd051a0e33f4b9387d12c3a4ed4a1f55d9869e2fcc1f68d3b19524cd4389897d197e0a8c8c18c1d2412073436486c51bd2688c84895d92aae36f42bb8f0b0d6a1a7c7e98ba5172268048a18f5f2746059ca2e92771dda510c9fb95ed1ef64cf44bb8b1f284a4d54bc38bfb34b65d84939927f27d24e8c5c8897d05462fcc6ce8d111a3a452ca908f7f2f1a5414a84953b2fce3a5c585533dad164b3a9f4c53904da135c97698a52a3e5884baf8f511cea0c7c738900727d24cf41bd4fc184da5d7aadbc5612c5665c4d0e8243216a0c2427195b69e1f3c3c7e054bf9cce25fa9bfc2471db15baeb758f54b36f4b9c8129023060e58aac24c3471c8210dcc245705af0e53bac4ac2b90afe6252a63cbfb34b54cd63839236b25f25dcc978f28afff25fc3cd83ed04da5ffc316579d818e647ab60c97723565b047a855a9a1d6603ace8c97f07da6742a8cc97f04da0fb4d3395b905464b843cd8f751ff65464316502992fe14e426b826d07da69a4adc82a31d3a3fecb0d803f05e1632635798c8a0931e74a515583ae864da2d31da632b05620e4be82b93105597620797f89cdf0aa497c53cda79a4b3a733c3ed04da56e4d3494ddaab25374baf582b87da2814d349a672b7209b426b982b31725d7c73385130a1a544475f8e6f2ca23d52c34c34f07da09b429c8e9730d24b529dfc95320f21d7c45299911f02476aadcc26d0a7256e2c87d3c934bd3a4665896b2a3231abcb96552991e254a2badd2a52401498e3e89772b3a325fc136853934d256e4ce85a5daf0e6972d36d7872fd13c467889a6ca46f1aec8b6923724c65d6c31e919102ce3a444bf990f24c648dcbad919102ce3a4435d8f8322da469431e8a250afe15ecba0897d10c225fc1a183ed05464efc860965d3265643e4c0990f296e159c49e96fd06862894390872f1f06412443090c109664efa824d9c520460504d0e92e712fa23c4ba08775209212ec25c90292b523e94c6c80a725f20f4cbce565da04639b6167831d1cd94efe389976d22024b843c393be9d235d6c51291910c7a660c0218f070c0220dc74892630e26590491b86bb1f0645b4b2e835b234a24eccfa88370c0215fc2bb857b2e821abc4be94c3080e4cd4d0e81ad298e5c12b2ec8610d5e632aa63d4c7319d4cd699a80df019e0a8c1f1519182ce1aecbad916d24c6289431e91912cba0d7c32499b712fe5a541f6937f25ce09b47a3537f9f0646944bf83ed144a1c4c26b98251eea50c4a23845f25956096cde9222b36f2604b2e91230fae3f4a8c8d75b0e4e3e0c8c899b712fe0fb41ad982531564b62cdbc6bb2eb61c4c8c8897f07da498c7c1916d02ce0d6c31e8a25212e408c8258f81336e4304430869f02ce171c9bf8713337a135c91159b7b36e3dd4d3359b792fa0a8c1f699bd25a94dfe2fd85f5261a4dfc7e958259c86392c78f5191aeb61c9c7c1916d232260948b68f830d76498cbad872706b648dc2bb857b0e263c2c357869f02ce4644512863d0c0266f48d2856111e266dca5f9a1925b26364b7f82b10792135c82982a31f9e3ac4cf356ff8e261804cde914d0796135c8bd582592fa0a8cbd29825035a3c7ac12d75b144a18f41ad897d054645348b697a51f061aec9318727246e15dc2bd87131e161abc34f8167304a1804cde8861234a1c8439790232096488c8608f81028213748ea96ff1c863c7ab7fd89f1eaa3e9413d8f6111424d14986907910664c5a8a6c3e320b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc203835b2d5a579a999d51f346d54661e98396abcf593cb11d8cf285a6862a9ad4392a69584eb09918cb38f54b4ce3539992ee102c8b686c9246e1c4cb3c9398b25f135ca3392cb21c950566048219180d4a0e7268e4b2b9d660e77d8efd2aed62b67218e452b9d579695f98011d214dd64c08949296d68fed1f9504a88725fc67e90912c2567160fc81fb33893c2e58f97e6b2134d14c845a5989ce10ecce74fbf8f521ec44695397a8ea2feab49c8f12d25577e0559698b39f0594ce759dbb3b625f2cf4d9e922da187c7c397a4b3d34cd438999e913021b2490459e9abc267a4aef9175272e20dc7df8d9d266a1c4c8b68dbd2e8223c43ba8d8b2d765bfcd2c869f0d5e2e449d1816728ba281460e92092ce63c2c35a86c90d8e577485797ed174a450cd008de91ebe1d744698d111dda510c7ee8d3b27ee4dd4af28cbd1f9e49dc3c798ad330657b4330863f1ef6423c58f935534ba32c4663974325054dd697094a2b4b31c4c99a96ff2c6a1b249045283a6d23474941914b34b15aee4c088710d5e3bbcc6555dfa66a1c4caef96bb272e4dd4a0a897d266a577c38999e90d3e059c9cb96ff140a48243578f0b0d8e5774bf68f5f2bc950569cb99e92a725054389933533d21a7c5c8945d16163fa47769397106e46a4a9c897d274636f465f8fbf1b3a5bfc60e92092ce61abc35a86c90d8e5cec5f9944334162e946f490af2fda1d249fb92511a2264bcce19a5d284a4c5ccc0863f27922c7cbf38d3b2b3a362c49d88db261a1b6c44954158d5e69d29bac98134e25c2c3eb8fd2ad7715fcb5d9208abcb158420393712a3e4d14af28f5104ea48cc9ba80dd01b65052aefd3350e265bfc90486c92c694fd635798caa72f45b49cb861f1f0e5e92c38c2ad2d114e5e9cb89810d924cd43899208b29f260433386653441422e1828307319b606c7d559819b5a36bccc0908ea72f45b49cb8f870c3e5e928f1d16d1f021ae48f150dfafd2696a9cbd39712fe4cd438996ff21bd4e5ecf4939722ea33f44bf8d9d266a1c4c8b68dbd2e8223c43ba8d8b319a32f484585770af6307490496731e161ad434f86c90d8e57745d28b91228668046f490af1ebe1d749d1816728ba3bb4a21927711a63f747e793f72112171c3e098ad0f1e1e2caf6994f257e3c047b2908f1a7661c46829743198e32c4d2e935524a22c7c585824727e9422e4bf85390e264cd4b7f908b0d924822bd2c97708164e62c66d39733d21c4c99a877511e24824785869f0d8e42bca7188d302ce6332cc0c8bd117e66029cbc97d272e5e944bf95df0d920734b1155dfabbe5e9436299e90d8e579c36486bf0ac225fc0e6906b10ee1a7c353816712fa1c4c8b6951911a61374c664fdd9fba25daa8cc57b12fa101c4bf85390ac20d1c8609903216a546499983c9312260348e892d9071a5762999c1a9266650c496c8e771d01577ebd285610d9207344bf83472bbd5a367d2997cb29f1c4cca7968caf4b25f4bd28f870c3e5012bd2d3350e264822a8cc561343a42d2c66c97f0a720d3cbff98cd2a315f6e7de8d04b4532eb4d1457ff8f3a5ffa781cf0333015aee36489809efb59d4c6359e9b3d225fc7be93350e265aec363862124113df64c086c910e224acd3891c30fae3f4ab5dd33522da5aec7be97db1f0e25dc205939992ee091c9cc56bb8d5e45b4b5d861f28aa25dc7af8fdcad771c4c99a96bb0d5e5e9460e857f140a67a44bf860119f634ec654916d241266843648f0b0d6a1a7c7e98de9174a2e448a19a011ebe059c26b945d342a4fdca2c908920a667a438993350d6a1a7c0b38f5f1e166684357857b0aee25fc8b682a3080e52242b0900724c609bc7629207216a0c7418d92d92aba0284aec54899a2264bc2e3942533d233ec38993350d6a1a7cd008ca9183a2e44a2e9143342a4fdca2c908902ce4e8c5d292090d9237a47858bf30d5e15fc6de8a0512fe34ec6ce916d2a3e5224585925134ba32c47488d1d2506500c8d5863f2299500e58f97e71fca3ef4682914b1a3254847bf978d2a0a34bc98497c4a0a732f48299a01195230745c8945d228668549fb945921124e8c5d28bf30afe36f42bd8577140a36748b690072dea498c6c5826f29123b145858f11216a49440d581ad035269748968cb11d22331ca0197432b32573ca859793048e5bba829cd11197a2e44a2e9a1527ee4e8c5f98dbd19f625fc6548d9d2a3e5224585925134ba32c47488d1d2506414c4bb8b1f2f26509482e8d0522963464a908f7f2f1a54146979a172a955e964be939722da25f415184072f4a460c65f85610e264cd4b5d8c1d0afe36f42bd8577140a67a44bf860119f64824cd086c91e161ad434f8fd31bd22e945c88f0f228668047af816724ee4224aff8cfb12fa460c6548cbf28ba68549fb95ed257e3d7c8b682a3080e5e944bf917f24fe25f48c18ca9197e5174d0a93f72bda4afc9d18bf30c0234ec6ce951f2a6e2c2c31692512796697499e98a52ec25e4cb768d052e065874699953b2a424accaa59a30abff3444c9795ff1a4a349c9d096b72fae0ed485a84e3260239f493a81411eaa3feca9b803f349a19a431a4fdd848e3f72d0bcd251a4e4e84b738831342d414e2b093f1333e102c054918f048e46ac75a8103335a398aaecc223267d4e5e7c3861f280957fe4be9183197e) (ReplayFast.packedGroup 6 0x6244832562bac5665729ccd6ad226a607c36481670d4e101c761861f31ce49d48459399343a5f24742804d30363e040a3995905fe02ac0548f8d32f24914b7e877510e24ce430f907111e241bc4c690751146502c45c90ff31b965e6be48343080e65e401f84dd349a39543348f88ad5b1a7c89a861f31ce607c35386c902ce21c476196ad2e323a140a083f124ea0d0c9cc8f792ad207f4a0792312bce033cbc54f79a4ea0d0c20397c9009a606c01e995909e6138c17f8309015602a4d26960f0cd2046c7bc8f890482599c72a571987e20d0cd0e81ad035255a4a0795e6a26b3b0c438981f0d9225dc89a94051d020154209824701523e1cb8c95d302ce49d41a199590aae158cab484d724820c24b078fab1cba66dacacd409343a0c248114ec38d3e607c4bf8e810c3e1c4c0b396ad1d8621c4364892b34c21dd499c99589d873b0c38986c9303e3a040b396ad0c3e4c2c3538871125665cc9a1877f2e16101c9f986af2a6a69d405581cb0722440ccd6830b06126512761c4d702661b24985897f2e1621c4495997327e61abc3589a751d8625fab56c6c9303e3a0430f871326161a9c34f816724ea135c099970d035a5ab4b5d55358d5e1ac4a1c9535258e5a82740c6c910e224accb993f312ee0154054907f0d5e1ac47ee9a74b03f5c640b3981eae170d6c1af970a9f4f25fc81298630142678c7aa53438c3e56ac46c8871268624a438986c90c02698485286311066491483a581fa8661c4c4be84d7303e3e9c74082b10eea0d0caac98b904da0fb417782e731aa639cae1897d1d02607c1a182b10eea0fb4c6a84d704da55647d3871310e21b24b72967927de64842a8901f22d2078ccab55c392ee1a9cc0681713226570c1a1897d1c92393409d91a530ae3eec768805f1f9a3f4427d9531067a3ba41cf84012c92486aae1c26d0a9a45aac89c6610bf659ea733c97707da09b417798b92ab20d0c4be853930d2399cadc9a69327e19848d29857073e54c47dd8ed1067a3f4402f5921881602a41a188f132e60e5c81298350dde6484ba64e81a8661c4c4be88f110e24e6436495ab1d02644c838861f2b864ce446f994f31ba3f4c3ae90030f1660caae1d81f12fa644c1a1861f20e23e9c26b94330e2621c49cc826d07da570cbc38551124a247c80f916922d63dd4b018f6531ae4f9482990feaf0f4e64c0f897d3226187c1f695c31f4e50cc4388b9128ba492c5858fe91dda49b49d186a7174a4944bc39177195249c41a194251d023bbc47895ab19fa424426b8713197a1b246de8d1132e65d34a9e8bf32e0a34eca2c95ed211249f472f80a901422c7cac78fd9196257946638f3d1eca06a4097817900863d148c598250bf617d4ae5974330de367491293e0b04b60947a590a49e7b09b42a6916a9cbf0d0cc31983520493d1630f87130eae1d7487f8fd30bea6092c31d86312f9570e136897d09ae23c4aac92cb27660aa4157812920063d443ae8f5b1fa5644e4be88f10d5e56ac7d3981f28661c4c9cc99130686570c2a88f449cbb25dc26b81ad1cba397cb1781791f0e032c066812931ba3d447af8fd29e8b25f43c897ff20061d74a2a55c392fa23c49cc89772b5621c405486c932e61e44ae159139d023e9cc0f93990d9209b4c898551288e45a40f19956b22709b44bb80a9048e25f447886af2b5621c435384d732e6644cba6953d2b86250c49e8f4508164fbc99183ed072e483479e92a910aa215c94d92a5276640947b28ea3240222844428f3b11813a06c0f85391f4e0fb4a2381e31d013e9ec0f897d09ae50cc38988710d924fcc495860132e6644c7d382b10eea1df4aac914d07da187c90392d531ce010c82387e51e3e3cba7d3c8710d9224acd30893d1286607cc899973026625f430093f309ae50cc38986a72b561abc77796bb28725c04c738fa72e723b0cb5d970110e21b244959a610c021c4c478926b348a402c7e981cb2842448a7d3c9770152102c9f892e706d205e47d38e5d31bd607e4be897f303e1df4d38897d12fe607c3be813309ae4b2c8a6861f31ce21c4364892b32e64fcc1ad92071e3d69c6d388fd2a40f187c3ba82b109ae1c4c3648269240e1abc7598ebf21d24bec891514da29a69c47e9514d92ee102c054824710e21b24495997327e60d6c8818f1eb03f21c4364897f1256698449e894332e604cc4be860127e6135ca1987132b565aecb80835b31ce607c8a68eef12fe1abca1c95ab10e24d0cbe988d91066491483a514d9d865ce699c88df27213b0ea8f92cb1e3e09a4ac08ec31d823adc90397390729607e4bf96bb2e02639c1ad86c910e224accb993f312ee02a4205910325963c7ac31d863303d500e06192e2ab87408480190772b855926b07922d04fe09e423f8475014e3d547a881252c9207d48ef5225b11640929f7c3430152102c91692e70aca55e412381470d4e059c84b9167009613b4270847f27de489410d8f790a8e1354136947ea4d302a42b2926904fe667aa44c669020549064bf902331224902d08d2e724123e0c0b39a10b0733674c1c591386a6644a829c757231566862708f789d03059cc0656a18d5e5a8273bccb3198e58f2acfc53b2b3d50c6c0096b8abb3660cb9353998d924e6491b87130c3e48229f7c34308164fbac06c97f04da0d0ccab8f46abcf689c7aa56ad8356)) (q (ReplayFast.packedGroup 6 0x158493a84d71ff63b74d268275331209a4bcc948f10ee58c2acec4071a2256746ce828331ca0aecaf1548f8eea23c4a0186a72dca49d430f88370e261804b208667291e528cb5195d31302593c1ad84070ac24ce4a7188d30f1e1e5488d81cd2e7658d43ae85772bea3a147c0814733d23d343df511b91e2500c33386010c3e1c4cae9898106b65b94203856124121cbc32093352e5e1efc91198d925b268741d8911a9f975f04a01563393020d6cb1999beabeb06b4afa5237a1ca427273dc0a11cf64cfaafada192225500eae989812dca547c794514ba296548c68e565b9a224a0493e8d1d212233ec7485523a4e6548c9b458ed8a7213bc141855d085663b4872965aa6ab2cdc33a8b34b30b0584cc256cf89ae0a8c1f68539328209b4add92ceadcb1a7cb7251a392ee02a420591a2b15325dc20580a9048e62a4b178f872c815b964be95d32dca5b3c15887750efa62e47e98f5b26a95b3ea19897d11e25b3cb7294030c3e09b41f6871309ae57d47ac82af00764bb417887c71f9e1d747e995dd31ba482491b8641204157d660e8b9128ba5b3c4be88f12dca500c3539143342a4fdcd0093a3174a50cc585925134ba4d7c65e93c90c3e509413695d3130214e48488bf30e260d6c26b951f0ac237a46de8d112bea3674cf48fcb2ba62604a8f95f533d236744be8b0b174a187ca12826d21221c4c1ad88f109ae4e8c5c88561197a37a46de8d110c024c8c4c0835b0ac24a64154942b25e20f64c8080a7246667a41b59862a647644cb3d86630cd2423c69d9323163e5f9c6598e77198e629c9b4927d1a3a34cca908f7f2f1a4a2ca82940d2a1236d46d294c11b165d0465497272f4e572a7e5ccfd288e4224c0f8f7524fa34746998fcb1302547c154942b25e20f6472d4fcbacf64c8c58f97e71cee44e47e58f7f2f1a34eca82532392fa4c8c322920cabeb09b44c0835b085664040ea95f4a80709b41f695d3130214e41ad84d72a3e15844bb82470152102c9f89675308a500cc3c8ea328e6515c81291ab2ab258bc7af98dd1fa53a8e05482470ac2463c751812f03aa544423656e5ad9e2fcc4be8b9128ba4e8c60e8cbd2ba637a467d96e50eea1df469d8ca9346e50943538ba5228668047e99a151eb64fdca2c908928662c2c9289a5d303e32c482f95d313020d6c91d505f9b3a4d54b3a8b1f2f26417482f5a3782ce574c4c084d72d9e25dc123856106b602a42059103346d4d564c0835b2a2266fad1bd3091e3d5b9667d96cf17e6574c4c0835b172251749d18c1d197a37a4b7294250d4e2e948a19a01342a4fdcd1b8b1f26aa69749af981f211250cc58597e71cee34ec82f923b1b39417e6888d1d2502452ca908f7f19f6341468c897f12fa36f482f978d1b165414ba08d2f2a9632a4d0b5a3797225174d0a93f70c3e25f44bf860119f61c4cae9898106b623c49d18561197a37a46de82472646102cb3a9a3724d22c2c6ce99e92c5249449068d8b34ba1944322935f303e34ecb7f96412112417c8c799ad1952573cb3556e592fa5b3cae9898106b623c460e85611bd236f44bb8b2101524c8c2059675220649a46ce9a37161634ecb1496e50d4e2e92b72cd8b172251747ef9a1527ee682c1238cfb17e64e8c65e935534ba4d7cc0f908920be39dcbf393b11e3d58a605482470ac22184469888511423e04b99540392ee102c054824706b6158494c82a9231e66b48d59456b46f547c1fa9a3728055b3eae9898106b6135c2b0897d2f8225dc20596cf0a720fb4c22962905621dd4b7294d5292958a60b395d313025b3c29c96292d9e574c4c0897d2f8225dccca967527e25e841b58f0502ce25dc1ad951f1d0e67f494c9233285558a6a2397c112ee4fc40f19956a92b52540659628ad9f574c4c0897d2f8225dcb3a97a12a3e5b3ccb394d502ce3a1acb3d5d31302547cbe089772cea25f4cca897f2d9e5e8478281671d0d53563be97c112ee23c4a8f86af21d253547ad99c732cd3a1e4bb967527e2102c054824706b6135ca8f856133fa45841f18e8721425ab42bd945705b204bc97998572b023a9c7669754ad5b15841ad89770152102c88182472a3e3a1cb029456b3fb59d406599fcad9f25dc05482471302158494c82a923563a1c83d9456b32b25dc1ad951f346e57f2899c0cb226549ae45f84ad293557f61fa95fca0bf344468e92812a1e33ec82f897e9e0b23c443088d311b2235449d8f050d5e180438986bf24d6221436e99d70df25b84b438f570eba5154a6a8f1510666652cb8d77b2441675e4c0835b2a5a5decceb581f997a25f49e495e4a7e702841d294b0aba7059cae998e727e60d0cc0f84070d921abc35386b124ea65c4be3902534ea67d42a89942aba7607c9f99399854600fc19083ed04da135c17858e7848e55acc7358cd880e13bc14198ccb2134dc4ca0951f25de64229f9c97f27e6607c9cc95d30c3e639c34f86af0d6269d4cc481670266135c9658f1e9dbb3fecd268f54b31309d4cc455d392fe4fcc4bb940500aa091c7c395d30d5e1ac40b38edd34e9578e14184ef23a2578cb67539990e21b249cc96ad125665cab56d6ad226a607c38986c902ce1a9c2038ec30c3e639c93a908b068641c443893990ace65cc2b285570ac2158cab48925123e135cb1587752672653c9c898dd1eea502c7c08e85324e) (q (ReplayFast.packedGroup 6 0x58147aa58d38492634aad0c4290aca09e424b95a0ad2b5a54a199848aa1336746889509256254146c88da1276e495c8498fef2f7a3f246d8958d1b5a36bc93592b6b0936124916897f34ea69649fa522dad2a61240b29a75245a1c4cad4861f25d21b248d992091f06505cd2c93f528dd4ba6916861f25d26374c24816534ea139cad486c90e2646cc9048f83266a44f4a0b98cd035a4b9c4be864106862344465969d20423e943e395af29554ba67e9984925d256a47798f9d1df269d4d2c814702ca48b430f84e70d921c4c8d998e73196459ca37c3ed30920ab40b2946f02e26032974d22d34ea1594c2481650c3e56a436487132366639cc2792e9055a6122974c97d245a187cad486c90e26482439792e9309269d49328fd30eba233cb7e88d1119615fc7e787c50f866882a11c247284548b69169a1130920d0c1f69626a45b25fcd3a984934b24fd646786b127e968464bb8343081669d4c2495a909ce1b2438991b3342202a49165a75b4ea25fc60e98a92b521b243899849055a0d0c1f698d523665a2485e92e924125a54c2482ad12fe0d0c1f698d5098a1c4c13699132c2a636c8488d1119fa32a4585925f24962e945d693a91dda49b47f39a1527ee5164844927d17e61cbca128f830d920594cf48d9d1a762e449d1939924a225f465e9a5d19623a4468e8d332a423dfccaa84c512fe0ab4c5a8e66b2ab379ccaa8b1f2f265f9c82e91392a0a3f6c6d29291312623c446892b725625c9c66a936f22821f348b28f6533ea3e9acaacf8312fe0ab4321991932aa03bc8d25689b0920ab4d3a897f12ee5a24ad486c90e260d0c1f698d524123e0c0b291b3098a62a4c6d826d081602a443884b330ae4094d37916ab4eb612435886af2bc269d2c54d695309256a4cf498a90d92187c3899209217a54e44bf83ed0686424467e8c1d1616497cc338ba5175a4ea4d0a93f734163e0c5f99851284a0ab46ce8d3b1a222e449d1925134ba4d7c844927d273225f4c0f8d1d1a6654847bf99eb12fa0fb41a18f83055a190c3289689323259d406580ef2c8215e48ce91a527c23984478814130c240facf5cb1f2fce32cccf591392a0a47dc364861f25d21c4c904872f1e0665ec7ed8da51b6a4a2c4be857f1bce5bcc6d88775118e36846c88d8b296e24f49e994530eba40847e9864131b947de1f288f120ee1dd481f91f720421d743c9999d1fa551d692f8bad27524954a3a94c6a73325fc1369895273249d4c27916b0ace1544a9e55398d926124c28861f0e26180449588372a725c2c9a894a323525a8c89084c50f261e2432092231f3a40840d481ad32e6101caf59112b15325dc2059849055a62a44bf976f2d121c4cad486c92c860d0c1f698d502ca46ccc4199e926ea46bc4388f4ea6eb6124156897f12ee102cbb780cb019a4674c5a93752b8d62a6ad498490c021c4cc54955f270e4532af5c8370c021c4ca5196a31e2a1e64b01936d2bd5613e1a18407309e49d4be3588392ee25f402a89f912ee102cc4194a5079646c27a7c77511e212cc1a189770152102c90491b32276615c357902531b20e5c801903f0ace1f0c7a792a91136229442b8f252eb546bec2487130d9225dc123840b00aa5014ba780cd2cf228b48d391af1d0225faaafc97712fa557c35391a6ab5361244c0835b086266fac4cd8992b51612634f9848aba7660cbe256e592825102c72c28331c96126c2496e52ba626047e5990912fd612635395d313023f2c4bf85612dca61247e5897f2122344467e8c1d172251745858fe9294e5f04d0a93f734164e8c5d2925134ba4d7c844927d17e65b94ae989811f9625fc1a3856127e650945858b911bd2600c0b3897f3282547c69d8ba5212233f49d18dbd1a2260e4ba08cbf2792697c68e8d332a423dfca06842b213a1264c66540d9b3a4a2ca068db51b4a5b3cba097ab2fce2c7cd1180e71e395b3eae08fdab07334ec5d283470ac24fcc84893a31a22362ca8798392a4234cc68e96b319665b3c7855849b4460a8c1f684d7309239d4c5c92ef20d53c0e30f8f011e05600e30f9803330160e66c5983909de606cc7654a79f9625fcae98981068e5b944bb8413294e4b9ca028f8730d6091c02a8f291fba05040b096730e4a412a7e5d5d313025b94203835b1f961584a0197c1039639ea7e5d5d313025b947e5979da6e2547cbce4fcb9f9658ca8bcc3092169452e688914ab06b0fcc2bb83e4ac67500cbe0861f0e265b9415196332ba62604b728167025e06a426b951f0ac205e401d991f014e60d2b19c4d70c02187c3898ffb22de09a47aa803f314a69341fb8669235142b6151958f2ae642b4c524fcb9f965b94ae9898106b6101c2b094032f82072c73d4fcbadca3f2c9b895d32c655e761ad979d22f13f2e0b394030c3e20dc38993170c024d64b2086692d461a9cae9898106b65b9420385611f96218449d88db0ea24c34b94889321fe3d9c96c948308b2114491081cd261649d47428f231eaa07ecd2682f507213f2e60e8b9128ba3f2c5858fe9342a4fdca0186a734024e8c5d2925134ba4d7cae989810c3e20dc38993170c024d64a8f908f29465094a9c8bf31a765b946f48dbd1b165e64123930b163e1b1cb9d97e7215e3d7c6599a0f2b3a23c49705799a806187c38986012c8219a4b5186a72ba626041ad96e5080e) (ReplayFast.packedGroup 6 0x362cbc74f9d895a3e72bc7d65b2a1e344465f8ca92bda36746c58cb12ec25e3c8a58d051b5a36bca908d19117e12b4ae2985c9cb7135c099826d0a9a0fb4ae398b91cb611849138e7323394ea66888d9d1b164ea2c72c4072a5a6392a95c7d32a55396eae398b91cb64672741c97f04da0fb4ae390b7233939fe6c58d112502543c6ce8ca919625d849d4d14b1a0a54849d495fca4974a2492550ed9b5a36bc25491250266073426282a52a8a6294876958f3046613473f8e82aa8b0fa4aa29585309962d68a58f6eb2ab55cc84794db047a5c7ad2ec23d0e2e05eabe5c3212f955c962db87892e4a415ac59d8ad31654e666c591c725665484a8396251b224a3694793b725194ea668c9417ac4a36b46d7928f095a22fc949949b282e416ac6dc3ed216d585608895849caf395cb4e5937826664dac63ce532a75605ec0b846902224392bcecd111a0a452cbce54d99a2233ec4bf8d8b256268fc6c88da1276e49747f790bf229e36c495c94d91b5947ae898966c9d073a0c8f55913b2264aae95598c6b22705ac0b498c6ae1f2474b8753b1a6aa4ec4c4b5689a4ca41fab36cb0b2cd95f2e01f9a54acdb25dc58f966caebb0d6c06680cb2eb968ae5859a2aaadb153409984d704da118425683ed2ee2467c048956ca5fb153497e58b3ae4e2f7c89698b32f9562a68c18f7aae3b5b74b8e55059b3a34446c59504ac4f25ec3538978b42332f44be93f72bda5794a0a95cca10f429cb1650f79a0a68ea74dcd111a0a3464a83985f27425b9c95891312861512626281750076010ca2482ad325243f474d94db03e207ac7aa8f751ece09a487f846123c243dc41b92269edf34446828d191b3a362c7b792b12c4a4a3c949905b217e495c6da93b71b5a36bc6c884ad117e526c8435a21acee0bb2a82d14b1a0a3464a824fcf9cee3412999cd1122964a0499956fd923a6982932c5670ac2443ac06cf812e21459e6ce8d8b17be5484b129897251e62ccc568ec92e4e4ac4c2f8d91276e368492e94c120b636b46d790bf117e453c86998dcb12f36746c596252f8a44b4a838db51b22362c6ce912d312d632e2fb9948b1cf349469388312b515e7668c979cab53344465e897d256e56a49244f9d8426477aa55d0d51b6153a6444909e9e6b4acc77395211e6a45fc93f950729d13cd6688965b2562543cc2f8d911e6953a6a8794e8aa0b543ca909625251e4ccc9498dad1b5e3fbc25688bf217e526ca8255afacee5d7ab4ecdad2ae611349ffc21531013bae6da94c0acdb5094b3657cbaf96429cb0e56859b265a12a78d4f12a164d947754f1b9e3618d279ad6851fb63cd286fda5b21be4ffcb1b5431997a25f4a18966cb19b1984b20513d825650aac6ed2b7257151be58f96b8a82f541485f57b9aa0e617c9d097b9256142de4bf8351216d4636947918cb373497ccdc58979b425306a609896ab1b3444848958caa4f36b4ac784492ab14e1621784ef264a4e14a9352e99eb250e2ac6d27d2b195e767b992872f394a36949928cac4706b40d481af0356588a8cad6251b6a495c93f95072a1e36447ed8da12329444695a95069ed31c8c7b44f6dab223db488855a9a742572a9facdbd24ad69d66da914eaf1f32a4748978ea45b0ccc8ec550d8a7258328bad2732a4645d4a865613aa0e4a3cb0954d7ab9655cca6b585d9b166172ac6d50f2b194cee394933aa197135c865578faec25e3aa2fc4ef28bd412e12381ad009658ec8255093a12268ee93f91c7250e68ea79ad2931e694a36946905ab0bb61749db925730c6424c82d5999a7466662935d86320b55e3e68292811a32543c773978ea27f4e8c89f54d7a5164afca6b578fa5165484bc7537ba00e4deaa6bd76b26ee535c82d558da6ee68eaa6bd4d730c53f2685f8feea127424cbded28f298241846ce5505aa0e495c6c893b6b0933644c2e50c9997a25f493b980128b157f69408d192a1e49b4d1dd28b2a424a4cb128f35a0b636d49465333aa1e5484bced28b2c4a4a4c6da8fef251b495c85f50879a5e421a95cd2b91b653f6e7ed928cad0b3f6c6d354c1a9824a32c2ed4c11b4d3b9e68f8d34a5033474940526d9a3a34d2925d24b24d94a4e6f39292a4bb379c92e50bf9bce42fabb5cde92525569e6f4925cb0c737a485f559787e60a8cacb53bf90d24efaa58d4b130c55826b0495a69c6f38dcbb554c59c6e5312d16da2d13013bae7758ee69d3f390474f58d38ac6634a8d1ce3b2345650eca1897eb3df67bc4bc55b9ab7225faaa8c7292aa151aea358976ab6756cc4bc56dbadb625fa8fed1fd30b9689e7269a26a5eb0d8497a540188525002cc4d98912f939be1a68e6e9daf133c76b5245a48a25eaabfc6a712f558de9299636a4171324905544f885e513acbac2a132e95f9677997e4b21f643cc0f52539fd2494acfcd9f92d2a260443886c92942251cabf92d6b3f367e4b42979d26653c4e7898f351ead4cceb4a9587266664747e9533387ea4ccc26b804105ce09bcb4a958712fa498c7e959a78e4e187ccd3568592ee547cb429a3b2bf944fe89f90c8b083218446a88e911a55816844927eb4ab135cd2a5011828e4042746c2a31d1954ce26b95332c09669e2e38663334d3ec61f6834f1f626104c7d5a4996425054d245083930243ac29f9082b2c315ec2ad9960a43326041a79218ac0b)))) (q (q (ReplayFast.packedGroup 6 0xa8c09984eb02ca67647ae992931a657dc029980f1f5e020c73891612a66581c25c99b4a73336f49cc869f12f54e665c88fe917ce2fecae697611a0a4e64d1d8ec92b1e4944af98ba500aa091cc859503032e0e2c8e8522783e2436c134941708c20fcc98b9226a1732c2c92f8fe9333242e45c8563fb3b2690a7cdc13307da1fb47cd92d4ae4b073441b97252b11505e134941708c161feb13897d12fe0a8c1f697cb0a9a135c099987f2c4e25f485b963f12fe0a8c1f697cb09ae1534099826d08c208ecabd587fb0fe61344bf854d026661fc4be82a307da5f2c26b826d08c2393424f91ed30ba0d4c201840d079a53bc9d5909ab09b3d54c98816725e5426e8fe909aa82f25f41518e4d1c96127c252985d080610344c5557b92fe1534136998922d6511c8b484a7027612840eb839f07064c04abd563f92f654fc4c0527392fa0a8c8c192bf24e633ecbb083ed2b9a4c4cb1f55fd9b164a04a878d192bfa3b9ca909416a16f50144be96270a7604cc26b99d3216e61344bd861f05465654a3181cb2a3e565cc269463039604cc29d91fd2c4e6254bdd5597880e66241ad85612c9e588cacb88373482059c9655a41afb2436c05395892b7e6902acbd597282b39ecbec80a72b7e50547a857bb839656544be82a309ae04cc20399890ac2593cacb8561039614ec78f90db13a24cfc98d97baab2f629496590550322565ac4ad0b712fa589ca02897b0c3e34ecc8e917f230632fc585925f17be4a24c268b911fd23074933927727264fdca3190a717ce2fcc5fd95cd27923deca8f81cb312a36f415199d3274604cc29d94251b3a362c1ad86a7174a494476497ab24e649fca8798cb2b7a6554945976b20b6618c92b8db52c4a54848e38d051a0e33ecb5c9a73163d518e4be9183197e2c2c92f8bdf251261345c88fe9183a499c93b939327ee518c65495ed1ef6589ca0295c512f662546de8be7216e135c9d181330a76662485e97b71a765e3caca82a309ae14ec136955707da62e4a73975f0af6576abc7ccfb2f1e68bc92886a71749576eaed93ceaf6f589ca02853b0266135cae29989217a25ec30f984d2b16518c39390b72f6e5be4b05857b12a6562caca897d0546135c099853b047a08d499786b10d5e3f4c85790070ebe436c37493cf113666447ba88c9292609bc230916f09525072b05d0db2c15518eb13940512f6187cc26958b216e20dc4be95c52b2a135c099853b080e66241ad94632c9e436cb1195890086059c911546392f65be4c8e8fd2a17b25ec30f90bd259a059ca6d9668ab8b25ec30f84d7039a6754cc7816725b700ecc13538fae3e4d6411e938eb09b1a7c4bd50b7ac4e25fc4be8347216e1a7c4bd50b792fe135c29d82a307da42dcca197cb02c600ecb01574fac9a3d52bb4c56133615ede4be840706b6565409982a30a765edcbb4974f0ab26274a0e95db3099633e0e58e431c924424c6758b39ec262ca98bd91d319547f6108984c9f37010cac4593f97e65c9cb36918f2b9d61de4bf83430a9a61dcc9f8f54abef25f415c840709d657dc7cd838d071647f499f538f9eea4e3ac65c61f0d623f4c82b98caaa7f1b44c64c6b13191655641b96271b5a6554224953f262e010c96d51f192fe153404883a5068647c2a02c97d2c4e5014ae289810a7625f4b1389772d62032c06695112b7940deae7950b04526132ac5c4d70266059c9654fdf97be2c847ef57ef9302032c066977b2fdd42de4bf902904da0fb485b9510a9cf022c1b697eaae9b5d14aeb57e997be5fa2a0ac03b2a655fa6bf490869fbf3f7c5f38bfb282a5732ba7c38b0712441aae2d62712fa25dc02a95c5048e25ec151840f2e9e25f44bb840f054621c4b1395c5048e01544a3974d12fe1f4ca2694ef0266539cac58e450642627c85590c134515d3ea029481019a1a7cba790fd04c65ad413d8eaf206e518c735574f89ae04cc4be8977081e0154a4082472e9e66241518871265a670472195030212539c9fe990b0ac615247c09a4b2fa16706cc4897d313e6704731558b89ae04cc4be840f0546091c02a985d0352084c09d90dd2b16477c76a984d23b608ecba288a51f4a550481b84f32839518e353816724e961767aa985d28c553be0e681cb220968a67d2838b26995d364bb95c521d60fb42a6826d128e25f420782a32e9a25ec4388dbd1616497c5ef92891d122fccb138cbf1b16492c3538ba534522f9c5fd94ef24de670c09993a309ae571cb3a869f2f961184a888b9124a230749608ec9279262a4bd58cb32a4634ec72b81cd31e242c43ef8fd29caf4e8c0998ba50a9a25dc12390a712fa01545908d9d197e2f7ca738e5730ba646c84990f50942129c683823b2f0561764be8ffb1eaa3adcc4e574dac4e25f44bb805509d63d74207967533765b02c6ed8dd229d47b68f6897eab8b589c0b3962712ee091cb13897d12f6135cae2965f12fe09b4ba6855102661184c98957f25963a848b555c582ce25dc123897d0d4e25dc20999d30a76135c09980552cea6624ba7993133aa3d4496594e7330a3d52746c40f1d1957664bf98b91d0547b6c71826b23d94e666c5927f2a1e3674d1d93992bb244b2a73d10b29ce4702ce0c27b2b7d46168c299c0af770e3c4be838d070a6274bdd8ffaa30b04c48c29466afa364ccbe8989ca2e745cc4bc578f9952) (q (ReplayFast.packedGroup 6 0x61fe29d84d70266571485e51d7a3ae25da85bce431c8a4a9aa27c161289d43960a384ef0a7610ac0e5855f21ca0854885933ea6fb124c266937c9f2f501497e897e9f5b25f4277805305763eb2872d0e51f2e3d52a02ccbf12fa589c6c58b0b24be2f7c9448d9d280a460c85b898109ae21c44bd8c1d21722f9cc3f939324ce4fdc93b8407244e46b45f990a717f657349e48f7b337a390c7228321007e6934b1f869f25ba670411a81c912fa0a8c82a84e309e636f401f8321349a19a44c0804d326639147218871080e344430f84d7047a08ec914959125c21a7c93e8ca92ab26294bb090ad338232c467d93cb2f3a0d74ce583cb246566f64be9183197e2c2c92f8bdf25123074b1390b7130242e4933927727264fdc151887112f6489c8d690a717ce2fcc5fd95cd27923decc3f8407337a4f642a685430a9233ecc87907d1b7a3abc0e6993132a64b7469d835f007639fc87e82d531425dd2757d627216e2604c3f922712fa21c44bd91ad337a4f642a1854920fa36f48c18cbf1616497c5ef9289183a42e4933927727264fdc8538be717e62fecae693c91ef6153467d990f1d5e589ccde9405216e2604c3f922712fa21c44bd91ad27b2150c2a4907d1cb22e44cc491891eea36f48c18cbf1616497c5ef9289183a42e4933927727264fdc8538be717e62fecae693c91ef634442a68cfb321e4a0430f93a31b1620dc3539359174a5f1492893771d924a1cbd58cb31a764ea2757cd3b1cfd41f6cc4897d080e0a8c26b813309d60594cec98d32d4e538496e941d25b200ec83e989d014206040c2827b315d4f66cde962730fe66244be90b713020a8c438897b244e46b486d9183197e2c2c92f8bdf2512307485c926724ee4e4c9fb90a717ce2fcc5fd95cd27923dec20393a30266362c0f881e9039a07240e3926527b20594cec9272a7b336f4c988b9127b24b7401d8faf21fa3abc755836b313a55e467d82d52be632a4bb08ec91962694ca9d98b4a4e75e7c9ec59bdac4e61fccc4897d216e2604438897b244e46b486d9183197e2c2c92f8bdf2512307485c926724ee4e4c9fb90a717ce2fcc5fd95cd27923dec11d8235337a15340ec8cfb321e49cc6de91b3337a0764b13987f331225f485b898110e225ec91391ad21b608f411d823524e639645c88dbd230632fc585925f17be4a2460e94052172499c93b939327ee429c5f38bf317f657349e48f7b1a22153467d990f2502187c9d18d8b106e1a9cb8f8ba52f8a49449bb8ec9250e5eac6598d3b275146ce69d8e7ea4e7150cb13897d216e2604151887112f6489c8d6840709d6634ca0e907d313a014c13d980f1eb6029c99f8567289a1f5c7e959bd847a25f48c18cbf1616497c5ef9289183a589ca0290b7130242e4933927727264fdc438897b244e46b48538be717e62fecae693c91ef661fccc4861f274650946c599bd1b7a49cc0e699310392071c932816723664c2c5c88ba524ea49447aa97c91d92028467d97ab196641fcd29914b1ea23dbcb3a946ea4e766f46de8235047608f4b13987f331225f485b898110e225ec91391ad21b6460c65f8b0b24be2f7c9448c1d280a42e4933927727264fdc8538be717e62fecae693c91ef6135c09994251b1639645c8927303da3dd430f8981106e5904ac485b725c21e7447788e90d5e50e4b878f7127c949ce65492732ec232c4b2d914b250e477c9ff8cfb1a7639fa8efcca9130221c44bd91ad21b6429c5f98c1d09ae04cc5ef8f5525b204ec99691df048e092425084a7163e5a043538fb304da33ec7b74f7192463dc272cc69f12f566f611a823b047a589ccc4897d216e2604151887112f6489c86d8407280a187c26b84eb02ca6764c699929337a073487e86a724ca4cbc98588cb00a600eca8d8e591c9e5bac83e98071f4a06bca16941d2c722282cded92912fa589c27590b713020a8c438897b244e46b4c69940533b208d411d823d3312436c203861f09ae04cc0f68f75337a07b47ba84eb31a6059411a823b047a101cb2096a30cd264b49118edd035e0284884912eb37b66f40508083267e603c2ab8053283a41f2cdecd8b12fa460c65f8b0b24be2f7c9448c1d2c4e501485b89812172499c93b939327ee0a8c438897b244e46b48538be717e62fecae693c91ef661fc654965b2ec232c48a592871a22396c67d8d051a3267645c8816509d6662430f8f5525b254cc09d99bd31c234ec33195f322cd44be99f8557225d489eb13998912fa501485b898112f6187c15184d7026625fc136854d07da11848f89169288e5f2cc3b92d907460e7c250941f2c2e64c40b394e0ac2f08ec0eb93012c2d507ea0f92cd02ce5382c3fcbdf2c4e501485b898121722f9c60e897b12fa0a8c43884d72306367465f8d8b1616497c925928930fe1f4c8bf91ad17e63a2485393f724de670c9138f611a7658fc6de931719525564bca98a517f657b467d826f279657347bd92bf240a5d8484790f6a44f589c4be90b713020a8c438897b30fe04cc4a387d3289a443c0e691fd09ae5014913897d230632fc60e8b0b24be2f7c9449627216e2604151887112f661fc8d68e8927ee04cca02861f128e443c3e9944d09ae07348fe823b282e436cb928ca92bda54ac7cd8cfb257e34ec925926f33863decc1190a717e645fc9d18d9d1b16101c9cc897d080e) (ReplayFast.packedGroup 6 0x5e1274ace952e9655e2bc2d78511493ede478824710ee04cc3e98761128e3edcc78934d289a3e0428893032dfa08547e986a720965334aa38460b20b21dc3688949235a6414ce9851508725f32741d62712ee4ec4b3a995319522c2c92f8bdf24964a24ce38b911fd24e4c9388d9d10ee135c09994051b1625fc67e8e8331b6153413683431b7a5444ca1846123e230749fb945921123f7c67e995319522c2c92f8bdf24964a24ce38b911fd24e4c9389627026625fc2a68c1d27ee5164844940512ee59d474188f109ae09b423093b131b654446de909112f6367443b93a31642362c4a4957f2f86449c5d291372152394c6588e911fca58f493f8d05238e4a1ca148d111a323dccb12928d1b2234ecae04fdf97e6091c0548fdf1d2252e44a38fb707063ea2a5ccd3b2b1a549ca5c8ead26113ea67c09732a8532524a1496fd1fa5671e34f897aa97325fc2a68daf2b1e12b404894b8a763589c4bd89772b8e25fc9d894232cbe54b44bb840b2cea04cc29d959526425dec8c99467338e46ac7f880a51f5242829d8c9772762102cb13967509ae04ccce7941b1f5e6984881962712ee571c4bf93b110e2673cb3a941b34c230745c894e50152091c67d9953195249940e6932d22fa34ec8518cbd2d6a5b02881d14312ee02a412397330276440cb898f5521fa611c131818b0302118c0ec817aa287059c9845a618d3e25eaa72c9770152506c123967533a65d44bbd932d22f9673e69d99cf1b7a4ec4ae38cfb32a632a4585962712f650144bf89772cbe5c0434f894910e204cc29d94672f8623c489391372afe5d4413486d129ca698448e89232b2a674cb3a84d702ce362c5ef914317ce497c944939327462c845d292552fd2492c60e8fe71722504c9af923d1966683cc538d111d224a047f2963d22964a1c6ce95212c4a4a3cbbd853b026664dcb53932f0e524d1c7659727197a506cb604ecb9a22362c9589a3f2a123b2c2bd8f6d256d673e43889490266589c4bd95c712fe597c4bb869f33a659d4bbd95950da2641426b8165055a673c2bf96a709be13a49e09618a763589c4bb93b12846571c4bd897f2cbe589c4bd93b112ee04cc368894b22ae135c23182632cea4c84bbd90171ea246acbcd90cb048e64429d8d5c712fe1f4cb138977280a25ecb3a84d702661d844a388711f6e51347c0846304c6533487e931f1ea23d6c7e950a39a222c2cb13940517e63f7c6588cc72146341468c8d8b24be2f7c9448fe927264fdc925927128b24224b2d95ed22964a1c8538d9d164225dca90962527624a3c7f08ff322ce587477d9573b3065c9c9589a3f1b224edc6d0925d2982416cab990bf27426372851cb212e8658f4a7d8fe1214545f64bb840b04c609a48d58ff122f9496ec56925b2a15654eca9940512f6589c358861f2c2e20dc3ba84d70266059c438938720e2415c99c96170d624e1c438869f20ae059c7ae8fd30c3e20dc26b81331eb617dc3ec912329fe5aa431d932f24e54ce6ad58fd32672237c852561789ae04cc4bf854d04da11840b3897b0c3e1a7ca23c4d702664b2c4bf826d0a9a650ca23916b25ce0e7c1d199570942507cb0b58db92fe09b4c6d5953a80a589c4bd995312ee39a441b87752cea135c09993870d5e3bbcad5816710e23f4ca2a905728721e7446f88d71eb617dc89190c323c202acc139a5d05ba5facb2f970f221e159c4a1824708164314b998181290139a63ba84d7026625fc2a6826d07da118434f86a72b56059c96596a70f3a1e6c205834330ee650ca2381a925e6129c2508e69073e580c7ba9a5d0476262c1668ee12d1d654eb1389772cea25ec741995334b2597ca115953ac4e25dcb3a8e83106e059426b813312f650149c39953259664a443b8431086610d48ce91ad235643f405192332c4e25dcb3a992910ee3a0c4bd843132a646747ad816509ae04cc9659405270e1f4c4a3901d289a443c3119725042a436c13495472c1148ce2058faf24665f647ba92650dae415ca2a85b70e0a18b2c94d627280a25dcb3a8e83270e25ec7e989772c4e50144bd96751d06059426b813332a64b2c47899290db21884c4c592990e21f4c4a398fd209e51347c09389325212ac25690fd048e5c447f19962b2a71a7c4bd56fd8db21f7c8e450a397be2fcc85390a2a32713b48c950a3b43e5872859d1bb12a61d843ba88f111a651c4b4388df2166428a852c5f729fe4f9485296fca8af187c39396d2a0f73464c4b555191e2213caa851a392ee091c05491a320f6515a7cec13303523e72c4cc9771eba468cc4c8faf0152102c0b28133048e20dc4bd8f5b0fb217dc961980f233a654ca7f95ad21ce4474b178ea92c1e0edc91a936ca03b415c80e5235a5b2697478a5405a80a48d4a6851ff930210ac29d91ff140a487291ad62712fa501491a897d080e589ca02897d12f6475ca27861f0546135c09984ef1f2e07340e491d323a225f417b9385128e455a8e8d1d12b6609f40b3930b25b643f2ad9c97b0d4e56ca8e9c97d09de474c81c827d2d793e5eb13897d054650147cb91d72b3e5c74c4592a7028e456a91ad52d1f5a43f491a98e4a70b25f415184ef23a24e14029934f08c5456e2b2931aae3b25ec4a586d10d625c72acfc97d0546135c099853b08565654acf915b28ce61fc87281cb23fa42dc201840d26c9))) (q (ReplayFast.packedGroup 6 0x2fcc5ef90b917ce2fecae68cb1209e2c2c92f92891d124fdcd07914b2a42362c1568e5b19f6492c93894592112596ca87949709ae1a7c25e93091a22341468c98971df62e4409996a7096612e42bc98d31eba4e8cb3a9041197a55cc76492510d4e2e92d1fcb1f0d4e3eccd1f92b11b224edc6d0925d2982416c89290bf2b226372820cfaf0816091c02a977521fa3fc49969a4b20815416a4b96272dba25ec26b93a30266501489e8d3b32a632a4585925f17be492c9448e8924e2429c5f98d9d1b16307485c93f717ce51645fd95cd1962683cc53869f17225414b13913d2dba25ec34f8b9132a632a4585925f17be492c9448e8924e230749fb9459214e2fcc85c8be717f657346589a0f314e525c9d18d3b1b160ab47ae81653486396c67d904f1a22596ca87903b1efa57cc76493331fca58f477d914b1a0a41ea999d6272dba25ec60e93a317be44f434f8b9116163d74ca9816520763df4af98ec91b1634ec92f92891d124fdc654924b24e251648538bf321722f9c5fd95cd1962683cc53904f2cb6543c1568e5b19f6690ca4b93331b165014ce3913d1a762c2c92f8bdf25125b74744962712f630749fb99531952492c9389459214e2fcc85c8be717f657346589a0f314e413cb2d950f1a220ab472d8cfb0d3e04cc26b81652d4e690cc698f5d1722525c9d188711b3a13ac2038f950866644caf98ec91fca58f48a58d052a423464c4b94d9039a43f40e486a724ca00ec72780532f3e64b4a99951b035e671411d942d22260e4c1e3931ca9b3198c77f8efd163e0ab47ca869f1722307483884d71a762fcca128ca9161653643538fb2a9b3362cb12928f0c3e68fca6c8d911f064edc6d093df2982211c6d68daf2f024494ccb84a911763e3cb0f9228a66732f473b9572aa0b36f43538ba524a23b247f2963d22ea4414688965b2a0a4cccafe8cfb1b5e341caab95d9316732f4c595105826621c43b089470fa651c4882952b2dfa1b5c7e990e90e0e53349da92791f6e3b6283dd52120f555ce6888d9d1b16452c68295211a325894c4b928f2ae540ee26b8e3f04c610cc81d9012a63b0be498e504f9616497c5ef92892dba3a2460e93f7214e2fccb1399c721722f9c5fd95cd32a632a41568e5b19f63a440b298d3280a44f44bd869f1722492c93894591962683cc5394970c3e4e8c0998d3b11e221c46ce94251b16212c3b089470fa645fc827947131fa60bc88296fd289a53bc93f8f8128921b5c874950f1f3a08ec7898b1f2be6101c8768ec91fca58f468291c72a4258947758da11b22541c95986a71f65525eb1396dd12f6671c9d19405227a34ecca98ca91616497c5ef924b25123a2493890a717e636746c599d303960d6caf08561183a42e46de93f717ce51645fd95cd1962683cc53869f1722525c688965b2a1e1a9c5d2950924a2145476495c72ea23f9467d82692c7a34148a58d192a425894c678cbd30263c0477d8f6321a664fcb095813ac4e654cce396dd33a650144bd835b2bc21a7c89e94972a121454ba88269319e362c6ce8d3b1952429c60e8bf317be42e45f38bfb2b9a32c4585925f25123a249fb9a0f27462e4443886a7174a49447648fe52c7a452ca9096252b8e33ec099853b28ce492c9389459314e596ca878d111b7a23c4a129813163e59b49588e9b2b524632c67c2a30ac2547c0e5853b12f6187c26b8133080e633ca0a8e45261200fcc5295bf25ba3b749e583cb014e08f433499cab02715840e595f93026540c7c097cf1141672ece590d6aa135014ce396272dba25ecaf086a7174a362c89e8d3b1616497c5ef92891d1230749fb99531952492c9389459214e2fcc85c8be717f657346589a0f314e1a7ca4b965b2a1e34445c88dbd0ac20d6ca8f81cb33a614ec9d18d9d284a14acbfe8b1f2be63b247f2963d22ea452ca909625251e3ecc6839a3f2a125a7468c918d19f63d8c8489557232a32f4ac798ad24915a766ce8d8b347e54246c88cfb276e3684b4e9662a92f15840e599f109ae04cc47888710ec2251c827947131fa60bc7c0931b292e5604a6698cab1a713a4c69593d84c610ccc9e56dda27a671ca0296272dba21c4478813309ae25eccef861f2cbe562c35886af1fa64b3429d95c52e6a1d74a6d95812e8a5a1ac29c4ab2b0157662a6826d07da1184256854d2c9a5d12b9ad4392e6a3d4a89ed95319522c2c92f8bdf24964a2489e8e8924e2429c5f994052bb223c4438897f04da1534c6d8cfd1b3a671cb13985309ae25ec30f8c1d21724fdc5f3945917f64224ae68e912a4e0ac4756942b2ab604aca238460aa4f614c4bf826d23e221c46de83ed0a9a362caac952722d604c423095471a76563473a934ab0a725fc1a184d730a544f64bf854d338e589cca1897b0c3e04cc973941eb0a725fc1f6826d0a9a636cc29913d22bd5766ca982ad2bb1671eb138977338e508cce393b112f64bf44bf842b10ee46b27cecf9d048e690cb88826909565822ce3d9c72c4e25dcb3a93b109ae04cc4bd94051d0664147db914312ee102c28a851d0a36144421c975d1cf6468a8a1d1431d2b23c40548247081621dc74a80a9048e21dc72081c71d165ecc98198af0ace499410a82690db23f4c3eb875d289a5e1274acfaf1d2a159c93286d91fa63bcc3eb944d11e221dc88798f120ae3d7c3ae94cd1fe2) (q (ReplayFast.packedGroup 6 0x496e941925ab34313b4cd05237814248dac32c7dd30c963362fd98cc9f3334448488f98a8b71dd4a2d4ec7ab0e3f4abd9c66b2e5d61ae3579454ab571dd4ad55081a5be420273dc4070ac239ecc358055231e5eccc048f1d259e3b1c8cb84e32b0952cea59897ab1e74accc795217a122471aa59d6f91fa56236096988ca3df4f3c8f794b3242d64564bb87270c3e6454ad89716a7bb218447893dcad8b22bcb6256db92fe67c4b6d50df9722494c5ef90df2151392e7218e4ab38f671c4c081cb2c4e671c4c096dd33a22814cea853b2b7a5994a029627338e2604b6e99d529a223c4ce88a050a7656f484281670ac215ec502951f2b2a135c099853b261240d44e8931b34a2029c99f90db04d2638cac0849f1d6e5614200839ca06b1584a8f959509ae04cc29d8f1f04d2638c81a98532b02575c24f8ec11f025514806951128563f9ab32c1670ac215ec50284d702664c24b3280a7267e5f6410b83d3080257c40ed995eaccb158426b93091c9615ec502951f2b2a04cc29d951134a200ec9968f1f02f209a4c7190352b02557475b84012cc9392e725931b13a25c4ad28c4d72a2250ac01d8179030a4b6471b826907966944ac04fe780760bc2ce8d9c72c69614e1349852b3ab589c0b38b0b24be2f7c94496dd17223fa49c99627280a671c4c099d533a230749fb926717ce4e8c4bd861f0e4e3f9c8ff835b0af6562c910850d345e10e443b88f12b2a674cb3a840b235654447f880a51ca20e5c7d29a192d0e58ec8c25a2fabe668bc9af9457163e23c42bf97eb1a7610e443b8dbd1b3a3444aca942509ae04cc29d8d8b0d621a9c5d29477230232ccd0798a72d6626042bf8dbd0af6562c8ff88f11b3a3444aca897b09ae04cc29d8d8b00764b740bc932f2fae53f493e877d0eba543cb4395d919f6535c884910b29620e5c8b683d31c6d5acea888f5b1fa61d74b4395d919f65acc940950f221a535cb7397d72f8a488c33180432cd248a2886d10d2212442ca8c522191e21c9c30f898133a604cc29d922128ce536c2b3932f0d6253f4439875d224e5f0caa7968721fe3e043739745263e5a64bd4d6751fe16746ce39634afd75654ce984d731b65facce897a89fcf26044bd87270c3e212c30a99a71fce515caa686b10cca4cec8de857f259a21dc21c842b2d8e42cc513919aa59b26044bd95c7259a25fa8dec84b267626041ad86151096553433287270d62515ccd3861f130214ec8de9107306e21dc21884390ace42cc8cdd19b0c2a212cb66947126f5466e4bf98db23365faa7f3c98133a604cc29d96751fce2814ac591490856605499094452e363d42bd4d5bf2f516756ce389812c4e25dccea8977338e2604ce996271fca59d4bfe9751087214348d58ff123455d46ce389810a761584910518589ae04cc98492232e8a560416482d907c55ff6ce3898112ee0d6cbfe54db826614eca6d91852ea13f96b1399c713025b744bb99d309ae04cc29d95952cea3f94502857b22fa10ac990946528ce3d448d5979b21964b6401f804b25ba08d49b29817245945f6b1399c713025b744bb9405026659d47f28a0533a6135c47891492a3e091c7a891ab2f36028c813900d210a45f4c888f812e9a56028a4c8f10ec225ecb3a97eb33a6135c09996f9259a21dc21c95112d0e46acbcd963b1fa64c248a49262a59b5be4ba8826f24c63f4abf5c4d712fe636c13697ea9fcb671c4bb8fe793020d6cbfe59d5acea6752ca9c69f12f55b7634f897aa27b3d4c87493b4affb260429d91bd087210dcbfe59c7b38e44f4b1396dd326234ec585925f17be492cca98ca9183a3f9c94490b927264fdca2c92fd19f6422426b93a317222f9c4bd861f284a362ca9690a7028e15947f284d7026625ec30f86d1259a1ac435792dd2872414401d96a921fa519485e4fe597e6508c5fd95f32b9a3b247f281cd21fa07240b1803b2a0a609c050930b2e653f9697e8cfb195232c47f2963d1a0a508c58f8bf30aca051c92f8bdf249630747f394592112362c8ad9505014e081caea8dbd25fa33ec6548e91214e497c5ef924b183a3f9ca2c908902662e444bd90611b161a9c7d98f350a7610ac0b3992eabab135c2149a432ba95416c4595cf195232c47f2963d1a0a3a44a27952d09ae4184adf8f5128564c2401d8f552a6609a4ad08cbd206636f4b938f34a92f68acd0f513d92fe4bf4b6ed6272dba25ec26b93a30266501489e8d3b32a632a4585925f17be492c9448e8924e2429c5f98d9d1b16525ca828dbd220a344460e90b90d3e1a9c9fb8be717222e94a2c8bfb24a257347648cb11fca683cc53963d2cb645d4a8795fd2752341c67d966d2b8e5634b3a8daf1d2a55b4c595505aa0a589cb6e897b09ae4e8c09990a717e6654c6548bdf16160ab47ae98d30af212e425984bd0d3e307485c93092d4e2e445f38bfb2b9a32c48278e77197a5914ba18fe51d9257ccb3a90409cef5b748538c1d17e62f7cb1390b917ce2fecae6897b27462c2c73b8ec924a21a9c5d2504fadba429ca828c1d17e62f7cb1399c721722f9c5fd95cd1616497c9448e8927ee654c6548cb1341e362c69d904f055a396c67d924b24e25164844965b2a1e25eca4b84d70d3e2e446888133097a5a9c2bc98d31b3a50948a595212c4a4a3cd1f96272dba25ec89e8d3b32a632a48539505183a) (ReplayFast.packedGroup 6 0x554c7af9670aaa725eca2a897b1d1e25fc80396f11e361c4caee8f532d4a48247ad91bf2a2225fcaa9835b247d554e4bf86012de2554c74751bf881e03348df5553a476201caa94f1bade20a8c8c18e8f12f625fca50917f19f6307469d8b0b24be25dc58f94252b0e44fc8579a1534164fdc78d857b0aee40ac4bc8ba528ea4d7c76390071ea65fb46548e912c0a54a465f93a72f5a471ca908f7f30923074585925f163e25dca12913f342a4fdc67d897b0c3e3c6c8158979174a51d4747897f2b0e1c4c76397ed19523a448bf96f123060a8c857857b0aee401c7a99529197e4e9cbd691c734164d7cb028d3b2a423dfc50291cb17e65284300893b29e61d341fb88392406207c9948d3b17224e8cc5297e72a764acca8399771b3a10ac91b939cb093362cc249507256654ec34f99bf97e666faa94ce8f0ebe25e44bd95870c3e180438988f110965bd487492632a52135c137963b1d8a45bc18e831f06460c043df90b533d206ac9ca4ec79df23b1acdfcb9127465f9aa3acbf328e94ca646e867f2652224a91dc35b32713c6e4bd897f1d1e52840e59634ade325ec35896f11e3648ec4bd96752a3e1abc4bd8e8f28aa3d7c7a8901133d25d7291dc97b1e365bc4747923b0d8a57747af96752a3e3d4480899e92eb948ee91d8a0512f63c6cb788e8f12fe528438992090d5e4cd4b3a975d2a2266fabaec56112fa1d844788f5b03aa42bc874934d101e483291dd6f124764a64bae523b9d1e25ec4bf94a12c694116822897caebb5d74b374f1b92f61a9c4bc56f186b625ec747897f12fa25dc30f88f12de2528478d9789247667a278dc97712fe25f4ac386af21d13f56b7a86af1ea55bc6b788fd4adab1abcb6a8f529e331abca1e8f529e233c448fc8f191e3553ce4bf86012daa53ca840d08133d13a3e4bd96950d4e25e2755c0a91d563a3cbe657bdaf5a4ddcbde4ffd9efe65da816d511205a3ff4a8b57a38ace5e8a9aacb37166a19bc9aa88f110c25b84cbe96cb26e63e942b393ecb0034a0cc5695771eca62da9b4ccbd12fa4da493e9801274d501665e897d2f6a5012aa3c2b10eea551abfac56110164d3273ace7525da5fd2aa3d55929ba551ca1a5085a122541ca2190852502362ca559144ac9b62b4b2695ceaf7b548468c8f7f2a0e65decbb97bca7eb541c7bf94eba19a4a3c949905b217e38dca7593f4aed7691cbed57bd9b166122ad3c43706c25dd2acdd1772b365abaad5d0d51302683c95f908926ee54847bf928b2526416c85f8e37219a541c68c97ad348e5ed46548cbf11b656aa8f5d3a12dce47ac9584fc9ad0a3f6c7e456259b3a5894ad357b9a8223c04bdc5849b0925ef4bb5986320b53f3e65e8fcea82333ec4bf950728225ee2cdccd9d33715ee665e97b912f95b6687496d89f934a4c71b8fc8b0c7618c71b93f520c236749cd5939854664e2842d0912a0e4e6c6888cfd2886643c95892b923924af4b129145a51e4fd48a25405ab0660047de5665ae866004d2b5033a12245da965c133259640ca9cbd13f272d4516bdf925920b566e694093f524b23fbcbdf90d51b6144a68489604a28f5bd4a59523daa4263cccbb526b92f22e949355977a19a4a3cbb5905b30c6435471b526ba746394aad3d5a71c6e49aa9f5c4ef05464facc1d9976a827504c91e8cb3228d54fe4bd953f130138fe353897a9c7738ec71f9128b333497cccc99b8a4c349846c99144a4bb36dc92e53f59b6e4fd28a7cdb7229d67566da925cab4f36d4ad34e379b6a4fd2940cd931b41683e6599a0eaf7f36f4bdf576b9b7a5daa949cdbd252549666de92589ef73dec94056afad5e4a02844d089250149f67bd927ca6d35abc93e527f9ef649fa8bbd6af24fd494e92991769f7b3ef49b45a579f7a341aba1d7431a0d55161f99544abeb06a4afa52ada55a50c2763cec712f54b9e973897ea27b42bc89e51a1a342695aac4c6b112f5433e8679588adc71a7c4bd56fdadfa2602d0fda1f2dc538e671c8e36a8af515c4bb59d18d5e25eacc2d98512f14bd671d92f4a34344fc8d052df92f65be496f50c9a4de4322a46d3f724ce4322bf0c40f2fc13a7eb3a8e9f29c359d48998f50a98b50acb555081a0224202bcdc7930f1a18b2a3fd47f253252fad03c6b1340d4b7e7e9897ab31f59d4cc7851322664b7acc7d2131d3e5deab6ac97f12765b527ebc7170c3e3f5ca7e998ea327464cb3a9595264215748d58f512ef65e6ca628e512aea5384817848508fe5232a70c1e503c25382a5ad9f110ce249ca5a537d89c20cdc9be56dda00e5a96a2a96a4ad875e547aa5049906e4122c65d6f53195511ecf198b6a5cf022c0e491eeb17726043ee886d317562e615798b8a64b4c94a3f513fa27e66e2a2fc97908160a0c277805505465bdc0b3945eaa5b04cc26b897f0a9a09b4a9698db07da650c8f895bf33c64b9ca2393092d854cee424933aaad73e0c123956b2dfd5c5e3428953115e23c443093d4b42725e45d29a12a4571234245922a9ff324a43579478a393344484893769fe72c2c4bb8b1f284a3fcaa4bcba5292e25e2d2bd3a334ad684e9d19a12a8873444a2151c5930247148e451bf80a246fa798c9810d5e1ac44318927270e50e4798588d82766232b08d83d02e258429ffc13331164ffc7fc51979302251c43189270fa662ea8e2ca452389))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4b39872512f267ec4bb9675266a254c1a786eb2a3e406caa399fb12ee3a3c4bd8ff92105551eaa395b52d8e21dc43990af1d3a5a5c7ad942b297d3a860978ea108d9406eb5594c5203641dc71e5a6390c21ac44bc9a072df2698c78c8fd3118a23243af91d521b25a1a841c6eb10c23a3c4be90832d8d48664bd92190c423c5430f89771f0e5974747927b0c465c041a7951f2cea1abc7e98f5f25de3d44c8099e92eb948664bd921924f63c541a783ed1d1e547c83682a32f964a1412392cf1ebe10dc87d95892e0e1abcb1d96a524ea56e47aa52859e2a49ec90c857b12f60d3c7478977250a5284ac486af0d3e530cbf554a192f63a3c78a834f243241b494294a11b163074585925f163e25dca12913f342a4fdcd05902b174a49eca3a935f05460fb4be591832a3e135c1368d3b0e2632a4c5c986905de4b547f695b50cc6010c6ce90bb225a1a7c8bb834f07da0bf417c97732ff145decdf953b348e695cac19177242e543ca90928b1b1656d4b1254a1a9421454814528592ee25ec93d8f1507da14e4136834f1d1e1c4c94288db319a5624cad930d1dbe699cd34869f2c76078ccab528592f61c4c7478ff9183a2c2c92f8b1f12ee509489f9a1527ee682c8158ba524f651d49af906d05463c541f697cb2306135c136834f1a7632a4c3482ef25aa3fb433086630646010c85d92851e2a09b483682a307da135c17798b924f6547c4bd834f1d1e0bf417c95872ff14a1665f93a72b0645dc34f963b337e54ecd2b92172a424a14ab586b10d5e4c34430893b29465de4a1e87eb0cfa2314449556b99fa52fc91e92751b3a55acc8057f9aff240b47389a66a0db135c78a8539243249ec1a78e8f12f61c4c4be88f120da59d4358972d2a8e56d4cf499c920921dd44699383215e1e343c9994ab39325ec93d8f1509ae5cb483696752432551cada99e90d621abc4be951f1d1e6724bae942ab39359d426b8539069e0fb496a80432ee66724a5f850d0a26544409d900eaee71ac4357826d200e528c3f597731fa63d6cbac554792fa23c426b853904da0d3c1f68e8f12f61c4ca5086c910e21454adc9a692412551cb0d933511a64e0cbff93b2ae5b3c5493d906d2a3e5cb4875942aae5b25ec7478f1524f625f4836963b1ff25d04b96869f09ae0d3c1f692f312f625f443086b111e23a3c38996f51fa6577491c52f3b4ce52fc0f192f2a0db49ec78a834f183a3a3c4bd8713161625dc58f94250d4e41b45d294750d5e1a7cb1d98fb197a2c2c60e897b1d1e1a9c5d2927b284a66fc92f913f342a4fdc9e4940534164d7c836897d09ae3c5429c826d069e0fb469d97411faa32a467e9a672b723f3c89492172a424a14a3f97272b9e078c979547fa47a3674c80842b28fd63eec7d982133d24cd4b7f9900b1f725f44258ef111e2135c136834f07da1c4cc5c95b533d263ec8229869297e3d94c2c90feab6b09b41a79901085656d494c92eb25dd4e2e190803f2715561e35886af2b0e39e291cc5f512fa1d8491c8ef51022205478897f2ae5b59d48414ff98d623fe290cd2192aae3c52824c71320925ffaa1ed43d2e593b7e430893b2b0e3b7cbf6551d90c225ec389976d0f0e4b84ca59100a43349ec78a834f1d1e25ec4be88f10ec24864b5582b12532547478a92192d564a6415782b11d1e25f43b088f124f625ec840894733a23bbc8269490a103420490690771c7a5a2ca62551d8a72547446984dd0a7209b4b5582b12b7653148088e3d33d2607290cce8f24f63c544bd897720da547c26b897d10963bc43b088f107da486421599e91f62483480d903f0efa464473a506d8c3e25f447887130d9241b4ce8920921d24cd4bc44ff98d923fe27eac97d1de2561c7ea527b92f61a9c4bc4e3d9c7a032c93d50d9a1b24a5483c4f1592f61ac44bd8f151f0e3a3cb788f1b12fe5be4cfd89772cea3d4c20780551fa63d7c7bb4f5392f63a3cb788f1b1ea625fcb7c90af12a61afc300871312fa23c43b0933b0d5e1a7c7e999a9200e43a489e926311a609bc801883310721fa488f99e928e2462cc60937911ce1b7494f8fc4a007447c4bd8e8f12fa4cec3b088f112a625fc300871333d251c490690032316210c9e38f371e725ecc9b14f15ade267ec4bb8f1512f63a3c78d897f2df23f4c7af96c09e2b25fc78a883910663a3c4be876112f65bc478d9673266a1ca438f8f532df242bc4a984d70d5e3f4c874918b24c65cbc9bc915d131a09bc09992111176560278ac97f0c0225ec3898f1523523a3c4be876111e25bc478d9673266a1ca438f8f532df242bc4a986af1fa6401c87495fb2316498c7a0972f04de3ce488f94709ea767ec4bb897f2df218043578f19200e3d4c15890e92daa3d7c4be88331072103c02a90591f0e032c8d596732b7e3e0c392871f0e5265a49df4f1b8d4e25e2b78c97b0d6225ec35796f11e3625ecaa9861f1f0e3c7402a97a49e3b25ec3538978aaa73a3c4bf897b2de23c6caa996a51ebe3c744bd86a712f13c7602a840f05465a2c78e8fdd235619a482c91a8ad830154123840f0546547cb3a91ab1ea25b0482c80a3291246a2b52ca05200e103c15186010e265774a2a972d1ea65a94b8392091eb602ac8df897909ae58ec7c1951100aa547c972927523825b04b3d90fb2cfd554e747897f2de23c6c151897b2942) (q (ReplayFast.packedGroup 6 0x2c7c4bb9425227e4d84b1694591a7633ec9e890d5197a1a7c71f95ed17222e9485493a31d224e9ccc396af2ed6346493697b92a423dfc7ed94eb2526367460e8fef311666e485f92b11c6e5a1495b95a91e02526abdcccfb2f71639e6548cfb12fe4f444bd98e722fe5c54bdf96350aee15ec8c799b11e2a4f44ce388610ec223c40e58561269257e4bfa934d1f022014aeb888729d158d6b8a9634ac2b2c2c7f49999222b2e4434b8ba4b3630154151824703961584c049989265a66c488a84e32c2a4e2a8c7cb0b24be3c545ef92891d12492c9388bf3214e4f448c79459183a1a7c5c88fe926c257347489605197a4e9c12381cb1a7615849968e4b2b9e5eb48e395211efe5344a8392b32e4e58743539a12ac6b072cb1a518f983a4fdabdfd71531ce25ec6548c1d19f62c2c92f8f1517be4a24744924b24e2429c5f98977284a2c7c89f93612c5a51644bf917f24b23a44b028d3b0d3e2e447f9961d2ed6471ca908f7f29a2541c95986a71f6549665ef8b0b12ee509458f913f26c2429c60e95ccadf734647bf9a29aa0e5342b8ac97f31ce3c54ce3897b33e25214654886127a2251cb8a897d081e0a8c12381cb0ac24cb4cd88e4b218268a4c4f5485a90a1b64b7d571592fe25dcc658cbf22aa0a8c8c18b0b24be3c545ef92891d12492c93890a717e6509458f913f26c258b4a2c917f039634ec67d93d1338e43542b084071c963074ae68e912c0a66249d391312f5a471ca908f7f0d3e2e447f9961d2e4e4acca838fdb0d4e2e94b8a96851c6e496482d97bf1b624a046ce988b254d632e78a98cb338d455678a99c7319625f2c73c97b1e2a072c585925f17be4a24744924b195249c467d897f27a2429c5f999c710c234442b0835b1c96639c123915527e2508cc0495f9231e667c7b098ad009630747c08fa527ee5164c1a88f11d563c54ce3897f124e67c443088f10d3e2284a4e909f04de5b24353963b22753aae45088af1162434c98c8eab0aee15ec34f9677172200fc0d68fe923b24d8408895cd257e561465e84e309a260b2c73ccfb1a2232a4585925f1e2a2f7c9448e89249649c48538bf3163e25dca12913f26c258b4a2c98e7292e5fec7489089174a62044bd8d3b27a21a7c60e8b91337e3eccbb592b3256249b48f5985f2fad4afe69d95ed257e4ddca908f7f2f625342755ceab201160d6205835b039625f4151964f306a39eabebcf7f29a1639e353897aa9a365dca688d9cb1034f440e585611c960d6c4bd8d3b19f66204c73850b0a2a15dc2bd8c1d1dae344467d8ca91e2a429c585925f17be4a247448bf3163e25dca12913f26c258b4a4b97fb1d225874bb58d1924da492c9389459211254847bf8ba512fe4f44ce390d5197a1a7c5c893a333724ac4c2f8fdb297e349469396e72fae20c4ad49685026638dc8fe92592b22416cbdf8db1250236749be983cb1cf62044bd8ca919f6639c6888ca91e2a429c585925f17be4a247448bf3163e25dca12913f26c258b4a4b97fb1d223074b0e976b1a3249b4925927128b2422469d95211efe0d6c1518407306a48ec9e8964f0396158472599c72bea66e4958985f277a4adc6928d27076a135c099853b271a47f4aa2844f283a5842c73ccfb1a222c2c92f8f1517be4a24744924b24e2429c5f98b1f12ee509489f93612c5a5164a4b97fb1d2242245d2835b1a7625fc9e899c70d3e2e449d199872ed6346493695211efe30747d992b130be4ef4c7392b69daf101c1518d1119523c548538b0b24be2f7c9448e8917e62c7c4bb9425227e4d84b1694972ff63a44b0e976b1a3249b4925927128b2422469d95211efe4f4472599c7337257d4958985f27d64adc6928d27076a135c09991fd2b2250742718ed723ba5ba422b9794a7d73c54ce390d51fb6101c9e896851c6e496482d97bf1b624a046ce988b05064fac84e54bf9e2a671c86a8fdb27a24e8c4bb9425163e429c5f98bdf16164adcb428e3724b2416cbdf8db1250249846ce988b2b9d584627191dcb37332a47d9869f17214ef686a8fdb2d0a4ef4cdc58818d4e25ea9e8c9790d4e25eab2ccf1521b60fb4a758d9d2cb24f44c5c90fcacb304ccb2c98812c214b5667d897f161625dc58f94252e2947ae6888f7323d64af2b2cc26d09ae596496a58ffb1fe52fa78ac97b1e2a260474786c931913c5678a921933f625dc4bd96731f0e59744be834f07da45cc136986b215e4bf4cf450afa4323c54cfd897712f659cc7c3965d12fa45cc3108623215e3a3c478876109ae0fb41a7826d30d63f4c77c877d11a659d429c95bb1ebe3d44afd901b0f224ecc97e96872b8e144c8f3974502661182c35c4d711e225ec3118621215e3a3c357986b0d3e43a4b7a88d32b7258ec44292cb2d2559ce90c967312f61c944bc933533f625dc78a834f07da3a3c389951f0d5e1ac4cd49a6712f63a3c90c96730d62547c35799a92c761c944bc8f8333f625dc78a834f07da5d04a8e897d21823e7c15197e1081e3a4c81190ab0af639b2d33c26d0a72135cd3395bb1eea5e6cbf882a3205210dc96757f192fa23c4bf8551fa43225ecb39872512f267ec4bb96750e521c7c7c18f15069e0fb4747963b04da14e426b951f0546597420780550196544475094bf2df2698c7e995bb1ebe4b3aa8fce8f12fa1d8447884d71e2a14e4136897b2432) (ReplayFast.packedGroup 6 0x11b48fe8f55094e507292dcf151e0232a48538b0b24be2f7c9448e8917e62e447f493612c5a3fccbfd8fed12ee509458f924b24de51644bd8d3b1a22424492d8f0121221584688834f19523c548538b0b24be2f7c9448e8917e62e447f493612c5a3fccbfd8fed27a225ec4bb9425163e492c937945927460fb469d99c733e2639c8c19a1d0d4e48ec60e927d174a1454cdf99b92826506ccba8fbd34ae47247cc8d191efe541c9f59249197e58ec35796d91eb617dc9628f510156014c8bc9408b1cf67c478090911a2232a478a90a71616497c5ef92891d122fcc5c88fe926c258b47f997fb1fda4f444bd8977284a2c7c925926f28b24e8c69d99c712fa32f49b486a70d5e2e94bab9405239254847bf98e70a2a506cb6c8f5b28563c048488d3b1a223c545ef8b9116164f449d18977284a2c7c5f990a712f667c44be86a7174a5d5c6548fe926c23fccbfd8cbd24be4a24744962d1fda50148e49521249649bca2c93691efe639c2bd8561039656541f685f7258a02ac99f96771f81496e60e961d348e3ef4acd91c92a423dfca6895071a32695c3538fb2adb35b647e958e79e2a2f7c5c88b0b27a24e8c4bb9425163e2fcc8538ba52eae32a47f493611fe65fec9d38f012122158468881cb0a7e61ccaca834f12f634ecce398e71e2a2f7c58593d1274625dca128b1f17e6429c5d2975719523fa49b08ff32ff64e9c78090910ac234440e5853f30e6187cce38f83048609244e88c1d3372695c68c9507277a4924ae5925b0cc2577c10358e7a1ba573cb9397431a32541c9de8c1d24913c069e88f01048e25fcc73883724b2260478a99c70ea2249c870897b2e8225f420996b105460154880984b23b664cc13d814105a64b3a780cf010d3e25ea780ccfb24b23c54ce3897f27a225ec8cb8d111616497c5ef92891d12492c8538bf3163e25dca12913f26c258b493798e72e82670c65f86a7292e5fecc87908912fa460c5d293a31a762e44bab97b52f5a346477395211efe3c04c2f92b1183a4ab2780d2591e2a671c4bf919731ce5d04780897ca4b33c549e8925931ce671cba09960a4b325ec34f8cfb31ce3c54ce3897b2e8225f48c18cbf17e64f444bf897724b24e8c60e8bdf222a3b24bda97ad214e2c2c92f92891d122c7ca12913f26c258b4c87924b24de670c9e4959b0d4e2e9469d8b91255a4acc77395211efe68a4688976927a2092478a95951a76639cce3897b2e8225f415181cb12fe1d4441b8cfb1a226624203835b2562588cc2f94d12db667c449390e11eea5b2491d850b279e436cc819100aed35da495890c130be4404a6885f72db568a6358991d22fe5fdcd1456c985c20b6c16982e32d9260449114ffdaa423ff2cb0c97d32c25654cd8576992fa0a8c0e59768b1cf307478a99c731ce26044bd93d112fe249c7f782470152409c6548d3b28463674d0f96e909ae4a4a813c13b204e5ccc0e699f6a5271a7c0b39308b43f33ec78a99c712fe532c6888b0b24be2f7c9448e89249649c48538bf32c2a4d84b1694592b9a3a44844869f17224ddca908f7f29d6541c68c976b2c3a1a9cd094fefb1ce3fbc6548d3b12f6307478a99c70d3e2e444bb897f29962c7c5ef8b0b17e64454a129a1f2526101c1518cfb1a22497c9448e89249649c4853961526c258b4a2c97fb1d224224b0e976b1a3249b4a908f7f289e4e84b73971530be4ac43538fb2ae2b4f44b8a94eaa89f101c15191831e2a429c585925f17be4a247448bf32c2a4d84b168d1127a2671cad58d9d09de622ca27856531ca0a0c0298163063238e41eb9766a5271a7c60e93d127462e4467d8f15338e25fca658d111616497c5ef92891d12492c93890a717e658549b0962d28b25fec7489089284a4354b0e976b1a3249b4bdc95211efe3f6c949905b217e38dcb4295a91722509478a90a717e62f7c5858e3f1f6556a695892b71a4a349c41895a91c7e2e927f7d8e719523fbc67d8f15338e25fc4bd91971a222c2c92f8bdf25123a249259271214e2fccb0a93612c5a51649e88d3b257a0a8c60e95cd1d22422420596b107b601548c194231b3a091c34f8b9126e63c5434f8b91183a429c5f98bdf161658743539a12a6e75dacad58d191a4a349c9d096e724da20ac96c93732a423dfca75985f25621a9c7d999ef1f265f349c597752dd2113cc4652bd983a3c54ce3869f17222c2c92f8bdf25123a249259271214e2fccb0a93612c5a51649e8897f232e508c6ce8d1119f657347489089257a3c548538bdf17e658549b095cd0d3e2e4467d8b0b2ed63f24b0e52bd9a3249b4a908f7f29d65ee4b0e8fc99c7e684a7f7d8e712f632a458f89771fde101c1518d3b1f924e84b738cfb1e2a671c4bf91971a222c2c92f8bdf25123a249259271214e2fcc58f8977284a44fc9b0962d28b24f4460e95cd1d22422434f8e3f172249ac7d9976b25664ac4936985f257a3dfcb8a94ea9f93307467d8f15214e2c2c92f8bdf25123a245f99425227e4d84b1695cd1d22671c4bf91971a224ddc925927128b24224a908f7f21aa1a7c71f8b9124d63eccbb58fc8a22b2c2caf9911534553c0678093d0ae2b3674277988b05065bda780d4eb1b3a513c7d6cfad31c93f2695992b12a0e4adc7e44fefb1ce3c54ce3897f12f6465c6888ca91616497c5ef92891d12492c93890a717e6))) (q (ReplayFast.packedGroup 6 0x49bcce193a31e0234ec43086a70d622e949569743242e5484b7d97f7009a4e2c19086692122676cc99927f1b3a5db497091011efe1abc91e87770f0e18bc3088cfd0e0a5b72bfbcf15338e3c04585925f17be4a24744924b214e2fcc5c88fe926c258b493793d112f65f84ba099c312fa460c65f8c1d2b9a4f247f9961d2f6a560cc9c8b1f12ee50949d186a7174a4ab4ba196fb1a76485ca90861f039614fcc3997f71eca43d4109812d047a07b47ba979b2c82198c33090bb2ef249fc67e8f7f31e65342bfbd9891ea95bee69d92172a4234448488f7b2df564e678a897b338e5f844bb861f1e020d3c29f81cb07da1ac4c9c98652fee415c8f78f152fc2671cba0897d05463c041f697caa3df47bc7ba99491fa564e669d8f0127a23c544bd99c72fc25d0465f90a71616497c5ef92891d122fcc5c88fe926c258b44be8c1d2b9a4f248c18ff32c3a5ed4ac18b1f12ee50949d186a7174a4ab4ba192172a42187c1a7853f03960a8c925926f33860fb44308d110ac24244c9c84071ef6346428a8f7f2a0e4faca21924933e2249c41b8751026651647b28e4521ea084cbec823d03da433c055971f1e423dd4a768f57276a4b147e954599e0225f4be599aaafc325ecbf0945931560734c6458ab9e2a62ac4be93d1338e5f84a2c91971e023fb412383ed265a09b4bb89876a8b33c0478a98ab214e2c2c92f8bdf25123a245f98b911fd24d84b168ca9197e57b44be918312f65f84925926f28b234ec688909124fa3074ae693a72b064724a908f7f2626541c68c97432a7658743539a12b1573c549e88fed01523c041a197e12cea43ac12383ed338e62ac0e390fd28560984b9991c312f55cce98283a509ae537409d988d2e66113c1bf92f8b1574f447f68f01068625ec875824707da4cb4c5597e1238625eac55d8ab04da15348f8994309ae61dc96c94dd009650ac35399eea09b260443089472dfa23c435788d31dde3f4c8269a2d1116524a941c247250662b4cc195cf27fa5c447b194ceafc33fb49e88f012fc256541a7853f039643ac1f6968b3012419ca70942b0af60984ad757e19e2a3c0429f81cb30e64f447f682472fc24f447f68f012e264f4478a897b03963c048758247338e67c4a4293f12d164cb41b49025298a1a9cb1d8ec522755c4eaca834f039643ac12383ed0ac25a2cc0498ab2e265384a62942b007e09842bd9a20afc325f4bf08e8d0a1e4372746c34f07da3a3415197e11ff61454baf941b310d4c4e1518f0107da09b426b9771262659627f6cf011e2a2f7c5f98b0b17223fa49b090a71fe65fec654925f25123a24b168fed19fa3a449e893a312ee509458f8f1f12f61a9c5d297572ed6485c925926f28b244a469d95211efe593cc798c1d3371593e9e8897b1302187ca75952d1b393c7e78a8f0117be2fcc5858b911fd24d848538ff32ff632a492f92891d1258b47f68cfd1d223c7c4be9183197e4e9cbd69217249649bca2c91291a7654847bf93d1183a5874a9d98f329a20a8caca834f0a7e072c1f698ab2c9e48ec28a91fca8875344780834f07da34eca218561247614549f54f1f9e2a3c045ef8bf316162e447f49361214e3fccbfd8ca924be4a24744962d1fda33f4748897b12ee509458f924b24de516469d8f1f1e023c545ef8bf316162e447f49361214e3fccbfd8ca924be4a24744962d1fda33f474893d1297e3074b0e976b242e492c9379459225234eca908f7f163e25dca12897b0c3e38fc7d998f3174a212c0e5853f2b2a0d3c9d183ed212262acc0093bd256e493465e82a32476593c28a91fca77b3c549e88f01069e25ec30f99c710c24ef4a9684d702661454c9a98fc9e3f3074b0e976b2252485ca908f7f29a263cc3538fb2b00362b4c008f1f1f064d5aa5fd5951e020d3c29f81cb1fda33f49e8897b07da1584a5f8cbd183a48ecb278e3f0a2a3b5aa5fcf1517be2fcc5858b911fd24d848538ff32ff632a492f92891d1258b47f68cfd1d223c048e4924b24de516468890891a7654847bf9091039614fcc398977284a2c7c9e893a312f61a9c5d297572ed6307468c8fb32a0e4ac4a5f4fed99523c548538b0b24be2f7c9448e8917e62e447f493612c5a3fccbfd8fed249649bca2c93d112f634ec78099c71c86632c92d917f1e2a072c780853f30e632a48538b0b24be2f7c9448e8917e62e447f493612c5a3fccbfd8fed12ee509458f924b24de51649e893a312f634ec60e961d348e3ef4acd95cb23064ad44bb91cb0c3e3c54ce388612dea1d8442586af0d623f4c80385f70c224d4c3839699237646d43328fbf288224fc40e8816a56b32fca9d9a57242e54847bf94d12a0e4ad43538ba4ab973c548538b0b24be2f7c9448e8917e62e447f493612c5a3fccbfd8fed1e023074b0e9a471f7a492c93794592b3645fc9e8897b12ee187ca128b1f274634ecce3897d197a3bc4b7a884b0d4e1abc7e98ba51f66401c2fb9a5726a6485c383952126ae3dfca6895cb2221390e8cb8d112122470c4be8cbf3312460c1518407274e49f4ac18c1d23925874a90953b1efe695c68c95072cb2390cb8a51c393023c54ce3892710c21abc358943923861b64b6c58cb9e023c549e8897b12ee496cc6591550546565429f81cb07da48ecb2799890a2a47f2783d6d11e0e48a28fed87304da135c099977105de) (q (ReplayFast.packedGroup 6 0x58044c096f52c4e59d4990840b0152512ab37cf152c022604b7a99c712fa589cb3a88f106b6102cbf088612cde38f4bf7951109ae098c71d969f116257ba904c97b0e3e1c449044f0993020d6c78a99c710c23c244c085672a2241ca784d7ef110a3c2471d5601adc65802c7fc4d731fd3a7e9908e9eac035f84cf8897f07da0d0ccf1897b2afe66bc4bc958b316d67c678a99c7124e5f84cf8960112f54f1692f8bdf251244fc9c993f71a764f1472997b4adeb5bd4c05923b12f54f16c8793772a423dfcbd68d192a0e5342c05d80b278a65f46ce840725be101ccbe8d9d05064f144bb97e12dea18544a98f15338e21847eb99db254e62744bd916d1ec60c8c393861f23963e449ad9549237620344008663261a5de434288a711d2628c908944127ca3e3ca7b52df92fe14fc1f6897b31f24a9c96f52118dfe48427ebcfd712f14f16b7a97e1278a25e44bb884b1e2a671cb8b861506b625ec393861f3246669ca2b954d2d363fd43d186691ece5de49c59a6512fd602eb7a8f1512fa671c4788861301666acaac897eb077511cb1d9660adeb5bd434f897ab18f1a7c4bd552d92ee187cb6f56f5adea26044bb997d1b3a5f84b13897b0c3e597ca9651319a22541cc2f93a12dce4ac489898c6adeb0d6ccbe8d9d0aba25dcbf08f15338e2184b7a8283080e60ec7fd8391015625ec30f93090e4e13bcc4f96f7063223c4b6996992aa23d9c7fa86630cca199cb4d87a70f564c3434288d32dca229ab7acd3b2dea2c2c4bb9425163e3c545ef8b912c6e3444cbe8d9d24be4a2489f9393338e2184925897d197a23c44bd980b210e32a486495ed0d4e3074854926b21be5014b5798b92f714c264bd86a712f162e6c5c99d6af733c545ef8b0b12ee509458f963724be4a2489f9393210e32f4af694051a2233ec7e78d192f723b9ca908f7f29a15bd6bf0894906b63c54ce388612dea67c4485897f30da0fb4a23958b2c4d5bd61ad8f15338e589cb7a8551124e25fc1f6944702ce135c98456f5afc258044bd597db2a665f4b7a897b24772604bf086d131915bd6cbe93d112f65bd491d897d069e0fb429f96870d4e4b7ccc4897d080e15ecaca83ed039625f478a853f30ea62747d2828332d6430482a8f55012209b4b065687af96511acb5cf15338e5f844a9996b2df225dc39386150c3e46ec8e5886122025a1c45694df21fe3c1a91dd97d27a25bd44be83ed24754b7e3538978b3374a9cccd989eadeb65f49e88f15338e5bd4ba09558adeb5f8478a99c72dea4b7a9e8d3d1197e52d44bf99ab230625dc8bf8cfb1616509458f8f1517be2e44b1b97e124be4a2489f9393249634ec7eb90a928ee3fdc937935f2792643c93f897b183a49ac86f97ad238e54847bf99772a0e4acca9d991d29653f5e353897aa7a33c54bf099c712fe5bd496f54b59e2a671cbf0897f296a25eacd5d7e11e2a671c4be96f5296565f6cbe869f12f565f6cbe99ab27a23f5c4bb9425163e3c54585957f21522e4467e8d111616497c78a8bdf25122c7c4bb9425227e4e4c925963728ee3fdc937935f23064244ce38d3b2b563074935597d92fa4f44cd58f15338e516caacc3ed09ae5564c3b59ab9fae5f84b2f897aa7a33f5cbf0897f2cbe25ea7ebcfd727a20fb420397cb3355437e5858b912be63c5458f8977284a437ccbe4fd7b2a62c2c5c895f31a763f5c67d897f27a2460c688925f1e2a2f7c9448b1f12ee509489f9393249625ec60e93f71f46437c9af9173197e643c8448e911dfa4ddca908f7f32ee541c68c997d2f593a463538978b2fb5ed4353926a9dfb101cbf08f15338e21846928d272742526cb7488311ff64a9cc4f8efd009a3e94c99997ca2e72c2c92f8f1517be4a2458f8977284a44fc9c98c1d27ee492c7d18b912be6437c9af8d11338e45cca2d86a7195249ac748976b2112695e68c8ee72a423dfccbb927daa0e562cb744fd79e2a5f844bf99f1338e249cb00897aa7a33c54ce393d111ba25f447889772fc221844bd88d30efa3f5a9e8cf1517be589c5858b912be6497c9448b1f12ee509489f93932c6e421c65e897d338e516c65495ed2496432468897e11a7625ec60e86a7234249ac9d394052d5e4f44d0d927d212214fc1f691c92a423dfccbb95071a32695cb93826d2c994f461ad897f0a7e0fb4ac59446a4fb33ec7e78d191dce5ee47fe53699a2242449b4918324f95f86c9897e0b2c31a7c4bd57e19e2a671c430897b2fc265844c093d1128e6194b7e8fd2a7a34f4478a897b338e5f84ba0897d32c226043539987290e367412390a71616497c5ef92891d122fcc5c88fe926c258b4d0997fb0546460c925926f33863c041f68d3b1a22689c84880a9183a5874ad58cfd124e409c136854d2f965d3acc3cf1512f6671cbf0886132c22604cc3894730ca5bf47e95987a7a23c544bd99c72fc25d0465f90a71616497c5ef92891d122fcc5c88fe926c258b4cb086a734265fec9e4897d230625dca128ba527462c7ccc397b52b060a8c925926f338634ec7808d11344e472484884072d5e548460e8f7f255a5d0c68c950729d65c54ba98d9cb2c34f4478a99c72fc25d04cb0993927a23c544bd99c72fc25d0465f90a71616497c5ef92891d122fcc5c88fe926c258b44be8c1d2b9a4f248c18ff32c3a5ed4ac189770c3e509458f82a32496) (ReplayFast.packedGroup 6 0x4944b7a935f2632616ca0f8b21335e032c0668d3b12fa32f4c0f9741239232a4a908f7f274e53ac4be8b0b1f9e5eb4a7d8e52a9d73464a8394eb1b3a09b426b9324b34325dc8d0898132c2616ca0f897ab0b755fc4bc53f5a3425f844bf965f12f53dcec8793a721125eb468c8ee71ee64fd2722c9791c9a3924722985b334248aa8d0d1a132c2451cb41ce4d1c8a072cb41514792f61a9c4bc541f8c3e393472497e1025a4b64a0f51a1a3423c544bb897b0c3e0d3c29f99611c9a3924bf099c7025a451c96c941f311a113cade514792f61a9c4bc51a1a342451ccb08e4d1c8a072cb41c2470ac202a4b41514792f21a9c4bd51a1a342451cbf0897712f61c9c30f897f2aa240ccca9840732c23d94bf08f15338e0a0cced989d22da0c8cb6893e31dfe5de2ca9cd9d32a64f428d0d9532066460c4bf9551197e2c2c4bb9425163e44fc92f8f1517be4a244bd8c1d24ce49dc9c993f71a22451cbf087270c3e671cd0d8cfb1a766584c588f65172257cc8d0990f21124f14353897aa78b2e9493593c52f6a434cbd686631a323b9ca908f7f236e3674cbb9131106e072c9c751b786b6101c141855d33b60e448b691b6a28f25ec3538978aaa340cccb08f652fc23c54ce3840706b625ecaa8855d228e5f844bb99611eca554414199ab09de1c9c30f8e451e2a671c1cd839101565a6c3ab88ad241e0c8c3d08ff5063155464bb861f2fc25544a2b88f11e2a671c43096e12dbe5a6c87f8f570f4e1eacbee8847248e234c45594df288248a478b8f68b3571a9c4bc5033a06625f478a99c733565974b5597e12c4e59d4c8c998f01965f54b4988b104da5f8abead96133565974b13840b069e3914bea5033acba3c545ef8b0b24be4a244bd99ab2d56585460e9393291a32f44be99c72e8232a4cb098b111e21a7c5c897e10d4e2e9492896f5274e4fdcaf69a1b19fa607c8199627025a5c047248e4d25b2507c59085150a3215dc2bd834f07da14fc69d8f651d3e3674b70913724d65f6c90b95211efe42149dd8f81263e69cc97c83812609421667e93a72fb6424469d8f151a223464a8390cd210a650cb9383a3206d59764be897b2c4e6584cd58e452cba0d6c20597d58396091c2b080a902765f52cd5d8c71e2a5f84b13897b12ee187ccb08e491c9a4b64096941f33563d944be94572aee32f4ce3974119522c2c92f8bdf2512509458f913f272662c45c895f32c6e421c60e96f527924e9c393958331724f72ac1d5831e2a671cba08ca91616497c5ef924b251244fc9c9927124ee3074353926b2e4e5994b7d59abb18e25ec4bf9961172266ac7b297e112fa515cabb8cfb197a3c54ce3974119522f7c5858977284a2c7c89f98b1183a57ccb7a93a72f5a497c94493932c6e421cc0f8d111a323b9c4bf924b24e249dc9e4959b1a7654847bf9a1b0d4e49aca0894d0adeb69b4d2d5961b2c25bd4b0089812f9663fcbd0949b069e0fb499093ccb1ff25ec3538978af433c54b00898112f65e84ce3897d28b663fcd03d7e11e2a681cce357cbac022604b7a97a12f96647c02a897b2cba25fc78a99892cea5f84b7c835b338e569cbbd856132e244044c095a72ef6135c29d835b32e240bcb8d84552d85647e4bd86a712f15f2ebd0897d12f6597678a99c72fc2681c4bf549badea526c4bc80552c022604b55857b2cba032c0668f150a7e0fb420595952fc2671c430826d0266135cbe599712a22647cbbf950d0ace4c7cc9a987501223e04c9990953335526e353897aa2035c6c8808ffb32655e86b0089810ac25804b7a97a1293659d44c0835b2b4e562ccb8977b1ca25c6ca575971930214ecad3951132e15e86bd08978a93758044c0856129365f844be960113020d6c78a99c72dea589cb37998f26aa36744bd83ed32322c2c92f8bdf25122e447f49393183a4fdc65e9741195257b4a4693a30d4e2e949289a6d25824da49d388f1081634ec43098453306560c8e495211efe49f4ba1972724d62c84076839704da135ca6e549b997a58044c096f512f63c54ce3897d2e8232a45ef9627274659bcbf086a717222c2c5d292511fd269b496093a70af659d4478925f251230749c9948d06b6102c68895951a7621844bf8cfb34224224a4d88d30efa58ec7e98f5b28965f84b0096f512f63c54ce3886112fa526c35788f111a61df4a2a877f29fa48244bf996d1a222f7c585925f251230745c88fe92726523467d962727461a9c5d2925134da5d046549a11211232f496093a72cea34ec4a0894f268e5eb468c8ee72a423dfc93e99d71b39512eb62855d2642464ca25909725ea027c97182d905ae55d4911527d9a223464773952124fa65da84bd3212896027c07580e92aea425aa4dcd111e2a2f7c585925f251258044c08c1d17223fa49c9948d19f6589c9d197e112f6671c4be86a7174a4944d36974119526844844897f197a4b049d38d3b10c21374a4d8f15338e13746888bdf1616497c944960113025bd460e8b911fd24e4ca468cfb2c4e4e8cbf0897b12fa1a9c5d2925134da5d046549a11211232f496093a711e20d6c2058d3b10c2159cbf78d9d33065eb4d2b549bad8a1574bf756c59a223674b62949b285e5ef2cc1d9832b9e3d8cb46936aafdf589cb00898106b65bd4bf78e5103a255bcb8d8279090e40bc0f081e51eaa4b6401f8172afdf)))) (q (q (ReplayFast.packedGroup 6 0x53d64bd96272d2a671c78a8f31195266648d0920b274605942658b9112ee509458f83ed31a6429c5f98bdf1a7630746888b0b219a09b42a6813325025a9ca7a86a712f553d65d294f524914ba64c081cd21fa4ba479754f5a9ea542c9d6964cb333589c8d0897b12fe666434f9a43327a4354123816500aa4694b3a99cd0356469cb5892ab026615e425c9a4b2eea07249875999a1aa50c4b13897b2d2a671c12380a91e2a26044bf8927204e3444585925f17be4a24744924b183a4fdc93790a717e664f45d2999926c257349af8cfb303e422465e94231b3a218c69d91a11722690c9d19a132dd258749bb8fcf2a4234647bf9507219a23c4798928119524adc95897273492334c66a936f250641c43e681cd221e491449e9075288250ea86ac97b2c4e5a54ce38f1512fe43547989412a1ab50c486a5413a30633ecc9e8ba517e62c2c4bd96272d2a2f7c8538c1d12ee50944bf91a10d3e4e8c58f8b9128265eb492f92891d124fdcccc93612b9a525cb0e9a0f2bca344468c8ee7249649bc9af90891a7654847bf84cb34860594c6999c7055a3c54654966d2562617c7ae81332d4e5a148d0869f0996059430f93a12dce5f1496c95330cc65182b42d2b72d0a4a046ce9401085263942bc909d0076115c24a8ebaa8631a7c4bd50d592f6589cb4a897f338e3c5486a8f3119514356b1391a102ca132c09996a712f65a54ce390d51a7630748538bf317be2c2cc9e8ba533324d84ae694972c3a33ec7e7925f25123a249fb9a0f2bca344468c8ee72a42492c937935f21123dfc4bb942527462c7c5c894312562617c7ed9a43197a634c1568f1533aa25fc95b95d325a96756b4299d52502416c6ce90bf2b4265342b2988b34ea3d542bc96e91b624984a7a942d29e1692e02a91a109d6102c12398d3055a692c18c827504f65ea4b75593d8d4e25ea955d1a1055a4aacc9e91a0b0cf25ecb4a986712f14a06940928f24ba453c82d58679e2a26048d0897b30ce1c4c4bb95d1055a3e1cc8c586792f61b24c33514fa17e453c6d899a125715186d2e9460b34343546c54f15abc246868d082b11e2a671c151897d3342472c826897aa39746841518f15338e0ac44be88f12c4e472c15482af2ef6218446997e1340e44cca7095bf26425442d03d1a1054625f44bd99a1340e25fabf0d1a105523c54157977b23966684151897d11e2589c15897e1338e2184cf8897b11a61abc4bf86d11dde5384990947911065a4a8e5d1a1054625f4cd08f15338e0ac48e5971712fe3c5429f91a105520abcbbd82a312fa25dc15888f133425e242e387612fc2254cb1389f7338e2184cf198f91de225eca2b96cb261a484c9ea997f25b258ec8f151cba09a25ea778d1a1054666844bb8ef112fa0ac4bf08f15338e21844bd91cb30821abcc8a5717a3423c54151897d12ee0ac447899a12f12171c4258ef12fc218543b099c72e2e254c4309015102e401c34393d5115a54b44bd59a1a3420a8c4be88f11e2a589c65e8d3b05625f84ce388611616497c5ef928924963444cd096153342589cb418fe8ac2b2604b0a987d28b6234c9c98ca909ba49c40b3966112fe33f48488343335e3d9409690f12b9225ec60e957f2d4e08ec93b941f27ee39145908d9d26aa42a47b959afafc2589cb30897f02ce66bc4bd5661acbe25ea7f4cf1523420a8cb1399c710c225f447882b13342234c15482af2ef63fa489995bf2cc240949f85511aa22221484697a323e93fa6cd096272d063c54ce397e1334225ec4bf9a1b19f62f7c585925f25124684151886112fa23c415888d311ba2e447f48c1d27265234aca962727465db465484dd06b6102c6888cbd055234ec8b0857b0d4e58ec5d29193260e49446ce931934da5bd4d0893a726ee5b147fe85672a0e660cbd751619e2a671cbf099a112f625fcd0d886123420a8c4be88f10562234c1ad840b2c4e0abc8b08e3d1e116686b13897733422604c1d897b283e58eccd7c34323420a8c4be88f11e2a589c4fb82b12fc2671c430965f335e5ee2c1dd9a12fc225fcb2f897ab3432c2c92f8f1517be4a244bb9425163e44fc9c991a1054625f44789627197a34ec15897e1338e2184cd0983b12f63074c6388d32eda515c9fb948d172232a4b1b95ed34b64da49d39069079e1a9cb1d926b2cc250148e495211efe49f47b295772b0549f629f835b23420aa4157977b0546589c65e897d13ee34ec812927d0aba484c243839aa4fb367493e96652e4e334c161964ca0d36684c1d835b20d160ee78a99a10a7e0d6c4bb91a1054625f4478962713ee0ac4bf099c710c225ecd0d941f3076234abdcc8d32cc2511acd0cd111e2a2f7c585925f251246841518977284a2c7c89f9393183a523467d8cbd27ee25f4c638b912be6589c9d196f5321e4224ce382b111e225ecbb68ca9334234ec353926b2f7166864bf8f152fc2671cd0d897aa3435f848d08981334225ec36898c8b34366849fa8d3b23422604cb098b11c9a3924bf08f15338e2c2c92f8bdf25123444c8c909130b630744bd957f2dc65854d0d941f174a2e449c9926719fa2c8492893f72dea4d7cba0918328be3674ad58e53166a03940b39274ae833444cd093f5323225ecbf091a113023c54ce39a1b19fa424460e8b0b24be2f7c944961524ce4e4c9fb9961316255fc5d296e31722) (q (ReplayFast.packedGroup 6 0x597c90583ed09725bf4a0d975f2992098401f803b1ea225fc1a892e6a417671ccec94cb12fe468490599c733b2555ca65897f2cbe61cc4bd91a11ff615f4b3b98752aca25e4ce3993133b262344588f65218211e4b484f65a34255944bc816503523d944bc84eb060242d27b2cf6512f641c4cec884b0c3e671cc2b90b526fe45b48a897090f9240844768f0d2b6262eac3ad87522326764ab289792a7e671cc98901923424304273922f20625a447c088af26fe4c0a88cc8f122324684ce399d9299625fc1f6884b0ec255944bc816523f245b485a99e325b13feece399d9299625fcb2f987312f6187c8d0956512f20594c98901912fa13ac18d831d063e3fec96c8f6530ae623485a8f83048e4c04458916d2da212743ac88cb114962eece3993133b24064c5d90573179555ece399d9299625fcaab897b12fa5bf4ce38f1532626764c7e88b1338e6764a6591a1099625fc1f682ad2aca25e42a6813322564bb4c6d980eadfb671cc9899d920325bf4c328fd2a6ff55944bc99d91f064dfa78ad9c733b2532c4bf956512f2468415683ed1e2a25ec34f9a4309964f5c238988d06861534a234f15aaca25e40b291a09e5f57847975019abc240628cbd5e1232d4e1eaf09386b1fb5784c7e58bbabc262eac32d5e130c94716af091c4adfb5784b7e548babc221c44c0522fabc248babf2d5e12fc941c6af09070ab635784ad85867abc2619ac5ed5e13179532eaf094ca9fd757847f55691abc25a42a1cd5e12871415eaf09056b1935784c645031abc240c2a8ad5e12a2964c6af09930aa4b5784a92517babc245eaa9fd5e12a7e6762879d2d921e555860469560a8674d044bc91a10d3e50ca797d5251e5d558609982392ac2522a858c08d21614d06353897aa55f04b49574ebd82ca3af2a69d4d3338d4b5e4bf834325ae4682a5ec239024e52f2858c21503d167ce11c81650082132ccf959f78ac267dc4c05867b0ce42c2998d33126814e269c4965e9f733ee44c05865b0ca2602917d22f130163f6c7e8980a0e341c44c055b1ab6226029c3d38713015a46b488980a87350e44c0586790f22602c64c7df130164c64318980a2f71b5c4c04f2f93021b643ec8f2ea32f67648cb99c6abc357848d0917b326250ca8bdc97b0d4e25e275ed9c704723af282bd057130156b61ac95acaac704ccab14edb8cd203829edc0c927b543ce11c816521e63b6aa15c3f51ea250ac01c917ab3f367e4b2f53db858205bc9ed59c7acbe671acfcd9f912f5597e4bd965f1302676436498c8acbf57848d0533184720104998538992f667e435389789d7b131c0998ebd27116766cec965f30ce671c78a898112f652a44a486d12ca64684a18897d284a13ac152905508265afcd0d886330da62dcbcb827b00aa132c0b281a9025a6974d119a732cf2590c3929984a95367640549425048e50c44be91a108260a94a54831f063a5e5c13d965f2aae688cd3998d30af203340a0958521fa0832a12c97b0d4e25e2b2fcf1512fe25ecb2f91a1286225f4a1299d90826015427599bb054a5afc82a82472dd602a4123967521fa62bc0a097a8a84b55944bc59d9b3b250948d0943112fa589c27582a520aa688ccc4897b31a6436cb4a854d1ce664b47ae992ab25b09b42a683ed2342482c0b2943112fa13ac1529055325a695496e919f03ae61d2a12cf1512fe5094b2f897aa84b04ccb1391a11eba25fc4bd8f151a2250c465f8cfb12ee509458f8b0b24be44fc7768b9124a657cc9d19705214e2fcc9cb8c1d2b9a643c4be91832d2a2f7c76497b52f5a346493693c9340649bcce18f7b0c3e059427582a520aa132c69d99892a423dfcce88ba5255a4ac4c2f90cd1f5a25f2866cd9d219a4a0496a92b719524e84be2883725b26974b8f59d18d4e25eaa18d4312c4e6744b3a91a1348602a4205999912f65a54ce38f1513021b448e7894910c60ab4d0d91cd12fe15441f690eb288e6354ab3988d265e22c43759094b3a325ec34f99d1333225ec4bb87271e2a260430f96272d2a671c36891cf1292218c997d1a10996690c4bf83ed30da4cbc8799446b3a366644bd8f152cbd6666a1896272342690cccc99d130e202a412383ed055a61544bd96272d2a66648d084cb3486674415694231e2a2604054840b048e0fb41a199c710c6249c81390251f56431cc6c856724ca07344788f312b2651b4c0658558972506cd398e6f260a0dfcc2a59d1a862589c8d081650996690c4bd99991e2a2604ce882ad06860fb4c6a9695338e218cc3b9a270dae6814932984f2f923e0c99790f2b44f25ecb139695338e3c544c0892733324684ce895570af2689c15683ed31a612e4798997525d247f2c3bd627333246840b284cb34866744aab857931a661da8fec54d23f96746ce894312c4e66648d098d33486132c0b2920b30ee34ecccc8c1d214e2fcc4bd96272d2a2f7c85c93612b9a2c2c92f92891d124fdc65e93c927462e44af98ec9280a4724a90924b24de4d7c9b48f7f212161de1f6826d0a9a04ccc3b91692d4e6344c46509192f6589cb4a99c71e2a26044938c1d214e2fcc5ef90b926c257349d18b0b172257cc76497b533324684d2190911a763444b32897b2d2a671c78a8f31195230745ef8b0b172225dca128b1f214e2fcc3538fb2accb599468c950729ea3674a3492e927fd) (ReplayFast.packedGroup 4 0x5c8abf2d7e5264d45ee8bd9438aa4b5574a9292d6aabb25eca19897b0d3e4064968955d1eba4b0cc69972b265604cc0b294d3098e10ccad6970d21b655840d7854325b155769a08978a5b340640d592d92aba0284a168119243e406296bd0fd12f6406496b8fff0af225fca5e924312ee0fc41a199251e86501c2048093293208e4cf180410c3e3b6ca35897902ca4abccf99a430a8a62daa4cc69f12f53ffe96b94bd1ffe25faa5ed01912fe0fc496b934112f252f434f897aa97b52f4a4c9a43268a04b481253418d4e25ea87ec97d21fa4d044bc50fda1fa4064cfc956312fe4dc4a4590b120320ae44bd869f098e3d749b88faf21e542c685894192a2a0284b444fafb0623ebc21990faa1fb50cc4bd5563b3f2558ab44c1cd2d1243f2ab1d5632031558680c99f92ac23af29edd3db203142c680c81330472506485881cd2d514f6e9ed9830a03340644bc99c712ee59d48d09871097a12e4259857d0af2465c4bf83ed33b243ac123941b30ae44ec7a8900104c239bc7a38eb51eaa51f41dd99dd2aba3e0424799cd12fa57847dc5025a04a4c12c38d1a1338e25dc8cb987112fd4066353897ab38f671ccec90192aae0734c3391c512f663247e9555792f6555c2a898bf3175555ecec91a112f60ab426599c72aae532c4bf956512f2))) (q (ReplayFast.packedGroup 2 0x4cc687e92d720324b4499893871fa55496a92934112f15496a928f5f1fa74b5caae897b1e5e3f4ac18d32712f5549680c955d2a4a4b5c4bd98311eb24f6cb6b917b33ed4f6e80c955d25ae25ecc1893db1eba4b4499592c31e5e3facbf2897b21fa4b5c9c490192aba3d640e690571c964e1c7aa8ee50072) (q (ReplayFast.packedGroup 1 0x4cc49a08a0d086610d4a1593871e5e4c9a9a0d55d21fa4b5c4bd93311e5e4d049c39830a6834064a9292d126823d7496195ad098a50aa9a0d34112f1) (ReplayFast.packedGroup 0 0x87e943312f543f687e90192aba4b5c4bd92d12a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000080020000000000000200880200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000080020000000000000200880200004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000080020000000000000200880200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 87, 91, 101, 157, 171, 218, 231, 235, 250] 0x4000880040000000000080020000000000000200880200004a0200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
