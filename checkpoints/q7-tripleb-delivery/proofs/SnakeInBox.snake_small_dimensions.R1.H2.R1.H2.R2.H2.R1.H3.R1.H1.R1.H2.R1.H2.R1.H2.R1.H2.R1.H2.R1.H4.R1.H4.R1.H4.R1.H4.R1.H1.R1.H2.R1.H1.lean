import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1e6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe75c7250)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619431823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc758723e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233464851)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcad8e240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10e195) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf25dd256)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x117197) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c64851)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d42a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb8d6a236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd45a1246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x10e1f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdbdb024a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbdd742e6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122814)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c66891)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1101a1) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb7d68236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234467851)) (.fork (leaf 0xea1b434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc9d8c240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101df)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf15db256)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19426845)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b859) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d88a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023c4768d1)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe75c738c)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758730c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238460881)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e821) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10f195) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbc5712e0)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x12c828)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1298a2)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234467851)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x120890)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16629c51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1df)) (.fork (leaf 0xea1942a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d22c454889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3544a855)) (.fork (leaf 0xee19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x10ea1b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf4de2258)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122894)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d197) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66851)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc8589310)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb8569236)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x123896)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x121812)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf3de0258)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1181df)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xce595242)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc638a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ac3e0507b93d6171283cc9e70b5d41de4f28092a0eb27a4030507393d2017a838c9e5008541be4f28040a0db226c55f889ea0d727043de890aa0d327b405390678812044a832c84711a62262831c6fd15121bea830c5f70ea9417e1a79000a0bb1a1437d505b93ea130482cc2a70611415e08b89eca0ab33d467b90538f7e0aa44fa505199ae403c66c504f93da044c76f8118a09b27cc1788ee905f1412e4f786d314fe1b427c3c96b122940ae5a28b47204b16b404889f6a04f2f248068bcaa06b2f943488be6a0633004601902d8d4a27ba814cbf3202a2fd281bc5eb01c227c2823cbb5176628f45c44f85973a04245cf5049a0922ebc5ce8b9f207a41248209033175e3e145af8b6f17024124819903f175e3e145d88b95172e2e245be8b6d208e2d7281ecb7314722dd27c2cb9f173a2d545168b56a09341247c2903316e241045b1903d16a640e45a19037205240b48189035204e40947588eaf15a540968128ae0a04f409c5775035a06a2be2818d031160d40b68168b16a05340a45935037a06e2cd27c2d033208240fc81c903b170a2e1c5b98b7516de2d7c5b08b5516ae2d3c59e8b2f1f0a40bc8158b0f16222c2c57f8f8715f93e1658f8b191636042c7c25049a066410481f8b9917362e248228b8116de2d84823cb4d168a28945a3504597122dcc51a8b74a087410c57d900915f9410e8158afe9f0b18cc4f6503396ca404c5b35041a07e40f45a8503fa07e4104819902f20562c845918b1b161e2c445858aff1f0a2bf2820d03b166140fe81c8b3ea07b40f481d9037166540f681c8b40a0772ca48088b2aa0732cdc8058b38a06f40a48198b24a05340b48148b14a05b40c48168b04a06340d48188af6a06b40d481b8eaf1d5a2b4281bd02515bd40d68138aeca06740a48178b12a05340b48148b02a05b40c48168af4a06340c48198ead1d562b3a819d02515b940c68138aeaa05f40a48158b00a05340b48148af2a05b40b48178eab1d522b32817d02515b540b68138ae8a05740a4578902b205a3a9c7528ac8a05b409456b502ba04e2b92814d02920563aa47538acaa057409456c502995ce409e4f48ae2a04b279456a5023801229f40055021801229ec005501f801229e4005501d801229dc005501b801229cc0055019801229640055017800a28540035015800a284c0035013800a28440035011800a283c003500f80022834001500d8002282c001500b8002282400150098002281c001500793d6279c500500593d227944ff500393ce27ac4fe500193ca27a44fd4fff8016278c0044ffd801627840044ffb8016277c0044ff993b6002a7fbc9d300153fd64e8800a9fe7273c0054ff1930e002a7f7c98500153fb64c1800a9fd726040054fe991ea002a7f3c8f300153f96478800a9fc71f5c0034fe18faa001a7efc7d3000d3f763e880069fb71f3c0034fd98f9a001a7ebc7cb000d3f563e480069fa71f1c0034fd18f8a001a7e7c79f00053f363ce80029f971e6c0014fc98f32000a7e3c79500153f1634d80069f871a640034fc18d2e001a7dfc695000d3ef634980069f7719b40014fb98cd6000a7dbc66900053ed633380029f67174c0034fb18ba2001a7d7c5cf000d3eb62e680069f57172c0034fa98b32000a7d3c59700053e962ca80029f47164c0014fa18b22000a7cfc58d000d3e762c580069f3716240034f998b0e001a7cbc585000d3e562c180069f2716040034f918afe001a7c7c57d000d3e362a880029f17153c0014f898a9a000a7c3c54b00053e162a480029f07001c2a380049f03001c2a280049eff001c2a180049efb001c2a080049ef7001c29f80049ef3001c29e80049eef000c29c80009eeb000c29b80009ee7000c29a80009ee3000c29980009edf000c29880009edb000c29780009ed70024296800a9ed30024295800a9ecf0024294800a9ecb0024293800a9ec70024292800a9ec314840044f5f8a3e00227aec51b00113d6e28c80089eb314140044f578a0600227aac50100113d4e27f80089ea313f40044f4f89f600227a6c4db00113d2e26c80089e93135c0044f4789aa00227a2c41700113d0e20a80089e83104c0044f3f8822002279ec2bb00093cee15c80049e730adc0024f37856a001279ac2b300093cce15880049e630abc0024f2f855a0012796c2ab00093cae13d80009e5309e40004f2784ee0002792c27500013c8e13980009e4309c40004f1f84da002278ec16b00093c6e0b480049e33059c0024f1782ca001278ac16300093c4e0b080049e23057c0024f0f82820002786c13f00013c2e09e80009e1304ec0004f0782720002782c0bd00093c0e05d80049e0302e40024eff816e001277ec0b500093bee05980049df302c40024ef7815e001277ac0ad00093bce05580049de301f40004eef80f60002776c07900013bae03a80049dd301cc0024ee780e20012772c06f00093b8e03680049dc301ac0024edf80d2001276ec06700093b6e01980009db300c40004ed7805e000276ac02d00013b4e01580009da300a40004ecf804e0002766c02500013b2e0028023000d3b260028021000d3b1e002801f000d3b16002801d000d3b0e002801b000d3b060028019000d3afe000801700053af6000801500053aee000801300053ae6000801100053ade000800f00053ad6000800d0005) (ReplayFast.packedGroup 6 0x1e042ed869f232614543a74fa593ea27c428a850b0bba227c427838507f23e948019173061e45dc34e84cb096e1a2c8c2877b0f1e1e4454286430df206647d7864d0e0e1c0487e90070476462c501896122f1461634589ef0d3a45ec4f991850c821bec8b48faf0c9619343839007231625848a8517fa21a45fc8a75151a32245428c5d18b232e24428acd1591d0d46768ac8e84a337211c44f516ba2d627da8bcd01f14094666473840b13e944fe4f7803913e6255c89f51958bba185a876c69d0d1643b28c8c9bf137628128a6c9ef0db61b9436a513fa2e23b44767913f0f021e448c7513f93de44fc3519171015204348c0803913e600ec8c286cf229a1f9c4a1513fa30245c489f803700723ba401d8ed11da63b347679011201227e48c891950f0246628cac0a9021a45ec4f789f3230a447c7e086710cf219f434f89f1231e06640e781c309d627dc2d290030f4e1f8c3ff5191815204348bd89ef231227d48c8838507fa0c3c8bb84cb0bba464c8ca8911232e401c7d79186a27344e48bc91998f22463a8c3d1870c8146564f791950f221b6437191230d9d465689d91852329465e4f98fdd1fc21ff28cac9ef0db61b9436751218b4644828c9c7610d3e1e048b69061109e450a8c8c0a922f627bc8c590071f5e169c2d489f7231a27c48c78791230a447c0a68199039e13ac0e1518f93e208c45279112a31b1d842ed8616a31727cc7e88fd30ff9462689c917913e21e440cc9112a2f71814305917b230f2a1432151858c061824320518393e6433c3ef8800a29726fc3c389dc9f8327bc3678fc10d993f0e7e189ee9fb73ec47ed51498d5a25128bdc6050c1619027edcfdb200d45168a289eea30345c44f7803913e6460401b803b007227cc4f7917122f627e47688ecf229244648a55181a21a453c8bfc3fd13e945f68a3913913e145ee8b8810d015227bc01c89f3006e00ec7688ecf223222dc4f891250ee208c43c8917913ea0ff48a7517991ce15dc89d517793ea130418751758bae166a7e1cfc51f861b2a8b9c9f509920c3a8b8ca2b13d93f6e4f98fdb1fbe1ff28b7c5e90fba185c4008faf219d45b62f4889ea2d70d8452f83629fb73ec47ed516993de1c0433886d4a2cf1a7c3b991658e061bea8b1c7030e0e28128b0ce2708e238a28afc9ef0dba1b9c367515d9ce213b4739515b93e61ffc55c87fca2b33a0480f8e82a2af1f8c42787a30f41455601b9025014e27b44f7803913e600ec7688ecf116e44d489289f10ee2066411751538d1e242a89dd13b13d945268048ecd006e00ec01c89f3229227c44f78ee920223b4c75b8515228e27d445b85dd11be449444e889f0c361f8c428864720060e1418784c10992132c34587910d3a1bec38086c1200e43744c6915192163f5c4895149a23227ba8a2cfbd1f7e1b2a89fc03913e6029c4f6914f13de00e44f980a713da44fc8a289f122920ff44fa514f916e177446f9140a29b27b437086df2275452e45b9123224945268a3910d92ae1a8c88651478a2a22dc3ee912ea28b00dc81289ef007227cc01d9118a27327b42bb9138a2871c943919002a2831f9c44e5131909a44c289fc0a713da00dc81289ef007227cc01d8ed11d9e22dc88c912513e21dc40cc822ea27b27cc411895d100144ee31d8a8f0c7944e64f687810bb618ea89bc7210e3e400a89ac7610bb61852899c5e30c2943d63518948a25322dc894876121e944c64259002a25f1774896c8db113944ae3798aa10de943e687c89f2a25327c41189057224f1dc4892c615151e184a891c9f10ee24382890c9ef13e6447c33986792006401c3f187a30ffd447e4f786cd15421b2a88ec44114be110a7edcfdb200d446e4fa88151572204a88cc76121e9445e4f886ad0ea5445611889f0a22708b44f8511190a21c842f1859aa21f211c46988a2a21b25cc3ef8940a2171e043a75109909e400a883c9f52206298c18651058fce2502881c31113e9440680f8506a1ff27c412e8236a1fb08dc4f850fb93de1d8435690f2a1f31f6c87bc7a70ffd43d645b85e90c2943ce4f7856312ae1b32878c2c5057e4002877c43d088a3c642369004a18b0b3c86250eda01a1c64339866ea1d727e438c90e9935a2642873c15103cd439634586f2a1c7403433986a90cdd43860cc8236a1bf0e741cc9004a1bb1a7486150db934e25844ec50d9a04625dc4df89dca1af27e44d089bb21a5435640b8ab51035434e4cb89f8a1a327e45558998a19f209440f9006a19b27044fc50cb9196235450250c790da431a864c8af114e2812863c86f200d43161649000a1871a2c33750c18dfa2a7437b50bf8242048c80250bd94a61ca285dc1e7148a078a85cc81913e942de4fb885f1fb6218285ac0a703ba13e44c750b386960d2480050b1862e0c7480250af9d463aca828d05119c542b68288ce0a157414466f50a9a0a23372853d05119b540a68148bfea14b40a45fe50a3a0522fea850d02917f1427e8148bf6a06b40d45f8509da06a2fba84dd03517d9426681a8beaa12f40d45f45027a04e2f5284ad02717a5424e8138bd0a123409c5e7508fa04e2f32846d0491789422e8198b6ea11340cc5b65087a0662daa842d03316d1420e81f8b4ca07340e459e5081a0722cea81dd03b165d40be81d8b2ca0872c7c821902f162141fe8218b0ca0fb)) (q (ReplayFast.packedGroup 6 0x245291dce2708ee38a291cc5d90ab2154a91bc8430b4a166a91ac69101521ccc0ee5233867a48c641389f2a45f4394801522d9faa3f44914522b8dee3efc7cf9006a45327dc9148ac510c548a642e89f69f7f1bcc7df86f6a44f0cfc19a9004a44b1e2434486f2a44713dc90f9221a3ba027c802521f82aa477a90ecd9b1b3a448444189f6a43727e44c78ac5132d417e1a6905ea4333bcc77b81c2a42f24fc5548946a42b27d4858900524270144883521193f227044c74f3187123cc41c7520f8d9e27ba906c9f50812482e02b8308a41327b431f91e7240f192480351f793e607ac0f681f1200a0cc48fb8a02a40b066c0ce9000a40327cc17c904d088a10f479d9200a40726a44cc52019e3240128ffc4a7095a280a8fed0bf200a00fc08251fb89c607c40e251f982b607728fbc9f3094e0ccc17c51f5833a01fa8f9c7ef0fea400a8f8c46d08de40128f7c0cb019e40028f6c9f5061e0c4c50e919913d947ae4188833200d47a64fb88611566218a8f3c9ed0c7e3eb431d51e5a1620bca8f1c22f0472295c3aa51e190be27da8efc1ed03c947760ee81e31e26476e0f79004a3b3255c4ad828d05e1475e32b86591409475648f891b1232247480386510ca628128e9ce27124238a28e8c87f110a401a8e7d0b1220547360e18a21038d472e259895913e547264f680a301b204628e3c8cd11b228128abc05d0af627d28dfc65d0cbe2812886c5a50c2944264289108a2e327c435387230e993b4e3f190029dd327bc01c89f31dd23b4c7669171221a27bc8df91411d9a45c48ab803913e63ba4769914713ea123c186510da21a27d418689570d4625d44a251c3909e470a8e2ce7909f239ea7e6c9f31f9a470e3f1889aa28327c43b09140a383177445251bf9d9e3b347729171232e27b45148116a37b178c428889aa2bb39c4739915d135e27da8ddc73b0e6e28128d1c4c1234545ee37d8a850df145a64f7869d0d16185c8b48647234e45ea8dcc9f10efe1c743a851b78ec21d328dac87910ea401a8d9c78122fd46c63f2893ea28327c434f85db0f021d3a8b8d171007227cc8a0917122ae00e44f983bf227d45068a089f4a35f13ac1ae51ad924624a4502517193de3b3c7668ee522e227b408e8fc304d227c43b0869f0bd21d3a8b7c30d13e9455e01c89f313de255c7668ed30072455c8b789f51dd20c344f789f312fe1f9c87a519391ba464a8d5cc3718953f3e63f81f3190145be01b803b1d9e3b34772916f22ae465c01c89f3116e3b444f7918912ae3f3c3518fc0a3531a7487251a78c9619348c851a591b622928d1c2a70629468631386350c35467e3d38862a32f046c4f65157a2ae27e28a8c86513ed3ede7d18fb720053f3e4f987dd0bba200430b8647219d3f364f98fcd1f9e1ffa8bcc59d2221461611789f0a0f713840e3513988fa280a7d5c64b0e1a1e5a8c1c90f156a244a8a0c5dd228145ee489890b1fae401a8a0d19907fa22dc8a050f98d4e19d43375157a2de00e44f98ee51d9a3b3c8ab89f521f227c47e1919907fa22dc2ee9140a3271e3c4ee50f9a2ae27d47678ed113de46247728ecd22de00e44f990090d3e43e48cc83fd232543e64f68fc3023a09a42f4874ea2ef397480e8e5ea2af3b3c76889ef231245bc01c8ee500763b34804915713de27cc808917721f227bc4f9895713e627bc8cc85770f02176c8bd869f1f8222dc8c150f992ae27cc8cc913f13e240944f7911f080229c445b90f922b627dc7d58f7f0cf219f489c8fa10526463c0cc84eb20f20d7c0e185b106e2074429d85c720f53eae4f988b71f56460a8bbc9ef13da3f0c08e826913e21a7c2f4874ea2af27bc7688ecf22ae27c48bb87711fb6448a8bbcecf1d9a3b948b7915713e23f0c01c89f3006e00ec45b9124a3131d843b891231fb627c289fc8b7227d3eae8cc8fab231204448c75193916e464a8bdcfab1f5e19127edca51045d3f0e4f682570239455e4f7803913e600dc01d9118a243366c1cf8d9ca2ab389c714892f1262401a894c11d13d945be4f7803913e6255c76991711dd23b348b79103220e414c4fa830d12fe44a47678037007227cc45b915513de3b9401d90111da2402489391211d9e3b347729171224e3b4c774916f220644a401b803913e622dc4f7803b20221d8434f918d0f023f047d7900722ae27e2890c9f1231e075c0e7822f0ee2447c89085dd0c2e05340e18faf13f227cc27589f7107626bc7e18fdb200e1eb44325157a0a6402475c906122ae450a8b7cecf1da200e44f989ef006e00ec894895722dd43e68ad89ef13e616a42d290f90f5a45ec80390030e021a74368517ba2b627cc2d4917aa24f27b45148116a2df45bc4f880a9231e28a44f6857711b6096c89d517b8b4a43e43d690030ce2401a890c9f3116e169c890516f93e622dc4f787610d3e3f048b751299d9e00dc01c89f322e222dc4f78ee500763b44766912922f6449a8b9cd6f1b05449e4f88a2903ae27b4893822e9f4b378c80d8de4a2fb25cc4a4519d9cfa46728bdc037007600e44f9911913dd3d7e4f6825d022d45163dc89109f873f0c8a28910a2ff1d842ed86ad22861d5289fc7dd225d46064fa84c9061945c601c8ee900763b447698ecd1d9e404480491712302466489f89f913de27cc8bf8f5f015204348cc917b13de27cc8be8fa50ec2) (q (ReplayFast.packedGroup 6 0x403c924524593de1c1492253a1a0160304050807ea51b26ac9465237a01648da9cfd00924714e7680580a500fd475680591f4a407480c4fc51df82a2477a8ebc9191236475c8ea539ba01a05bc0ac8142a733408c4ee510d8bc244328c9d023232545d68059174a2471d848915111a01644428a5d02322953e1e151829f054a3e1c4fa539788c611940ee50e193e208fc87050c3a01a430a86ed00d21b9494e06a900b01460d140d19252a72b131481184030a1e148a9c9c617151a18729c8c89b152e228a9c7c9f1230a291c119538d87b6408425685090a39449e8939196a7171d3c4f85389a02602fa9c3c6d513dd4e161ae89f6a707403c3d05381a02e1f629bfc81313e94df6810851ca6f71d444f853798e9a27c29bbd0130ba94dd643189f6a1b3236486c5373a01e09f29b8c0a913d6170a9b7c86113ed4db6808858ea037406c47b536b900e27ca9b4c80513e5435686a89f4a6cf20744fa5365902a27d29b1c81713e94d868068142a6bf0d6c4fb535d86be27da9adc36113ed4d661b289f6a6af0d8c4fb5355a01601fa9a9c2f113e54d468048034a69f0bbc4f9534da02e0af29a5d01502d94d2680e84dca68f404403b5345a01a19ba9a1d01904dd4d0618589f4a67f0be44f9533d85ee27ca99dc2f313e54ce636889eea66f1b4c4f753358ffa27ca999c6cd13dd4cc63ff89f2a65f40844ec532d900627ca995c31313e94ca618489f4a64f264c4fc5325932e27e2991d02313b94c864c789f8a63f1d4c4f8531d933227e298dc99513f14c664c889f8a62f04544f65315822627b2989c23313e14c4611a89f0a61f19044f6530da016166a985c63b13d94c2631f89eca07b1d3c4f852778e9627c296bd0230a45424e84992d7177a411c5d98bb5177e193c4f68b9f17462e3493b8b73206e2dd281ccb730bf62dd296bd2d720722e7c5ce903d20722e7496b930924ee2e3c5bb908524b240ac840902f24e641fc5848a19161540f65c48b8d207a49da984cb7301922dd2983c199260b095c11c51b59b3646d46ce530393e21d345538750a60327c43b09170a5ff22c42f4906ca5fb0b4c16c9000a5f727e44e1871d24354be606e80d720014bde2b1918ca5eb226455d889ea0ef409483b52f393da098c02a8112a5e330c43848c32a5df12ac8e5896d22914bb61a090df06cd4bae2109000a5d3408c2888522a5cf04644f652e5a0121f842ba8552a0bb1c0482e52e3a1823efc3829006a5c321ec4408a04a5bf27d4184830d05323bac80252dd92da4b6e4a28abd127949ce9398b1ca07340e45d3515da2ba39da96cd15d1ce94b5e81c8ba8a05740ac5a45259a4b22d6296ac963128947de0f781ed13e6401414491f705f14b4e053826303b94b4640089f2a587038c0d192c2a59f071452081c8a59b133425d8a02a597394c4b78e54a58f052c96352c985ce42c416f814b08764b1e78e81c6a58b352c18f8d4ca587402c1a59252a58331fc39a8c80a57f366c4388d9ca57b49e420792bb8c72045295cc8b72386226c3f490029f97226c7e591e0a56f413c80252b593e60bc479982f2a5671fec16a889aa563405c80252af997a49e465d52ad991a323c63f8c8118e6295463552ab9a96209c6a652a990fa2812953c2f513e54a9645988ad13e60b0c17852a38f021d2a950d00f0686492294fc5f70e954a76265897d13e94a6e4f982f92533285c17a5297851a0d7294ac28d13ed4a4e4fb90df252327dc1a083d706c94a3e4d389a114094a364d689b113ee0a3421e528b93ea0b042029214a513432444f528792e647cc49e5285851a13ac21e5283851211b42205281814e13dc0ee527f83d6079293ec7eb0aba1ffa93dc6a90d5e400a93cc78504b627c2846c68f0de53e164b690e4a08b0ec443889f6a06715dc2bc9041861e27d281fc6bd0d7e400a824d0090aa5422635c86b32005422e41e88392005409e4f690571456047281ac39b072e280a814cd4b065e3532821c89d1586226293ad275208640a481a909517c6409c8459089209240fc8209033178a2ecc5e38b73208a3e145ba8bb50c022d1a7c2cb4d16c23e145ba8b73176a2ecc5aa8b57020e18844f64f8596de2d745b68b83172a3e145d55089a1122df484690471721422e846904721162e545d69049178d410e8188c0ca4eb303c60f503ba062302a84ad095207640e45d6927521162e5a81dcbc320722e9c5ce8b9f17822ed451f8bb2a07349d45c98b91208a49de8438b78a4eb421c8448b7ea10f421c93a9277207240ec9399042a4ef40ac5a55275a4b22d6a939d27313da2c6c2bc8b18a4e72c648ab8b1aa4e3332480c8ccaa4df340c80b8d04a4db34443fd8d12a4d749ac4f68dd7081e3752935cdd52332375a934ce492396392a8aed15d13f1420e74990211d29499e74d90231d39422e8448b83211649648208b5ea1134224933902b2105499e92c8b5ca4cb07bc0e29263811a22c44fb5261a212400c3f68898a4bf1064877525d93f244dc92dd109131d49665aa80a916ad495e5d98bb50cb6195480352559a8a35646ad8d4b1a9a34fc5368d34a4a7021c03f52518ab218528cdc8672335493e4fc89971332213c89b524da00e492e8099004a4930a7c169827ca48f27e441d9202a48b157c36a52438d0a1be2920d00f058e0a0c13e523f928a2b0449f523d925e) (ReplayFast.packedGroup 6 0x78aa50d003291a4122a4fc94b128d52763ae949b8d3e1d52a4cc9f705160e649ac54978e4a51fca3d9142a92b05ec0be905ea6f749dc551937aa92716e43238644a923156c824548f83da0544a2c548d8d6a1ac4801548ba3ae51842af9392a91302a4053930aa90f100406383d0a90b259c38386f6a907095411c5481a6fe4d8c7e9922aa8ff1aac3539002a8fb43043838703232151ee2ae9048a8f3107420d9000a8830d3c0669440a8ef4cec52e933ca8eb07bc04f81e0a8874be4a2154738b52191c30c54718bee22c42d486470ec21862a37c75d28db1ab43aa546b848e280aa34c4f92641519e0c8819521bd519611f80d3033208e2a31d001240a4aa2a30c91d123e401a9d4c5b52751517e0ba89ef205a46daa2ed27904aa4deaa2dc9f7051a10f42228f19252551660f28a2f03cd515e2769318a8ab1ab44a88948a87b0b2c068943ca8a71eac9d552eb883e4baaa28c7750eb24e2aa27c28126e551361519372a8970a149b9544982ae4d82a23c08f2709511606f944388020f42a20c0a501064752a1fc9f913524c62a1ec03d02f24d42a1dc2db05ba4002a1cc7f9113150dea1b88b307d627daa1bc8b913e550d614887b113e550ce6d48dab2242363c6b88d7aa86327c434f875d263d50be4f886b50bfe49daa16c83128570c7c4f950db916a40843b590daa85338ac83f54279c063872a12ce031c2d40ae6fa8dcb2055508e6d08db4a8434eec6c8541f9aee3642a0ecd771b15506e6a88d66a83349b469d54179a4a34ea937cd251a8142a6854926ea4e349c49375415990a326aa09cc8519414ec69d78c6ea773316c63750a798b631d2847d08f189540c68188c2aa147305461553bda06230929e3cc1518494f269e28e2d279238529e2d26b27923862935d26b278a4f1c6fb526ba4d638129e2d3c320564f146e653c3a7824f0c6db53c1a77e4f046d153bfa7764efc6c653bba7764ef46bc53bba55e4eec6b452afa0aa4abc6a95055a4da415469e526da4da42a485190a719d949b69368d26a1534edc85493b919654ede9da93b719394ed69d993b5190d4ece9d793b318e14ebe9d793b118b94ebe84793af1899423e84b908f1871425e8189097184d40c684f9031182d504675b8eb52012015c87880349f571d9c80c8faaa81f4664474540da016032c04281a700fd493619f8829105e0cd49265179a01616dc8bc50f9a01a1c8c87c540b8f261722a04c9d711d9501e4eb8664a80b27544dc540393aa198a8aec26b00c9420e1358046a4d3134c02250878a2e0252849d093210d49668498ba324b249a45dd509fa126427c8418ba4a2ef45dc8ae53d3a2ee4f4a9e7d3cf27a550067128e38a7ff388c71c53fd9c4a38da9fdce231c6d4fe66fe8e10a7ef37f470753f59b8240ba9f9cd991b5d4fc66cb8daea7df36646d653ed9b2e36b29f5cd6f1b094fa66a38d5ca7cf35246ae53e59a92357a9f1d0911a6141466539050a7c332a482853df98fa32429eecc7b19214f6e63e8c92a7b3314c633509598aa31a293ad2751885421e5d1909ea127424c8438b7aa1272ddc5c750af9d1642ba84ece89215d42967458e8ea0773a2474753d7a7ae30b293ad3d724ea30ba850d0a118314f5e9eb903b214a4274849909517c14f5e8508c1ca7ab428460d50af9d1a42ba8acce7f22b14576737915ca7a739b48ae52d99cd64b629e8ce6925b145de7239176a79f39148bb52739c8649ca9e6ce4124e541fe71f907ea79738f483f53c99c0249ae9e38df2a05f374c81750819ba242027d2cdcf1f4a49ac6ee4fa59f4a37aa9e3d3c5278e37249358dd8a78f3e946f353c59b664f0e6cf93c19b124efe6ba93bd9aca4eee6a792af9a7241569368d22a12333cc848509999e2426284dccef213549be67590a2a4db429c936926f19d2415467c526fa4de341a936d26d1a29414665c9050a15b32dc85650ab996a42aa938ccb12151429e9dc90a724e232bc9578cbea4e349c466653b999324ede64193b598da4ece62c93b198924ebe61a908f9846425e8188c12a13f2ee492c5031a4d240c484f909717b62edc8475031a0623012934cba121072ddc5c5508596164212933cb09210942be857926721063a62933d2671d4142be857926921063a5a934d2671d3d45de8bb8e5b24d239428bbd1771cc949ce9398e5924d2393a939d1771cc541fe83f8e5724d2393283fd1771cc140be817926b1bc140be7d28deea10342049358ddea1033e946f6502ba05649ac6ed502b9f4a37a2848d09120564154680502ba4de343a848d26d1a39426684c909120aa33fa848d26f1a1942669368d1aa137426c84c905519f942669378d0aa13749b468c50a3a146426c82a8cfaa13749bc68450a3a4da345a828d05121464abc66350a3a4e23352856d0ad21464abc66250a3a4e2334a855d0ab21464abc66150a3a4e23342854d0a921464abc66050a3a4e2333a850d0a12146424c5ef909aa14340c46045259a4b2428484c909117b949668188c06a10b421492c902b210240bc83f9272a75b19dc38c9344a333466420789eca47349ec8f990030ae648e28fad00b014247d2954d00d02e2055c0a1521d9b36367490e92a8a47b1ed491e53aba01e1fb43dc87a0a753402c2d0859aa4871c0492153a7a04227629d2c9f10f024a7a9d1c9ab136226b494a8444a493)))) (q (q (ReplayFast.packedGroup 6 0xe22903c647240d57fe4f9828d09564d4a927c9f91386493aafec7dd2bf722dc44e55f983823c5c0e255f793e60a1c99f55f58aee4c22af9c3430546513aaf8c9ef0cfe254499955ef8f025272af6c7f12bc557ae2559284abd327e44e1898ea8f717cc355857328f5579e93c877d03c94cf64f9934f14ce4cf2af2c9f72bca4d7aaccc9f7011e566427595e594de4e12af1c8db0bee2262885c5f72215578680a9006aa9727dc4d6954aa94b52944f955dfa86a53e49c155dd93e217a498154d9a59653629e2d56d1be24214a7b926727894fd6ab693f4a05737c4ab6902aa8534b2ca1453cba5964f2a935d2671be255b484294f724d638727d2d56d1f494f5693393d4a4e353dc938526da4ce53dc842926d1a81426ea7b909aa76b499c84293b519414266a7b9098a7c753dc9f150a1a4ce4282818d08524ce40c29ebd26727ad4eee84294f724ce4eec6c55055a4ce53dc8429054a1534214a7b926721515066842926729ee50629d8d267210a4ec29d9d267210a4eca9dfd08529ee499c9df52afa10a499ca7b92af1acd4ef6842926727794ede9339085276d576e8429267276a326a847d267210a423a84bd267210a425a84fd267210a427a849d267210a424a9d7d267210a4ebc63a53d9aad24f6284ad5692129508693394f7210a50829e7d2cb279d45de9659176a7a74b2c9e95273a59649ca9e6d2cb27994fe66f893f8a7ef37c49fb5081aada4202817d56d1b8640baaeccdf11bf1575e6f88dfaabab17842f29002aba7231c9975435a86a0a4c4fb55d182b64d82ae7c9f104ae4382ae6c5f110a22262ae5d00120be0a8c1c455c98ebe56d2ae3c16f02e64002ae2c9f7051a0f5c1a09384a5474a8c4f855c393e24c4451d90fcab83176435c9490ab7f05ec0be9000ab7b3f3c64655bb93da3df42b59208ab5727bc922855f0e0a56aaadcc4a11c7556de80394610f6a2442adac7810d6e1d52ad9c7b92a0956c64208843200556be4e195ad93524c9aad5ca99241d49366a5924d1a9955264589548ab5327cc01e9476ab4f27d42bb897b26fd569693c878903c5568e63f8201190156861d183ab1405567e4f9831d007e4cf2acec96d1289566e16382cd200156664fb808f09d64d7aa64c9f90e3a27149904f9393ea25cc7c994c8ab2f2ed43278bb2a4b327dc6b9912124b1565627b815d03bd46e64f8871d13e246e43bf8aa30e95564e4f8817504aa4c42ac8c9f104ae0314989558fa10a499c84b92f12355563645885e71135562e18c831b1405562646988a4ab0f27d40f781ed242a5616858829b2655560ea1a8359204a4782ac0c7e92aff22b444d557d811207bc0e4557b8e2e06a4abcc25521f955de69b89f51ab2356cabad2c51a7e55ce68f8d28aae335546ab92c51a3e505aab7d2cb1c42549ca0093d3279a55ae8ac93d1233a55aaa7cc7db0fc2400aa6fc95729bd3fae7f58fef122549d68cc88db265155a69338c0f2ad249d2933cbd7029a2f62842c9ef210a159493354f7a9ee53e44fb556d9b8e54cc6e2556b9d2242baab4d0a127ad559e2f885bd2619559626084a2aac701347749350aac30f8c1f68a02aabf50dc1ec9390aabb270c4cd555b8bea15c482455598f46555e3d993829faf3f5c489555587b20f42aa9c5f10bea400aaa8d0030d1a438aaa7ca8b0c2d5536325864d1409552e4fb94352a9316ac8f0554793da401c2b69208aa8b3ba40259350aa8716f48ba55418ed2158c892553f92ae43d2a9ec9f102ea54ee12e918eaa6b0a14a9a553993ea25cc2bb937eaa6f4b447ec9330aa6b0a849b95533aa6623241f589f2aa6723144fb4f999f3a3e6430955318e021a1437a4fd79fae242aa76d4ed26d554be1929004aa5b129450154e393e20954a71552b8e02401aa94c7030ded549e7198e3522c2384c70d55258f4a4e0aa91d2f11875548625884e526f949666bd90479b1e3692849d093208e4962a8fcd552a3b34a469f516b93ee022c1ce916aaa37366c1d78d9caa33535422255178d0a244c7e286faaa2b381c70d551393da54460539314aa1f40ec84e54efa11a1a3ca77550d98621c2c619550b98ae317aa05d40b11dd542693d94f2a3a3366c8e88d9caa0f255c49f4fb1a2a23ec48f055058f4e4e0aa81c24f04c25352a80c2d705a24002a7fc1a5034e4002a7ec1a103464002a7dcd8f1ae635eaa7ccce50526339aa7bcce5286a339aa6ac46b29a953d6121823d140553ce3389344a9e31a3c4b6908d29df3e4437d54ed95064da2a75c57713d953a69a29002a9cf27b412e9314a457364c6d44f939efa3de47c9922aa9cb27c412e94e382ea444a7a3cf4714053e5e9998f97266d53864a689551409537e93d893ea9bb25b484654db9c3e38ca822d045200953669e793cd22b24f4481d919d2139535e4b89322a9ab11a450154d384be280aa68c25713d9533e4ab86a312da2502a66c69d0d42400aa65cc5f18e553264fa856f12e642e2a63c957298b4b44558932ca987157480154c1a01e400aa5fc5a326193e7e2b092d11f3e483a987c9ed0c8e16ec98754bd8b7e4c32a5dc4b7094552e64608563296f16ac3b48614a96b1d84a4d54b3a5a652bca58c691121552be27b815d25a552b64f680df04ae4c52a55c82d10562812a54c0cd01a24002a53c75d28fe1d52a52d435051e27daa51c1e11486) (ReplayFast.packedGroup 6 0x17e44f65643a20e590aa52cf711eda1fe4b5d55df9eee47ccaef94a527055da64b6953eaecf4bf480092eb2d2557262ed95c8aecb145411f80d302ea520a8a2c7b9228a2a7c48a576387fa4664204974f13d954d616883492a6958560729628a88f27dc2759446a73325c49cc4f0b9e165852addcf7b2b7556ce3ed95b2ab5b56b44fc55058fca541291fc4ab239627bc356923ea8a351444f8576193f226a44c851d5868a029404391d4aebf106c151944aa4fb49f44f9575d89de26daae0c7eb2b8155467bb9550aeb70b2421195f2acf315c4b3c54bd909252f2bacc829244e20bcaf052e58aba4b92b1cc4812c715d5e20f8343050a4922b4dd69b13e15d560d380e3069e4e72a62d4c513e554861f39520aea7106c1a682a324814dee9bd89f0aea31c5433986a7268951dea3b89f2a8a720e4a295079a04a41e2a91d52321474f5485151118b4a1704888574f9162177444f574d93da026c973574b9d8e3b0486f57498d221a3c12b81e6ae8f1fe43fb9002ae8b270498e519793da465c51b9316ad9f27b412e96ceae8712c42578a02ae8326b498d4f499e92280ab9fc71726315cf625b84c52e4d56be89b95aeae77156430b573980b24ca2b9bc9a913f15cd62f497338efa1c74a5a57319b7a4202b97c5770de55cb64b68fbeae5705ccb94c05926a15c9e120823b14055c964f989570ac64cc2b91c0e520015c862b1856526a55c7ea9b9006ae3b20dc4fc55c18ae25702b8dc25502ae079ab8ccfd7200d5c5eac5933eae2b1c1437c571384ae42eaa78c7b729e2401ab88c55520915c3e20283d0ae1b038c9aa570b93da095c06f840525cd55467b98f6f0e225542b84c0d501b64002b83c56526655c164f692e71436465a9fad3f527ed5c0e8ed962cae031f9c4f95233adba48cc50156ff9162227a894c9ed25ce28748944ef79de63bdc0e256fd92d65152b7dcda52df357646dc8fa4adef27c47648ec1207a4de493c8aad01364772b70c7612dc14ace7648ec123b6026ca5156ad85865ab495956f5825e193c4f656f39dfe3c140e256f19df63c040e256ef9d923b0412b91dcaddb186453f861aaa571c14a9556eb8efe1d52b74d437116222dc4fb935f051a27ca7e2cfc5200d5b9e5da8bb3025e565c4f656e58fe2236c44c56cd9df65b32b71c9b3265d5b8681e8aad26f15b7e3f896aaa467352c9198d4cadbb35346a5832906725b6e4fa92ab13e55b666a58a6d1a9948ce919832d13e9508ea11902aadaf27c481e937924f22ab40f156d5ac563b4e3f48ed2ada7474c70d96d19bfe381ab67c05b262d5b3678081c2ad9727d446d857726c54c2e4f688db26155b2646d96c791622292b62c9f124ee2a4498f56c38d6625b44a256c18fee2262b5fc5ed16ea424c5cf8b9d2b2e03145c4909ead7b27b412b92e6ad7725b4844893cad7327bc2b1877126655ade79c90049dfb070477e81c6ad6b31cc64456b39c664f32b58d1c71139495692a9576ad5f236c4f656298bda58a2887d0651526443ab56c8ad13e55aae4518a93113155264d69548ad5355244fb56a78fee4e0a9ccc78f2731476e0f691daad4b21144249002ad1305f475a82cf007a5a22b51c9f309560a2416796a1807a4d4ab4fc4eb0516497ab4bc5f72d2d54b6254952cad3b27d4161905aab0322b441d95812386400ab4dd3111466444ab4cc1a926415a5e42388d725e95a564fa904114c245ba8c3d18713d95a4e14f834328955a463b4967ead1f2704901568d84ae07c427880a703c55a2e06d9350aaff20ecabf5689a00247bc9a856878aea5a1635096838ab24122b40d19911b6413a972c6a125c959fe45b85630c2d59f641d967b9162226a99ed437116e4cf2b3cc6a1273d47e627b91f8acef0354b375675849208fc885d10b13e144e67138e29247644e2b17d62f113159ce4f992a714b64ceab38c3ad220147964f984ab23c95916b2284ab13e54a5ea1b88b7116227cc94b89f6acdf028c9aa563988fe40144979638acdb50dc44f566babae382ab34d1c311361fa48a15667850e4012b32d33f254e1594a1b8614acc7296c9ad56618bfe17f4801565f93ee0a2cb29565da62a28c498b565b8d224d8294ed29d0982270448a529993e612ac16190b125324802b2cc38f14c20e32b2bc7ed2bc5595614c9004aca727dc9ac8a2326b959461459004ac9f055c0ee564d80b64602ac3d19911ae561c4f65645ac8a27cab25d053054e592648a8a9d121d591e0289126ac8b51dc01f91f6ac8745bc881929d20a6242ab20c89f20da47b2b1fc71d1386266ab1ed011075240128f2c9f3058647928cfc9f7115a467ab1dc149038158e68089006ac6f27cc1469200ac6b1eec9c15633899227d2b18d06511a658be3f99260ac5b079451481e0ac5717a4b14c8b71135589e4f9803f2c4b0fa4aff561f913250e4b0f562392da5872b10c7f92c3f1fdc8a1561d8fce54fab0dc9571291585e93c877d2c2d58664bd906aa86350c44f85617814e0772b0acf072551584e4fa9041265647b450e92f50bee27b288cc563223150c63be9430ac23029c98b4ef5a0ae3bd498a560f8bfe4422b04d609209e3cc4802560d9a6a27d46aa8d5725563484a0b54bd8be252f2b05c9c3264158264f68121013a4b9ab03c77b2a51581625294baaaab0d0406983fd2aa9580e2049601814e)) (q (ReplayFast.packedGroup 6 0xe4451783929fa73f4c7f09648a9230b0c3fd949113e5635662b8fcf18be5ad2c69cfd51fc65922c68d6491fc24d92c67c3e9313963364f885153079535e46e94d6b19727d4204805b31914e0e2f498b0ad4b400cb529382b19327d426482c32651631e06d92eaa553052495458c5ae8e24f2c61c9f509920b549945037a3b6079a84fd09f20732dcc5ba9039206e27b27e2cc6118e63f127eecfd11fba5922c60d08b2721606e053981ab17f57646a158bd8f0625e499158bb8fca1fac80158b9a00202941c458b7a16207e4ac558b58296070a84fd09f2126565c5cf58b393e6156c3f488b726d162c63b0903cb15f5c8c1fe9854b15b05d4a4158aba4f21d0c8c758a9aeda1cfcbc258a78d7a4d12c52c911156e244ac51d435051a5522c50cee51dd64a9ac4fcee31dba4a9ac4ec9f7051a5662941c2892506290422257a387a65e8aaf0c3a910fe5782c4dd005051643bab00c4f72c01625e2f39490aca3594486f98972009626615384f72c05625e8f8934ca44f352c9138d4cb12b029cc415893aede22dcb1488a501be5abac48d0ab1912327abaccd4b2eb23532c47d76f286e0eec836588d86864002c45c9732f9a27bac44cf0d03b9621eb7c8e06b10b554cb725883871229bc1c5586fb0de4c82c40d2592df161fea929006b0fb1ee4c3a587b8d1e245ac3cc9f104ae0664ae158779dd6465aaa4d54913ed3bfe9c28eff26b13e969eb8fa524ce53dc84293c11b7542ae9eb90aaa7874f5c9e15271a7ae49c2856d3d721594f869eb93e0a0a34f5c8285055a7ae4152a0cd3d728314abe9eb92aeb0eb270cbd4587393ee40944d691e0b0e30efc1e48388b0df2aac98e56c98bba5b22c36c5dd116e2292c35c1a523f15786af09004b0d30a5c9b95867a86e1fc48975865a5d612ac251586393e20954889586181ba01549a8585f93ea236ca40585d93da616e05396bcb0b30d1c41f89f6b0af0574233544d9dde3bc41c4543ba0be4004a1d944cb0ab0f5c1a083d0b0a744248069766b0a323042b18614a4ab351492a584f86820d1c83650e993f220ec87454e793da016ca73584d93f2211c990584b829611bc2215849a57e361aa85cc8d255a4b04a85584793da016c813584589d60702c21d43707ba0fa444d9841907627dac1fc5712fc55c562b79714b07b27c4ac98a3329c560ee6a5882f1a993f167e78c889f2f3e5c7e29336b07354ac8255837915a1f7445154318e1e50c2c1ac44d1c2560ce7178e3123a637fca1257e59c4e38a449897e4b063352c6a690292a5d60be3ac8763140960b62b787050ded60ae3818707219560a638b95eeb04f095c0f18f1303b960960f681c6b047071c0e1976d3043409430a4f199e321112c0fd2790df63f5ca95581d8ae25e72c0dc25703b960667b78f730d3a19d434494e8b02f27b404d82571f86605678081e2b027026cb77581183e207ac501580f813644a2bfbc7f92fed60363f388ad2721602e0f681552c5960264fa932b143a4102c03c94b12ca2522c02c7190e36400ac01c7570ee61d52c00cd4b23d63532bffc9f5099e016c99457fd8d1a4d12bfdc7e72afd5fe6389955cafef17d4bc857f592da12144a252c9942e4b2495357f393f25e9c99057f189de4c92bf7d45903da4882bccd79914fe51cabf6c0a708020e229edd3db13f15fae328865722a94f5e656976d19554fe69fc93d72fd230a29ebd3d7187d5fa66188c3314963082bf3cd631ac20d1c41f89f6afcb389cb1c8e28afc71794a4857e19f36401a7ddc69f2ce93e9e7d38fbb20055f7e2779324afbb27c435b96c4afb749e40cc8238afb327cc255828326a55f5e3f3896d129e2522beac5ef0be6400abe9c9f500b6101499457d18b4a4c32be7d00523b60234b79d6f12de63bdc9c457cd928e2a9449e57cb8a2a05d411c57c993da100482757c793e60f5c146904caf8b24247095115a4f2095ca7586f69fb727c47ed9114acf7422cb3d57c393924c8abe0c7a721164e0abdfd76f22122262a41c199290551b63bf85db28d95ef62ed8754af7736946d392bf1b0e5072bdcc97321e95ede4f8823f23de4612bdad7a7233229c4b5557b392da54ac35186feaf6325b489557af80b249d2bd6c9ef0e0219ec99b51578af2455c4f657aba04a1872bd4c68f12da242abd3c347107627da9cfcf71273d5e968f99686af470f6c50157a193e208fc0699184af3f052c21d579d8f124232bcdd77d2e3d5e662d486470c355e5e0e38a2703914f6e41d93daaf2b27c406f953caf27064c0cb90deaf23211c46b8898a73f49ec9cf578f98fe07f4640578d93ee4d5c5139358af174664b4e57898fee1fe489b578792da43d2bc2c9f1230a28dc98853db93525de29efd3df27b631fc6408c7714aa31aabc1c34706824bd2bc0c8ad10762292bbfc7f9127d5df630b8faf0c295dee4bd91a8aef327e498c8aaf263955e64f881752af14e6e0a4939aa13727b45ce90392125575e4f6905f08023cc495b558791a6561a8f1d1e326f140be81795d6a7ef40bc9fb50aba156426a9fcd3d71881575eaeb93f8aeef575c70650919f4a36846dd53c3a05653dc84292672785426684c94f7212234cabbad0991a5d576684c8d2c9f4b3e94aec50819b7e4202b91c0e32e455dce2b286d4aee340dc2ef89ecaedf40dc2fd89ecaedb1dc44f7576ba06e) (q (ReplayFast.packedGroup 6 0x3f48ed92ceb31b27bc4f695b513ea13244b686a30f021c8c392979933125d1c8bf529db1765da28bfc7812cf245fca92c7b32a49654eca99720b2d320ec836561b8fbe586ac0bc1f103d6605c4f9546d8e3a51b29e4d45903e24f22b1fc0ef26a553964fc883b13f226a44f78951099227d4247896d29ca1324cac89f4a9cb27b420094e50d5a5154b1f87ef32d264ec0538185295a4de29e4c9f328b207acc0bd7a332813d3e2ac977ca66f1c7c9a2c689268964f64f7856312ae3f02bd6c9ef0d462544bd65987ae421852cc5c96d091e124c248848513f2662c4e089ef0d4620dc246961d330e64f498e89f313ea0534520814b133e2694a5d84c5248a111499b98a5323a22944a688d73056432c4f69773270e4064953935332c20c1485883bb1e9e11f4b7b981727924a72cc5c9c1106e26a498e5989a0ba401c2b592e2b30f1fc4ac453d19c6a4f42cc2c7b510524d92bd2cf6d2f4953964f880df29c9660e9039392b14b1a1449898a4b30327c43569378b2ff27bc382855f241d53d69bc89f32536031418c94f523c54cde4f989ef090a124449a9333266e159438092a7218e0c7c8589013200e3f743db9381925e4e02cbec83b2cfa5e24aae4f959f2a1862cb7cf2f32dd65ee79891dcaa3f34dc4fa89f31a424b14a8f597991621852ab5d2732ad553f607294fcab2727c40cc9592b2ef546c80299759b360ea46ce55719a6e27d46958d3f2ae165ce4719322a55f20d49575971a38e2292b1ecd9b1b3a546cb1e91d0aa871694aa1596f9e720e2acb6d361039a071acb5c4f9240565a696984f92405659ec089458b21331fcc848c80b2cb5d1ccb1c8d711495c4681f9711200565864f997a331e1657e9038618b2bb1004a88595b82aa4d2acacc7f12d91655e9c998e13263642cc988618b2ab417c924595387ae42daca8d6ed13dd64d634789129dd33ba4c9a563391b658ccb96c62b240e18b4b96594f9b360e946ce507f924e24b4502536793ea42e45439366a7930c0418290b120263bd493c94f0ad531eacb54556d925e401aab7c829200d4f069dd8da72df2381ca93956b24e660cc933d42327ae42168908d70a9ef2eccb7398a120093e1e8298911153e3e1aa87ce093066549c9e8d27327a64f448ac919d2a1d60ce7098e1b306540ae9e8919c9e934d4c9538f3f1e913e96262958aa07320d446b974eb20f13bc4d4843ca0e7455c83957e7afce641c81c8fa4a7875f9c81c990727854f5ebf39039320e4f5c81594f7210a499c9e08db4a38b4714ab7558fb20e40e4ac754d9a38a53629e2d90720725f9c9eb93c4a5975f9cc83903927ae4b2c9338df12ada53dc84293c920fd49aebf3990720724f5c935541bafce506a936d90720724f5c93653b5a072641c9da53ebafce4faa8b9d7e722e540c681c9030a7775f9c81c990727ae4eea854d907207242a2a0cd039320e50629d8d039320e4ec29d9d039320e4eca9dfd7e7320e40e49eb93bea77b40e49de53b7a072641c9db55dba072641caed508fa072641c8475097a072425a849d039212546aec8391aaa75f641c81c93aea7b3641c9ec5569b20e55a46298c68a8435f9cc83903927ae50828acd1c522b146768e2919cb29b5f9c6b5594bb20e3142ca4d907189d651ebf38d6cae1b0264040970cb28b13bc98c5943aec210f2ca0d33f209a3cec8ed593f93e612fc8f897a3209964f64e0931d240613bc21e593b8e461c948f9903f12914abe3f892aeb2731a3448559378f7a2452c9ac04926a15c5ebd19716b267026c98b5931aa664d4ac97c25302565d32c96c14f26c14abe45885e92b113d4e2f487549e8f11047a3843d1ea6110282ad9072fce40e482a941b32224abaab5d1c527a655aac95d435253564a64fc883b287d649e46d87f1113960be467982eb24b15dc4b986f6a827504c85559238d221bcac90c9f913565cfac8fc149308964764b68948b2373c5ca2c55f593da236cafa59199e7a3c7480259178efe1c3ca3756b79e063bacb5b5915880e4b5ac89c15d28b1617e8f3985eae8327e441d9740a39f251449e8abd0fe2473c4f959119a6a5b6469b5095b20e314484a52ad98f24ab2c87d0cf23d627d426082d5054e0ff4995564dac9a27d2bc9c9572291519ea33979320696436a4687810ea9642e30c8a810c39642610081fd2009641e622819f188d56f66358c772b7950b66a5942d1a9964162228a410881640e3489458b20304cc33058ff82664c5ac7ed1db259d621e70d8da5310d63ee14192f8b1f31e044f658f78db21b7c7eb52e5a5ca450ac7ad66b1c3d63ce3f687f3200563c6c7093529f533ea44fc56a187d25a82c77d0df26b963b635b92dcb1d755343b3967eb1d327c412b97092625636e1f498dab1cf50549384fa99f524c72c72c9f3200a00fc8f258e39dd259cac70c56513dd50360528345281962c6161958b140612dc99558d99e2a3c74a2c58b3851a4cfac6dc03f05f53ea67d4884f31b662cc41d89f71fa6067c80b89ef299a0a3425598d91f7225b47eb58d9a212179cc6c8559058625b4ba38fd72c3a4124b3c86eb22ae27b40538409316227b48cb97493142476ac58d8b113e1637e2f387f32d0d6376a0e9422b1b75aec4b697471f723f5ac6cc9f512f61ed43f98575217162ce7e98fdd316644247dc896d1fad635e3da90b89fc3) (ReplayFast.packedGroup 6 0x6552b2dc96d13de27e48f1876113e2067c247849331525db498889ed2f3209543519279091a1244242956533121dbcb76864d2cb62624c838fdd31a60524bb39374acb7124c247848d09221214ab286a3033e25b47d490b7137626fcbb391630292596acaad9552e455af60a49360acb7596c37d5299ae8e59f2ca1c25701be444a9e4c5592b61478e8f1819f03324c0a84dc09d025a0e8c9c451e393de478c84d89f932d24f24247930301be20ec24684850926650cb998257231d650e98180df014e095c983946903c665140d69942b2770274a3496eea79327e4248909b091e478ccb493c901be1214249993b253216a406f8401014e095cb5e94650caa655ac9dc48f09264f2484d89f923c665a44f7993b2d0e54fc557871d30fa5e14bd09960aa7f27e48f19969213664ec24793c901be20eca9f8493315627bcb4386a312da095c8c791432c3653943dc905d1f2661facb0c241047612fc25a89f9092220ec4f786a3091a12144b6961b21ea2544c82846b263a6584c9f990727260274b7a95a1035a06d49c453c993de478c4fc909b32d264ecb4386a312da27c4980938b2b621dcc87a894d12aa65c44dd899f263964ee249848f12da24d43f7993b13e2037c9e451e3a3c6067c0cc9302a3c727d44fc91e313f220ec4fa89f922fe27d4262909b13de1a8c4fc84850922124c24789351e9227e484d998b13de27e44f893010e4a5d1a7a4d7fb0ff21fdcbc489f3228627c4bc2963f2d1a08ec1208f492b161594a919664a2ff54fcb3e51e3a3c659f48f189f92606426c4f784850922124c24780df22fe4a64b85973304ae463a8bfc0df13f2124c247848d09221214ab284c913de1a8c4b6917f2e66270c347981f231d45fe4fc8491091e037c41d8493090a13244f7896d2e16095c8bf8781231d478e4fc93030926123c2468491090a1314a5d909b13de1a8c8f197fb107650fc80985a929ea270c90d54f593e65a34053946929ea609c8589664a87f27e48f197fb126a4c0c249848f091a12442429565213627bc351896d287e65f44e1868f320e3f5c8798912a87f20ec2468491090a24d44f786a3328a27cc0539469287e5bbcc13843d21620534b8350f3829a3e5ab83d707254d478e4f786a313f24c0c249848f2136037c8f1823b0922123c41d8935092612342429565098a52ec4f786a312da6514a1f843d320a0534879933332c25a3423e89c3326954fe249848f0922121484d89f913de54fc06f93c125325c2c38e8257231d4f062648493091e123424884852aca27bc4b686a32a7e037cc55905d13f245fcb858aaf0d1e53bcb8c5299a8e608fc983570b81be5a340538257260e5c2ca32973d026e3d04b909392a2ff1a8ccc4917f2793095c8c7553f93f2124c247848d09221214ab284c5297627bc351896d13e24e2cb99945524f21dcc3c1953f21ea6414053981731b24f24b6b869109f23f5c489931d126224b4277990729c205349229007202616a4329929932ad662e06f8493091e095c8c787250e465d1a84dc9f91076426ac7bd8f72a5566368b186f8b0fb61f489b54e5891a121424884b9098e062c0c494e52792641284dd09b32b227b2a91cfb72665426e4fc883b12da27bc4fc86a313da45044fa84c90926123c2468491090a55940cc8c0f21424fe484a994b2136548cca48c6527be4bc461093c72356318495693e11a6e565c5ce998d1b625fec9c8903913e6348449a87f90fee227c6c392c527c64fa4ccb8c97194642b4aec8d431ab2651c9f5963f17125e64cc98c6b1f9e3f149d88c9f282a42ac938951f282e6534a0d8d811afa364c6c793f328665cc4817998b13da665c64b980518ae27bc351997f1c2627b4acb8b9d25e2303c5c49799277645546d393fb2df25ddc70f93c12f5a4744a118e672a1d4f066ff8e672781662eca2943f087a053486e93332e8e15942d292370c4e64c2b1fc23f230a03ccb1f5997a28656d2cc6c9ed13ea66344f7896d2c3a25b44f789f90926123c2468491090a5e8426294bb2282665c242848d091e124c24889f92aca5e844f7979913e6662c4f786a312a226a4bd695ab323a401ca3087f90fee654acc5d905098a52ec26491410d4625b4c0b998b1f761fdc87a88a5331e40942d592cf047666449c995252c653eee2648493091e123424884852aca662ca5d84c5320a605c4f789f922823eecbd086a312da3d1c81285ab259e08ecccc83fd0926123c2468491090a559426294bb13de1a8c4b689350ff25d1c7db868b33364ccc4978fd72e42658448884f9076a3d5c8298392b33727bc2d49838b33343d4b3c894d12aa400c7db868b248a45a4b9086c7077662ac37d4f4793e65e8430a96650ab25c842b28f3f05fa0c1480183b507760f6c9a89373201a4614800823b273a06d47a35997a87e64147dd9945087a4c649089321029a269486e974721ea22944a688cf234e46449c99019332166562af86492725664e4e187890d1e3f5ccc4599187fa5c842b29961076a4a9c2788f5705fa0e4acc7c61532ae1b1c316862b0ded3eee4f997a12016169430a96652e42159479f82fd060a0ed41dd83db26a24dcc8c29001047605247a359538f5e24147db99530c2966364f689f913de56d43928723253a27e44f789ed2b6a1c5c248848513ea27cccc683dd1f76567c94d9353062e))))) (q (q (q (ReplayFast.packedGroup 6 0x535ac54c19f3151625e3f49896afeb472cbfa5431a86227c2bb9c14d2ee554d620d9534a8f71f84a3d4f0b9e1a3c2aa82c8412a095d7e1a1975ea0fb414c83e57bbaf764962782cf0532313e2e7c58fa6a7634ec49385711adf2507c6d2564793da048cb2354db9b523694a6d53a181064e82a8bc9cd2a2d41fe83f8e28a0af014409990569f1f57547c79710b42b028498a51f5810e47d29e0c09727815b8e46196e2abb7576c9385a13811a4e22cdad9b51c4d64ce4f696f5326568468ed81e49f8b3224a09592fb25e27b27aacf551f8942aec4f98a1224d6706ce091daa76b4ed48555a0f81be4c1ad06c8d7113d4da69b48abd266964fe1e6993eb41748d443554f18bc6179c80156df91a65b7aa8bd51729e14eb634593acb2e71e3ccb95a0990de4dd2a0ad1ab214d4ec69d88fcf2829681e4d2931ca3831f9c46b91c0b2cb22c42ee9964a5b34f3496c5a05aade507ad01c9cd0f765ea2823d047210165366ab994cb31f17f4ba34f55b3f232227adcf5b1eaa280aae9c9530eda574aa8fd51f331d46765da813317654b668bb93cb22b24b64852919d215d59ee7b9967ab403229c46688a2b3ff097411c59fd842649dacfdc7ad103e4da2a1fc135287d6726ce489ecb3f34b0463559ebb3d649c2925ce271c524554240847f249567de92b9418acbb59744f653678f6a4d9acfac26326294dc67d69370b3e73f9c7fc862d281d67c623f8444a53f1dfc94f59efaeee387acf6d8e10c2967aecd29414b3d3095c834556f9a4227cc4fa8d37258a48dac1dcd4b1a9a60ecab7560d8f72569a7cacf950c2958e64989638adb36534b6c960cb3cf34fcce659e5825a280acf1cfcf1911678645687e71135677e6cd8d9d074a0eb450159dda1124b6acedcca32159676604692ecb06b60d422c9904abc30ebcaf059d798766522c5cd05f3171675618b95f6b3a711542249904b3a358f4a1159cf813e07a2ce6cd553299672e4fc89ad0e364c62ce4c26320d1671e04490b0b38b5dbcbfd59c393f2270c89b921ab3830cc4c0859bfa78e46aab3dc5e32cf566f66bd8d8eab9f27c406295ceb3770c5c9a659b9949a077acdbc19b02ae4b4acdad4e51c5166ce38e96c4b3634be4b3759afa3563182cd6c09f294566ae829890ab35323fc47e91e0b34f1e04b9759a5a3564ee2cd1d1a72725668678a81e0b33f366c6ce951b2bc1667634389312305666e96c919ca587029496159999a5634faaf0c8852bc148be844922eb247648c0f04f47a772639ab19cd3f1b1e66466aa998fb29a35ea7ddcd4b064a3532ab8d5713299654e8c8899aa9df53bcb8c591d93ea0a6418b9102af5b327c85553c181024d52c9ac08120095c1e0539826a1e727e44e19789243565f68e58944a9eb27e4c0290e8a87f04dc501581f814e4bcab85c08101324d52cc5d98b13f159963f8988aaa47139c501598ba34e55347a4c99f263941d68ab9074a2ff0a7c9b9571793e60b04b8b593f87764d4ac3fd51f32994ede9db9270ae33545cb8c4f938152461aa6cc0d701464c52a6dd3f721024fecb3594db29b1539623f8481200954ee4f880df2a7551ae122946aa10b49e43be9617149a029c0ef57bb9afa363cbdd90851b496586bea90030ae64122b0dc6ad2c355fe64d697f8acb700f4a08565d814e5972a9fc0c5047e4c1aa0dc8ad0fce2292a0cd41920aa506cc68d2c51a3d46861ef937ca46f505ca0d523981a60314bb796e513d94546c1586fa9fa33f547e89150a6cf20a49b354f1939a53c4bd44f8593e60f749a952498f5e2412b9fc9f9135a5cfaa1dc7e7129152168649970b24b1384ac5595581da03ac9a94f1fa2263c7c8c2550f84a64c52854c7f11291478e8f190a90bd227c2854c19923c617a4247849323c617744f6977104ae444a7bec5ab135a42da8f1c8b123c5664e4f886ad0e2e4de2b1fd3d7277e361c95f9422a7a3384c70498331c364f4284ad48f244165a604d90049f5326ec98e51e393de478c3b089f1033227e47d499691a6e27bc8f18761192e303c85093f9212a652c3b48c5718c64f7c82897fb1a424f8c4fa89f3258a4fa42648c2118524bc461d994918be4ab465190ad2bb2350c6ac994727d6124c247848d09221214ab28e132cfa24ec6d889f12eda25b498897852c7e49e44f68b9d17125e6482e95972072664ccc493b3275e361c6358f7d19163f3c8e89155193e42a482a93bb27da42aca119571329a36046be8d931b1e36a46d297312df240bcbbb93fb1c3e399ca874fa993f220ec7d4577b8aee5deac3ec69122553ea68f18fa913de1d840cc89f09f5327bc7d486a330fa478c3b089f10ede29fcbb689f9091a124c247896d26225e148c297a124f227b407180e52f3265542bb9925290a44aca9586912d7a50ecb91905f201e49247c287b52472169491b96ed2342469cc68595581ca123424289f52632641c0a499549f5327bc8f184c913ea123c3b0979532b227b2c3ec9ef23c61d844f8976d13f21234249848f12da067cc549311230a5e844f6927901c60394bcc987d10862104562898d24f609547d484c1287654fc4fa587d93de478c3b089f1033e123c24998a913da61f44f791e30ec227c40cf848f09265db4988918501ca1da4bd080e3091a596ac3ed95913e954fe80692389f533ea4cc4565bacb6409496781cd2d7a) (ReplayFast.packedGroup 6 0x27e4a54883b2e7e6494d45842908560a2497f9a8eb51727e4a549a6eb51f09540cc948f099269b4d479221200a0c6c18c84f509e25c9c77e592593f252a441d980d13e552a697d94ed1e4e27e4a1a84c9084210a421594a9107663ecc928289228205d412a851503325c8c11c948f04760904cac9a8f34da488427a84f12b1564962ed876113e659fc3f389f30ac622c44fc883b30da4cc446e896112ba662ad47c4c934da5a548ed900500b2070c04092eaad3b476c0e14f2d87fa016c053826325f2047aa54d4ed085610a421083fd1e4e27e42649765288252a49759a6900b2558cd3b91db107663ec8e6819f0bee1e049bd54d9ae8e5152790c4f5322953b64fc84c929da20ec79094ed0bee27e441d84c929b21d84ba792ff1e5a69b48ed969d00b24aa414186ad2002481480580a5351e1c8c94c5a8f8eaa1dfca3494a2ad3b1324a6c89f929da20ec97f9a6d2e9e3cb42fb967d2ec65a54994969d05c2414c3569aa1351e1c8c3929298b51f132435687610bee6a3c98f8755044a1dfcc929a8a9e4327b402d840933921d8497f85e926523c84954970922e2518c3929298a8c71d84aee58fb93f21c5cd30c9ad26316496a4784f9244151ae8ed948f200a488404484f509e251ac96752658bee49e4132825127165db493284e7324949962fb84c934ca5bccd3695e320da1f7493256f3a3b65bcc80254d993f253b441d980d13e553b61fe94ed350a27b402d99c904c6536405393170ec25dac4fc94ad2602698495498fab49f27b4c999a4eb4c327b406e84c900b669dc131943513e6614446085630b4a185cd30993302663c84802946325f153b626494ed14ba6a8c8a0585789ee615aa76c9f929da1c943919435352d53b635694ecb55f07540ec81c6a9db27e4a1a84c929da4c644d2899f355e6a8cbb291cb14ba486c4f987611182158c4df920f25ee6ab499a5aaf8ec24c7ad56cff12a994aa60cd92a8b0af0a9cc2b5aaba002481495454ed907627e2a1ed441287a40029bcc76126f169864f997d334c253e4a7657bd8ec25ef2d54d8f32d916a9e8e681c3204a6142d51c17535456a962ed931f28be6a8e28a84a2a6f357549bc5aa1a4f20954d495a9f83da07bcc725a99917e6a62d4ed199080a45b2d4dd47b2b66450ab47c9f9106e5a3ad4cc9a5265d6a5e4f988c134cd6a56279826527296a4e3b085db27156a464a68948b51f128c0ba9980b51b16ac88c5a6982f269a2a76d4ed13e56a2e49b86ed12156a260ff81fb20096a1e0a881e8b50b27b402d826334e9518e0a29462b507522c8eb85a92dd96a06ba388a4ade70224b794fb79f6e4782b7ec7f12df94996a1b926534ca6392d3fc38306fa4ca2d3ed1572d2969ee1b4836b26513cce0a590049e5b3cb479991ecad6b317cb5a97acb4f3428c97899d6b4ef3cb47998314b01f27b4090980eb4cb07b4d3254f38d0653cad3ac9ed08125972d39da6d244169c64679288b4df1ab42fb876126024a64392931eb4db014cd35c31d2d2968564f6817902e2400497c9a14b4d305c48005a6793e6158c4ab98bb266169960a591cca87b0164a1e5a6387fa0f42d30c05b080a5f4c4138314b4bf27b4090974ca63f4de454a931eb4bb1d7cd2dc5e926f1696664490acb4af40fc96d5a55922a2a7c4885a5383ee4d2ad28cefd2009693e0999004b49b3564ca352c1b1ce4b04d0b5267a776499a955d2ab1a4141f67eb907cb49720ec4fc5a49a0a62442d23c2d122fd679e4fa8d37258a679ad22c77d0d6e68fad21c8d513961e2c9915a41a7824002a75d4eb261558ce6949632a343139c8d050a5a14a42bad1fc75f1ea545768ae83f6b47b26b44fc53b593ea1ef447095a6b3f3504ccfc93b4b47715d4bf157eda0a61ef4bf651a58bee4692d1ccda5210168debdd9080b0bf27d44f6878111b6617ad1ad7751a8553a61f29810a91b5234a745a33872e6042d04c5a9341146fe5da91bf1765653669b89f51a56653469f8d1f258a6732b57d76f2e125abc4505a31935227e284ec68f1fad64de4e09936a07740ec84e5a2f93e21c5c3af95dcb45b1a1448659ffae1267fad15c5a523c168a68ab86f8ae1f0b04b874f459e8a280ad13d093278d68966ac994ab44702849aa5a21a0722e7a93fc24b24fd536e6ca941f29b5687e7048e1b1c6a4f348bb90a5215e666c9e591611c5d687668f994cb3431694b6a5a1bb436476ccd09004b4373cf414c838ab3c7315c62f90a733c568666ca8da8ae0b029cb825417a5f24bcaca6d26f339a65349558d37282d685e62b93b31f9e639ace0d811066e6702c5bd8b703ee562a938cec92133026c8ee57c18fc63ddcbe0546d8ec251b2b3dcf6d2cf560667bb871f30314e6e20e81a127355a2675c8eb72d114f869f09098a0a3414484c53e3a7c24f8a9f5d05127c542968ac90a4a077456481d5947b28e4faa7d3d9471b01652eca38d7ea7f34fe4ca550ad994a42b2ca4cc3d329162c6c5889f4b15f0b04c574f8785463e1ac49c7dd312552462f39490ac2b40248849614b40f681c4fc5367a6ce27d2a6cd4d913d94a7e94f89f0b23320eccac561b92d6586abd2cf6f2f495a86b5089f2b07f1ad4c1f52598bee60a29cfcf6d273d5e2e46d978aa22b095488a55df9eea577ab4fcec91d8a5a7abb2c1992ec960d6c1a8e12acb7030cb2d54d78f1e)) (q (ReplayFast.packedGroup 6 0x4e4287dc14d21f5605e4fc88472421510e1a09442a38322dc42391c0b00727b402d9126b09b27e44e0984caca75e9c1cc9652b00f1adcc03980314095896b1289f2b5a327c4b9194ff30c566862868513140569be0db81ab2f0956464f8823f03325642a09cc5718d63f3c7a351aba13e4f5461499d7278e46accf18c5727663f3ca095ac59d823b0c762928aa4cb56fca9f54eda9da0b0c4f982d50ff617a4abf89f8b51754bc14d9340a9db27e4a76883b31f5517646085630c2553b64fc94ed0992517441d9a8b13da016c2f4826324ca107c2108a7525f669d43b088b125fe6a74d62964d34de1d844f6805b13f220eccd091712e126722d37c9f3063a476cce480a72e124c5cd37819f291e69cc8589a4f09e213d40958efb2726562cd6892ceb4df1d84cc0526593f26a2c4f685e900b6517441d84c9255222c497f9a9d2652672414f97090d5a696c980872525316aee0a5846f087d6a2e356945d0bee27e441d84c935166aecb3e88b125fe5d8cd50926513e669bc0cc87f734e61fe4a355a6f93f25174d37546ba28651a2932d16d0ec217dcb3f96690c5a5ef2d45d45d13f220eca769a8b13e612aca31929b25f649940cf9a8b13e653b4255929b063a0c5c97d9463063251acd2d5265863a0c6418b926528d7066412a946aa4cb4994a355a8ba8ba17dc4fc883b33c15176a2e89ed00b653b4d459ab533924aa497c5a8b883e6a2aa2ec6ad07fa27e4a2e87250e46067cc0b92fb254665144f994ed35aa1d8453a84c93542523ccac84f9137e26ec9ca9a7320524e4c325864d33596566cac89f928ba1c943919aa9302e126c24b9959263a13bc97d9aa107fa51740cf994513e6108420f84c91f7669cc27884f535825c8cd479483048208ec0da958b2eaa4e9cb4a5ac1a8ba27e4cac931d133e269439287230ec26b549c594510f0e5d1c4589a81119e6b02a1ec4e122014e9e02c92eab5832814a709ac0b2b320ec4fc545db28a6b5435689f924360ff497d84f90ec251744f984c9263e0664d39883b32b16516ca292a30ec26b542b1939313f223049d3883b2879651635692a313f2605c90d876135aa158c9c98421083e614441d9319134a469c4ae994528be409498f81992eaa5c8c87d998325d6053480b956323b66a9ac0bd2a335aa1d844fc94ed09924bec1fe9817033e1c8c3929aa513e612ac3569aa328a26a8481e948f0f0e480c27c89bb272a40a49c9864d335a69ca901d4ed35aa4a8c3b09aa513e612ac97d84c9354627e4356903d302e067cd5094510e4a1c8c41d9203320a6a5497d89f30f0e27e43569aa107fa1d84d03931d133e641c0a699571f7669b48ed94590d225d1c45888a5119e53845028feb20954ce63488910b35b53848f9896b129169cea478fbb34e540a64f985652e424a9c1ed90b1205266b2cabc9f9133e27cc8f9896b12922534a70998b117a234430b99570aca214c99c92a6b54b27e4c0b92a335aa1d842b188c127264e9cc0b94ed35aa4a8c954876130a2158c9c99aa5287961b6769986ca74f262439287230ec21ab44ab93a7317625244b191a6a87b27e439287230d5a255cd0398bb263a25244cf896312d25532d52dab5204a27e439287230ec22104ad8947f20124004baa903d0c521faca4b58178ec21324c0b89f909926b549518761243661442b188c112ae4e4cd4c91a710764c6442c86ad354a12ac9078ff12669605e4f984ab0d5a6a92d4ac9f309566a540ae8469089e605c0f252a3a546107c210943d254627e4d5e83fd28824bac804805935be26348a19a9b2f82630ad6fdad52eca1e049bd543da87a27cad5ed2a3084227e490d944125d64024d5e52a3a9da4aa495189f3356a50f2951d76525526b544fc94ed0d5a6ad41fe94412002402402c961b3186414ca82914325455f0682997c0b5bb16a430f5adbb4ca5bcad6cc781296946862548509048e4682d6bc14b359210ead6ad76b0bee27b402d99c8b5a7158c9075abda286403c39195b13536541482983fd28826af4c615ad19eba5c82d67c149239954be197952eb59b55bca0e5963906a658ad65ce1f27a13c6678c843cb58b6b14b265ac99e363c540c74f59885e3d648e65083a1060fdad63d16f358b3cbc99459a1b3424462d2dc76134b56b0e2f4945eb38f27cc94d9a89239a4b3c0a599c6b583258c4a45abf862e5a52d5ec05920014e36274938cb5771dfc38e97bcb573481cb765ab7a2864c62d5ac34d348d3eee18b8fbab56745cc9f65ab191a663cc45256e392be5b8ad56c5a52dd96a5e18b91daa8c7129c18d929ab5130c5c18e9a88a0530c6cce058b7a3b60c9cc085a998ec66a62a69c24d29a56a26d4498b69f770a649954f9f9f3e27caca6d9cd329a3eec814990931cd4ce618f901a9f7b3ef499c5a77a04a44d2a54d5372fc1660e2ed87611f82660a8ffd58b23fe4cfacc1c761330553b64fc94ed0ff60b5416189f3107658aaa76c9f9099253b479394a913da016c2049a7728c620ecc929a97084210a421592fb014e098cce493172ed65c2497f9a6d355a067ca4796cd20096a5e4fc883b13da102402d89f3115a4becd4280a704c6672498b976b0ec259fcb349a4f28d26a5ad56c76133016a5e0a881ed03bd518ea5494ed1e4e6a2e4f6805b08424be4ce4592593f21c5c87453c9a79252daa54d2fb29da) (q (ReplayFast.packedGroup 6 0x51f44a282150496096481089a52c0a662ab4cc4ef1126223cd9b87f90fee45a4b5f89ed12da1fc44fa87e713e622441e583cf07761fecbb7903101a6038cb4c96ed0c9a635481880d309de2544d8f9a312bee1a8c4a258d5b1aa24d449d84ab33c613bc4f998a3347a6b82cf1d5f7134a267ccf182832e4656fc0a4956526c24e642218691256a5532cf1c99f134a13bc21e814d20964e648b158d5aede034cb76864b0c9a13bc4f983cb077663544cf86a32732678ac6ac9f7366a0a3404686a332fa4802cc5d03513ed4ad64938912b3c753844a255f793ee27ccd9a808d051a12acc5995f72f8e6b8c85891db2eda49560a581c6a06327c498086ad22864de2b5fc0df13e21ab4d2d914313f145a63fb87f913f245a407280e328f225b406980df13da223cd9b976f173a038c07296bf13f2224c1e783bb2062034c06f89ed2ede5bb4325864d01c603944df89bb29c24bac3518944a0634bacb76931d09de384c5c493d52b2e40c49fc95690fe227d43f389f3258a34dc69087f70ff21fec71d925512a225346ff9321033e5e24c02914318d6315c64b8fcf18c64f7463b93eb191a4fa4ced95d91a863564ca399e318d6399c4a88dff12aa25348e586470c924554acb89f513e61594363972123b24ad499d8c33181e50d4215842513ee35c49ba831d06360c64ceb958f3316476cc6a94132046071cbd6956f2ae25c9c6be967129b63d446cd59e38c2a1b146198c0f33ae563c8c999e2a4ab1a8c4a2516993e2450c8b450ad863a51dacf1ce672dda192432391550fe21f9c69087f70ff24c8498e9789300a450ccf18c97215a504cbd695d92ade55c46948d7d24aa651c7fb89a513ee35cc89094da9fef399caa6998b1fee35cc9bd5b3d92da2512d9bc9f9366e45a47d189f10e465d1ad9dc29f248145a64f8869f34b55b0e8588f92b56f6adc4fc564f86e60dd499089c304aa593a7c9c9f52206287c9955b37a04a0f2c1dd9b37366a1f9c4f95b378b4a6cdc3f889f507961f9cba389f3201a5c8c1419a46b66f038c07292eb366d6ce63b7932eb66f6cdc3f880d301be0f2c1e083bb2ede6ce42d29747201a5c8c79485a52e8e27d44f690251122223c4498f9313f23c9c3f389f30ff6269420d96c312da06648e5894d267e4134b90831723b64b3cbb6999522d13e4e98e84f913f227b4b6189bf138225344aa998b1f260e22d9cc7e713e640941e583bb36696cde2d1974721da27e2d9ac9f7051a46ba9bdcd9d29b563e606980c713e263e49bd57e393de27c43b0856312ae422439191432baa5f8c8af938ab6675db43b09312afbb27c43c091432fb96a962029aa4aad738bc733956ab6635db4ac950459b3a546c8224f3993de1d84b909332abef27dc14395f71e725e32a23c9f7051a511ad96c9f505aa6cb2d97d4ff260957c64f787692be166cecd989f0b65b1324be95b2b93da101402d8ef4b5e713acd7955098d025422d94c08d03854cb6540932cafc71fac81f97e2b64f095ca7f9112b64b17dcd91c8db20854d6e046839d26b53f7e4fa84cf00b6630cbff5961a3320ff497a5b058bb66c142ac9260b60b6c14c79884f32c1471680095c700b2063ac59c9f3095662cab68ce672eee5a3cb6891c49fab3f547ef9364aa0f1ab4a835b2192d61fc4be6542b9ef23dec8f5942ab63f26ac4fc5b1d833205bc0a49448b6374664200889cb633609c8025b17b3ae4bc44f759bf984227bc60792f1337d6c564398877140958d63d49634aacf1c84ab35b13a86e22dc99f5b1193f21c4c4e190d2b61f25b4b0e50c38e46430a877d005051243baa14d42528516c369d797acb617255cbdc5b09a04a023c88c5b079b4e5be2d82d8f32bc56c0e02c9766b60360248b7805100ae401414a9000b50f07b4d435affa86e41b2d7ed77d2a556bee7728edd262d638e4f990c531c64002d7cc9f10bd24c04d2d872525716bdec059214b5eb4314b1b5af3850a10f2b29c83b13ee0a2cb2959c183da07bcce0833306764012d78c9f530164014858829b30116bbe41d974eaccf50dc4fb90df2cc64d649319666b5db27cc18b829935da236c8f65aeda08622744fb94372bed6bae1909810b5d357b435e86bf22116b9e801910927556b9641d92feaa9327dc41d9548b5c74e149a9902533d96b8677f9200a5b3384c7048e1b306638d496c57818fba5e02c61ca6526815f06878917eb53725b44a258c1ae8e6302d6fd00121e26af29a2c71126896af6ae39728acc727dcb31935caa17317cade8c792a1557ee3f395fa9df31a4434781dca32f3b1c760809d21be0e3a779cef3232e3c0c77d935c9de73bcc77c935c9fd716ac4588618b2af27d446987f10f7a4dfad06c5dd34196a568ab857720b5480e1468366b54b27b480092f900ae3bd2cadd00523b6656ad53c9f5054e0ff4bff80a32a013d568f99960a75f427c9ea8c2933ae31849d78f552355517e4fc883b2631539e4f6840501be539acfcd3b333f1576e63595daa0ff41fc71359f593da0284cfa510d91824432d55d2eb35554e9e2d4945cb51f27d49a08a6b22056b064fc91092631536eca593ef29b54d560439354b35b4bc44f7502983a6073498a53959e3a3c540ef560b93f21c74b05595993e60f5caff4f3189f2029c7985ad58e3a4c82ca2d35d30b24d749af96e9076a226a951d8590682) (ReplayFast.packedGroup 6 0x4dc2792c7250e465d1ad6cc9f9371a22c411382232ed65e64d6c86ad2ed63c94d9b876113f220ec3c090612cf254948a15ad99e4a03940719b3735b25dac4fc91a513ea3c94d9b83cb36396b663c0869f35b259e4a959143201e4004b5e869112da1bea8d2c83b11626b94d9b91a4b63b53b4d8e97232a0e6dcc4f94f2593f259f43fc87f723656e36dc6883b13f16e1e047991f2ecd6e36dc6976b01a667844f989ef0d5a12ac8e59044b7131dd48305b8db71a034c4fc99c5107603144f69b8913ea083c11180cf01966e1cc7d8f25044e03144f6822313de0524b5e992d28921ab4abe869121624a6c3c0896d05125ec437d900522ae1c2401f934701d251da792d0011e4a655494d92cf063a6a5adc6c0d313f203144f69b8913ea083c1119b872ed66e34dc580ed30861fe43fb914336e647bcdb6963ab717089c11180cf01a6032c06289ed370e6e344fc99c510766e244fa976b3716052480082831d7d6e2e4f79b8b0d5a13bc7f99b6d2c9e1d0c39287232c3e26ecba388cf272222bcdb991ef2d7a5124348896d22c61beadc6c9f9107663eadc5c2270446083c0e081c71dfa6554075828328ee47bc8588f132d796e263f89b24b70f5dac4f997fb13f164b60a3992cb70b1fe482455d182925742a75c0a9014e27b43c085f729d56e0e80194f934756b0e0ba9ac313e16e0682982a730e967c614599f0a36f27c435691b69f3b479c9848f9d200d5006a009a1eb6ff27dc277828d2bc96df61dc943727216dee16189f50ff60b2caf15b7990765d82dbbced31139633ec6789f6b6eb1e0493c9068b6e70a0c8bf5b719d923b2c4fa82c321620a6c2609808b6df27b42fb88db23cd51760a6911ea97352e43b485ab151e5172db6c4ef09d627dc41d9318b6d715ac38290c0b45b24c4d165b698fce6d9ad5ec0cf007a6af294fc9f10e1e4a7adb3c6ad127d6d96b7299e11a6e3484c5f529f93e21ab494f56eb8e3a5baadb1c847368553d63fb87f929e96d86351904592da25127a2c6a312da25127a6cf4d1e894df6121937ca36b46d48089044acbb095cb2e58efabf263badafc0a731056d764f680a32f916d6e0279026a32f0b2cd5152e9881a4ba2798c4f913863cc48cb9b18b6b3029c81b5b57976a693c5d95b5593ea102415397feb6a7414c88d5b51a4f21e240f25585ab0a40128bec7f122f96d3e4b6905cb69b472c255893eb697155c2b49048b26f25acc9b5b49a9da27bab36c3d72cd96d1e4b5893cb68b27dc1a0935ab37366e40ee5b4393825d145559320b427027cd095b41aede1d2487e5b3f83326992ae7c9f12b222924ae7537b92d627d2d4dc6a335353fdebf5907ea7135bd49c44f518f5a2022a6dc9ef28fe4ccabf0d3932efa5f82b38c4f731715eb62bb897b21c93cf679a8f3d0875452e4bb914aaf03236cbc0536b93e60b2cbe3514b91ca452a996c9f3265a4daa811d0530f7a3f82a09c9f30596656295ad8e10c3957de0f895f6b47b51a488489f8b3c70ffc96b55f788f24402d18c4ef35816c7eaa29000a61b167c2da930cb1ab3b247608199244566fe84f99beaafb066411f957cb65313acd94558fab1e27baa5ec2a72979662ec258a5d357540864b684c12f9952868018571294163c64f982c331e153468ab857729a24c52be0c40130a94ebe9fc8c0f21413d564fb88b307e546ae4fb88b307e141c64f7856520e141be4f9856720dd69ced3989f4a3ff0b0c8ff5b01b60227d2cb6ca5132d96c2e3ef9b0ab3f367e48d55983b30627bad27c64f349d659641a9964b54b6a944f6503fa07e3d52a84cf732a116c9ed9389f0a11f423c9d75abd9d726af2d86d08f36193afe75f97c09f3f3e7c4f7594db29a27d29bcd37913e148d638b95c8b6631d84d98535ba6b627da798c9c11e613d662168f58b0af133cc2b4fbb9f7627d2a31c2c328c54b662ed9ad8b4b7696c4f85a93b52627c2d2eda5d13e168ee35a9a3ab4db69b44fa5a09b41227dad22c70f34896616cc289f4b43f687c96c564f933227e2861c6b12185559e4289566b5332584d4c52a988424aa2b71c76f2dc54c7e98f89f0ab672104ad953a1833a4e82ae9c9a72ba55a9e42796a6a08b41146cd5a79b4f227bab2cc08d2cc55d16ba289f8a97b13dc1c551758d22060437c578d93ee0a1c1cc978ca97f2144a5f4ff391ba25a48a5561da39624faa4fc963293d607ec0f89ecae0b5c144f6546ba21251aaca9d28f32a56ceed9d82d513ea0b2c4f989732c3a27bad9ddb3b1fe627cac7cc6c30df13fce160966513e96cee3fd921712ae27ba818d32b1dc64ca2b5fc9ed014e5f22d9bd69913dd691e4fc89c324b959263db9648a133602cd62909925156226c4489f8b43b68744f95169895641329c6c2412719622689b95e89e1f3c3cc445ad5b5aa27e2b4cc9f911265a6498e83cb0fce27cc3f889f522d2691cb4c888f366e1fe43fb96bf13da25b4bb7903101a60394b76864d0c965c8ca7f89bf13765384d9c9b3b205a3fcad9dd6bd0d22055c351916322f53fce0bd8944b48f0a0cd23596d840a0854cb656999126223cd9b87f90fee45a4b5f89ed12da1fc44fa87e713e60f2c1e783c10ff65dbcb4c84f913123fccd9d976f31f16ceeb7690310c9a192c0729b3b2e4653fc806974722ea52f405486250c460e24b2c89bf2c9e538489586a3246a)))) (q (q (ReplayFast.packedGroup 6 0x437487698449e1b5c248068f0d348e442485a5845829a6112b43c7f1368d6d9e35697bc9db34b644f75a51a86a0a34144954934a16e0e4fb90df2cc56e3635b962992da24f2abfd57f13da037c06a962913e66e343fd822704465dacdc189f7051a13ac4fc8ed913de6d9c4fa9b2114ce431480696bd02921a44942844712425dac4bd96872f7e4664d249182b6cf1fec16190f102926d9a8c1d065230613e4daf4ed98446089cdc6962913e655fc4f687fb01aa3b64d2b89f5218a622ad2bc223044e574276cd5d121e16d9edb3895123964a12dc1d67d13f155feb1489f3371a1fecabf82c313de25b4be6557f93ea27e4b1489f3371a1fecbb583cd11b66c94af1889d2f4e50dcabf9b83218a3bb4d9a5b83b5d26d1aabfc9f511b66e343fd83cd13f2578c42789f513de4034ae6947f3609617e4fa857730bd58a6dc683cd2c5143de46090f6a56b13bc98c5629b71a1fecb1489f9256a27d4428884f2afe1c8cdc1557faafe27e4427885130b24ad44fa9b8d2ed63b6445b9a569db33b64afe913f119a27b44fb84eb04465dac10789ef22321d84b3f947f0ac66c247d790790eaa6114c8f85b31f8e0534b849407270e3c8c7cd990131dd3b6695a89f52ed603144f688db225a50dc06289ed019655fc4fb89f9256a27d4dc68ed90ff656641429001201a5efca3d89eeb4af4ad44fa9b8d0ff668ec95a89f52ed66e344fc912d13da03144b580d50ff6227446688d9109e21448849a57201a431486b89ef0ebe213c428967f294e436c2b1913d1f8e2812c7fc9ed009e63faabfdb8d0ff65dacabf89f8a56b1adc95a9b8d1db21fec111976b041e4124dc687fb2ed64b74bb489f713f243ecbb489f7371a4b741698223041e47bcb4989f90e2e5dac4f7875d2b6943ee45b962b237a470c87d87170ebe643287dc22313f26e3416992b51db25dac10790fb116e4034c8f9109204a625c3159950a1f7400477690faa09327b406280d520921fecb158f2513f24b7438b9a3f1ff2574c3af88b730a6435c2ad86171fce601a792d0fb361227ba824c9f72afe27e2b49c08f323d5da6dc687fb2ed655fc4fc52b5b71a1fecbb588b711396da64ab9b68a9534424b155b8db71a27dc27594a913da035406d9b8d13ee4ad44fa97692d26400281fc4ab2ac95da6bb489f3371a27dca5489ed01be27e44f7903f018a1d8435692b513ea089c111821b2ed6083c8248f25295227b406f9437041e5dac1118227371a03144fc92b513de27dc81f9769209227cc4fa95e51e260c5cd8998b323966d82789cf1313f21c5c4f9960b26324c8427c981b1e0e57b49464f13811a0524b5e81c71e264014af6904c9e4b6a7444d8f250eaa3e3c0ad877d25013e3ec0b960b264213e4053981b31061a44783905325de25b421e844712422442824d00d13e61ab44fa89ed13ee2144bd391092e8e1564824840922ae3bcc7c79437328a1d84356871728de57c48e5915eb28b0524b5e81c71e2642c4b0e4f8fa01a2144ba391090ab2211c427876113da27dc30a86172efa22748128fe71f1e647cca2871728de3f1ccf988eb28061984099992d21bd5da64f787e72ed140fe06f9435051a0a144f99709116e40fc4ab900d24fa442281fc7e72c514ad64f792b513e652a44f689f9247e6e344fb828d01aa036cbb596fd087a053481f89f713e60a3491f96fd029210f281fd00106866b84c4797a52186442295ec5592092185c8ab9a4f25794ad6b0d89eeac3b27cc146933f316658729add1cb09562512af8d5f12c6d57b697789f2a95352a44fc5aafad7a0524d5754a9a95227d4af6961b13dd57b6a5489f50fe26e344fb89f3051a52a44fa8227044657b41eb923f2f8e4d4cc70935b256a1c8c81f84eb201e5c8cc969292a56b5dac95a535baed61c9495ad2b52b6957b64fa95ed13e627dc1469867247e5e9cd74896b129213ac9ad920112a227bac8dc151323552a635b923529526e344fb8223041e27bcc859b0921f5642e4f7876109d608ac111821b2ed6083c4f9828d2a42642c4f9828d09d6088c10783e901de567cd9f9477062e5f3ac85d90b204a4b3c0e095f923f607bc0f5814d2162641c8e584af26666384a3b83e114065fd4790590b8ec25bb4a99990aa1f713ac87d81c0a56b1d844f7590b89d6642c95a9477062e0c748ed92552f9d469625584c909454dc64239a0ca81727dc26f83b326bd641e99f9533314d64c695a9930b14f4a9cc70929b0c2d44d644e889f10a25d1aa54c9ef2952083cbb58223371a27dc8e5895712a24b644f9828d0d5a1c5c392872309d64a14c82814b226a4b3c0f79941216254cc1eb92a731c25d1c44d889d221218acdc2513593e64094047808d240242c4a9992a731c244d2d80c28d25215bbe1429ab4a9b727dc1a09498a95327bca5487250e465d1ca6d54a993de1d84bb595b4a9b71ab44b689489f9b27cc45b89ef0ac61d74b3f91192efa168c7e689f3116e27bc2b1875d29b651fc33c8673241e3b4ca54512d8fba44b2b0bc4ab23c6128ab99d76334e545b6c5d9768b5b309fcc345b8d93de5dac4fc9b8d116220ecd6c89ed01be59f4792916d23326b944fa80d50ec2088c34f9733014e1d54ce289f32fa24c8494c84f9201a517cb0b98272dde5c2434890b136020a0cc53814d2fea641abe8d7d10b4a21a4b7699f32816) (q (ReplayFast.packedGroup 6 0x50a4ccd5baf84ae029c0f1578d93ee0d04bc65bad9d923b0411f91db01120664967580f93da031412b980eb75727b40629646b7533b64bb5938aacd31d24b345ba793e2176c8dc5ba58ac65df2b6cd9e72db26732d09c1ef073a684ad65d02f2eee4fecd655ba3853e4be2dd0c9f506464caad20d05f34813b8e7718eeb224d52f64f680a7081244a478194bcb73f5e9c4fc5b9d93da031485f8fc2b7375dbc2f49112a88f27dc1f49446b73345dc81d5b97899e4162dcac19f24f21cb49105b9393e21ab4b7055438e42550ac22c8cb308946be4fb8087235d66c6161817523493af675e8ebb33615b864f885e92dc15ef639187812f796e4628a97a0b71f023c8fd4ebf938a3d6e89b9320ae2b1454aaa554faa9e186ac16d82d15365c52baccbb517665b9c32a97589e875dac76c9276a6af40940418618a70b4e149ab8f431eb558ee6cd887d1b39688ea7f9a22b71727bc4a8904ab52f54cc1eb9926a68f11840ee58d19a6e27d49f293e931a25762beed51b32ea4852797c28920095aee13392d6a4ab048c028811eaab70c8cd75505993ea0ff482c4f499e9227e2bcac9f10a2a5e52c1fc7e9307d3d267a4955b24aa45044f752558a2a49544f7555b9e92556c428884f11265aeaaadcf492ab6224479789eeaab769e484f8b890c1e556c8498b9d1e92181c30890a1114a1fdcbee89ef04ae1fc44fa84050ff6031c3b092f12246675cac88c29079230849d0805b02e605bc0c19001053e4ca2aadc6b90ff2556a797c96d2f996cb64fa9b2d05aa101402d8f2f23013d267a489eeb0b3616441d8391073a27dad8ec9f5053e6c727a4da7921262e7484f8b890c0e1d9c3b0876f2b9e1a8c4fc92dd36c227cc4a698cf216a20ec46e88cf29c246447a4557db23a27cad8ec2d326514e969d289f0a4ab69e484f8b8921262e74850876113e20314a9e9b1398424bc4d8953338ed21d8462b8c972bf3542cced52ff8a2a692c97f559f8bd265e2c85c4f9264158d63f29634b5fb6bf4907527d8ff66cecb3e55cd91b65732a01c8b72379496e4e187132aa2496a986c851261967cea2a96212969457e7608ec92f9d57c68a192d8acb3437cb2c9004b37f66fc9dc4f2b853e3cac7f0546f8eb61d94502594589f2242ad24c4f9349161dec3b8314a8771acca1d56a58f765a92d8adb151b353e3e35689eea7cf211cbd39898a7cb4f949f399111a8557b602d84c9265152064fa88db0f7263cc9bf53c7a13e4f1aa49c9f50aee1e2446d87f129265202cfdd9fb13e565f64b686b732f94e9635b93a4ad8f20d4b63560dac1a27d2d89cc2933ad6ab645885e335593c4e84985dd173d601e396872f0de5640eba39b8ca11b44ac8469902aba70b249b951658ef645927fcc4eb34c9521ed9d9486a9371df4a4d5a3f93e60b3cb504f25a00e433c41798b2a79726ac9e5590193ea3b247659900b3773b2c76299bab247528cc915195a40e4652ca8c24b04b2280a854c96b215150f67b39811287964360cc823f2625616e4f6840130b545a68b489f2a5074a0c8ed593d93e61f9c4f789f312ae64f281fc2c3207d5a4e45d8eeca1f71c149b6579b98ee3232d69c95735a53e7e3f38eec9e8f66fc7a3593d93e622dc2b1993d1f3e5e6aae5c9f5220625b4ae5572f92e65cbabb4c3f9072e3f82824c3fd07963f8289ec3fd1f7564061fe96c29f371fe4d604f238e8e1c943919614a80f315c7e793b69f5f6654a389006aacf168cab3513f915e229c8b155fd87d227dca1b883b113d622e89089f6b4af1aac88456ff90765bfac3dc96d30f56d7e4a89148b377437c14399baa16b20ec85a5183880e280ad24c9c330355a9e47c96a6a16b22c444f58459156227aae5c7fb058624f28fcd1f92b953ca6b3c91b2b12f247c3428910b7131d5cdc45697853e513a9e5c4f926496d0eda189f8aaef34dcbba8d4327ca55dc8b9994b1b264fcc9fa93fb1b525cc4b358e1f1c664f348bb903b33364f2c7178e1b1c0e5be46d296971b1d4ae6bfa916eafff27d415097feafbf1d843568f52a9b325b4a6c4ef79dee5bc4b67560393f21c8cc264f2793f21c94c0b56979a523bc2776c89d158e226adbbc8b736ed3bc6cf38d7a9db33b644fc50e783da439ad8adb151b3955fe18b831d2f9d3b6676c976b2afe3bc40718eed01aa27b442388d72d2e40e444f89f3286e6cd277ece272fca109c77e557faafe3c9c07292eb1db2613439187252e8e6e32793ced9108e3c9c76c88472ed6235cb0f8ed9108e4842793c9ed1e4e484276cced90e7e1d1cbb596032016032c77880e31dda03544f689f90e465f7c45b92b91da6442444e98970ab63ca2befc9f320164a64ba39b352a6627bc9c8889d22124e7c2ac8f298c56185ab01d57f2c0603949758ed913f21c943919747371958568f99b46ac073b644fc87250e4655fcbb597472c06126497590091d9e5854884929911363ca44fb56039db227e439287232e8e6e32794d4372bfd3c9e39287232afe036c9759747371960960a59824b1274424c4959a38ac61d84d4c99a2ad8727d416096c29e1b25b4bc989f29db355fc111821b2ed6083c76c89ed018a036c06a92eb13f227bcdc687f70ff23c343fc89ed36421ab43b09b6913e63cac7938f2912da4d6c3fd89f5081227e4b018fe109f251a4d1e97df2436222c4fb9ae306ae) (ReplayFast.packedGroup 6 0xd044fb99b720be6184053805b0812047c83497432cb627bc4f986ad29da4f72ba1c5db0c9e63849c9912313dd61e64f898790332144c4f7823b3276078cb46922134366c3c0d682991e6a27cc21d838b07425d0aab6c34113ee0d3406f92f913e24becbf984f9336d54ee1a089f7069e016c204953b25f65fcc27c80a720d266dc08f950120be618432788b101f263848c689eeaec30d044fb83512ec167f60cf927933f968b64869a2d2ad9427e84f99d732925fa49e35bdd93e2037c12e9112b7b7571c11f9482a493401ca309248b38f00fca3b5b3fb75a08fc4f9937d367e671c858828928ee00fcd6d5bd992ae6d82debd8e7335a66927adc9c31eb56f5621d847b2e4d6f4ea0a8fcf31216f464f68b9d2b2e4ef2de7cc0f212555061ec95332a814c9646788a911494a3e947919126496e864fa8299374158464f682632c2144f64fa82c12279494694d843708720702daac9f525fa6d52ddeced337795756aea876124a1482e153840924156f36d75832b23b562deced98d0b5d76bacc5b5bcba5c254aa905c9f525fa482c8005b35b1be27ba821d3c733495aee20696baa0cf016c8335bc993e6158c45b92d0a0f7280cc08907aa743110c52e843eb78b1c7493b4f4998d63f3c6399a589e2708fc0cc875d0e7e4ad4d6d585f93da17dcc2f5093a126675cca497e9344d57e6a648c2932926c4c6089a26a7b34f64afc5051a14e50f49ef95bd20a14af693c92bc9e63270479859f38bd267caca5cd5b32953e9e6ad8fa6b28f356cca353e59ab23e9abbad77527c96f1ebba8d44abb357649f253afa75e318aa18d3af18c955a69d79568a7f34fe4631543da7f23192853d3f92ad1563eac790a6a773563c9dc50a3ab1e318284fd09f21454f5684f93d4a127424c8514f779ede3ddc7b9896d245d63bec7789f6a3ff47fc4f95a41a5f269027b1cf632879524e2ee9492b3f31454a4a9a62acb359644fb4faf8bee3ebaac2d58513e93e4616f8f90af7b1a9cbde4ebf9d7e27e2d11ceb5344552067bb9480a34b0b0c8d254a1afaa5282847d08f33f15abeb9196aeb13b1a7c3b987590ea966ce35b99b2b0b3211cc2c571585aa5c52d3cc83b2ff15c4e0539712b7236e444f8590db21a27c28afcec722bd4c362f8930ca90f0d04a4350f7a1ee27cadbfc9ad36fd57460cd95d0b3ab67544f95b73857e6dcaafec3dd2bf94ba613092e8abef1384afb565dacba27b2da0c19f36816af61629abcb6f36de44fc5b63b6c627e2a84cf772a115ff638f97fcb29b6534c3f5993b32627c28fac0d723e961bec3789f8a7d7036c167817d1dd13af61a78ebca613455c93c810f2611550e4219542b3770a64cdd5b3992aa22ecd9c5463a8c627cad1dc7e13475617ec2f89ecab131f74ac456cb93ea25ccb6555f9a7be57e2828d9db20a157e6afc9050b22f1a8c9eec9570fce24faae4d5c913dd6c1696c869f11b65ef43929b04ab934ebcab495c918ae4f7462b991727d6691464b53dda7ba4fac9f18c972f363194d3c89f8ab93318c9ef93eb2b924f8a9cfc7f5273d572664b979b2e6a27e2a64d09327a969e6d3c9093173e1c5c96c5a79981e69e2c8bd9172992303cd3c9093173e5724c4e539f8ae64e7ac4ec9f707d26272ae4d91913f1645ec8b8c9527d65724ab493dd27be318c62b943113dd57264f893f921424f5460890930d3e2e7c3c085db0ec240f2bcdcc6b1f9e5e6ac8bd917181e42849fc95c9322e303c85093f92ad26f1c62b8c6327be4f8ca859a7921263c4c5cf8f4913f21c74ada55c998d64f747e793e3191a31dc6318c6518ae69e48498b9f13f21c5cae455918eba1c3c2f4949ab78f6914c8b529f85124a6ac8bcc0f21424fe4ab489f5322e325c9f594c927ba4f7cd3c8c632126315c5ce929f13ea6f1c4f79b13030605bc8498b9d2b2227d4de283c92fa64e8414f9000b78b3c4c8498b9d00b605bc5cf9bc50ff227bc92d89f8b78b6f148009bc920862274b5589f7286e6e7c0479b34b7930a7c93a5bc7a1262e743fd82c1057e3c4c4f79b132b8e6f169d09b9f113622c492989f6a7bb31acab48fcf27b96c5e9fc94c9aad231949ef5131a2625322b4bc3432d2d4a7e062825721c1645e1629917253e645c9ea93f92ad20b1475a8c97192a6af46108c29362e31949ef93e32a1656f4d228c56a53f4fac9ea93f92ad23ad49ef8c6518c63f3c4f78c5727ba6c4c6359abd2861645e8498b9f1e260b1475a89ef181e42849fc991727f255a41628eb527be31946318fcf3626315c9ee9abd253e31aac8bd3eb27c6325c64a9abd36263194a8595bd322e315ade1c4ef2c9d6f06ba38948b77f53b44f7515da2ba46aa960cee320095eb635887812f596746c6c99d0a7334e64aa653b3a7664b02ddec8b70bd23bb2cc9c75d332547d61a591f4b7771454b6259f593da1014cfa596f93e60a24cb792a6ac331a2cb0c59b38efa66ca7c8d0b105ce3c62872d0e50d161bec7c89718a1f31a2c87c5bb9a02666d2af6d5ed13e96edec5d9506abb7541c4f952c1a582576acfac9ed00b667d29b4d36913e54b564a692d4a5635b9c8ce92b124ad597e4fb83992cbd4f1693593c51c616ed62388444a5af131c96b5bb3a25627badd8c9ef181e4bc4b1f548787b2521ace4c9ed00b6672279ac2991e6a0e2ab04c9ed014e095cb839608a853))) (q (ReplayFast.packedGroup 6 0x145416a88b112da5e744f99861201220eccd191ed235252244f992eb2d4600f49a99435085610a4c395489a3121774bcc9989202e5a74b90933f224a52dc18d83190b4a63f480191db04825494846889132a252242789922ab5356a44f955a18636476c2628fa509e213840e1814b084e4014ad09100ab5356a41829688ad3b10ac214954b2d39694678489f71162108428a82d5083e5c8cd289a6320be0d3ccfc9025376e27e478489f710761064cd181992fb65db411f91250bba158cc7097212dda27ccd6f93512b0619348ab89a512da47b4a9886a328fa48b2bedc515083e1084b9182d534a267e4ddb8fdb25b2145420f84212e460b54d2899f9290625b4ddb97db1fb61a7c82e85f7033208e412c93051e1227dc99c9a6320be402481289f910761064cd1873f22863cb47d793352c0e145420f84212e460b54d31905f007a6c3c4f95607a6a2455c860960723ce1c1c46e91ad13ee6a64970919ea35b6cfc2149352a45b65b49035339837664947ed5a5183324094a9980ff376e107c21097230bba5bb478489f72f3269444fc883b083225b4d9b9bb7204a54cc07f82d5083e1084b9185dd2dda193432586491e1227dcbcc9a5104aa49e44fc883b08325db410181af224a25b4c70933913ee4d448ab9531200e42dccb689a50d4651f299cd2eb014a4ce43519988b66f1934325825504b2092c93c953313ee1454d9b86bb2b7e662480580a5216e48b4cb69339134a26fc0f891a7235a51f480e89110c565e8c345986d13e56cde7ed92d91e5a4cd299cc9f7216e48b4cb689a509f2270c4df91ad26720782789c69f05aa25b4ddb89f91e1227dc41d83fd096e255cb0d894937424a743f28f130bde665ad28c0ff083e1084b919bb72a6627e478489f70a2a10642ee979926da126c889536da04a27dc41d94ed25b23cb44b693349e5b42dc4c4996cb76f107c21097231e1227dc28a89ed376e095ca7f92eb2eaa3cb4c9281bb26253cb64f682570a2a107c2109723376e53fc1fe82d520be0f44c2d92eb2eaa03dcd998f412a66409405394ad22ae3cb4ce489f91e1227dc41d841933464db435d848b1e42694412b8f212eaa3bec81280a713ee27e41fe81b5048208ec0dc81af2e926cdc4bc89732b5a13e427897273742401480a847532da3e6432a93a7258627cca2c958b1e224d22ad6c0a713ee0ff40f189c32586196c32a996d2a56401c86090150e5a4014ad6990eb66f5d540d78efb13f2423437c9b370e1213e427889131fae5c9ca72952b2692195418d93a713e56cde0f189c30e5a486ad28d3132e6a44642f4959f2d1a27cc9ab98e107b604d4ac592a7085610a4c129a50a6db53fc12b80a713f26c9c11c896d0d3e5cd40d7908d03c61d0ca344f99a00e54ac2af8f990cb64db2cb6d8d31fba4dd2c87c2991e7a0e52961c9c32dda179c44b921b2ef2670c396872b0e6226944cf95252182458ca95887b26ed3c2678497570a2a1084c579b0f13e53c2628a82d52eae3c2496195bf09d65c541fe896d321e3b64b91814932da53f4bb680e70d466cdcc9e90f512a257aac87d8552c4627ca784d71506825d5c4fc851507fa0b543b48f0908321084b9198af07a227cca998563321e4bac8049bb70bba5504b3f85a313e6158c86d90ed12da442476990032ab2481c342965b12ba24949988fc912213c2678492d32eae14541fe82d530aa62bc1eb828d01ca038c0bd81a5325a6194d87916931666d8c86f82fd20914b4e4ab89f29e1314541fe82d51e126154d9b896d21e93c26d8789f2acb71a148d38913232624acaa65bb787fa27b405380572959643e1a083fd014a069cbaa9025224a18544f68f2d112a3cc4c375aa385aa1324d515afd8332570cbb689f30ac61a8c8c5918f01ce6bf2cd1c9ef09566c3c4f953358f021a7ccc4598393ee16a44f789f30ac6176c34f905d3306483c3d68707266a668cc878fd2a3db49e43c09112a52b49e4cc458738332476c11f91cd30e6072ac3bc9ed081201440539876a6f312ac9bc929513ea0a9c818980923da0ff4d7789eca6f33b0c76089f5058642c415390312d2a60241fe9379313d61860be95629e5b27b420482572e12413adeec19f2dad67064fa831907f24caa9bcd14f13d95c0e14d845f08b65c0a7b9cf731eea1c949bc5645ac8a67044f9528383de47c49415a69a4f2095c9c5552389c2548adadc9ed02466d6aa7ec9f12b8653f48c7559588326412845c9f7211647a2a57c0a7295e2934aca556d84c655b40cf9a69069a0d3c4f895c707926f72b0ad9b5025a44e2d34c9ef34d20d044fb82632ada067c4fc92fb291e1c8c392834d00b6102435694ed2bb65854796834113ee098c97d948f336e055c1bf896d28b25e4c0f796c313e53cb682f92f91e5a6184ddb906908126384b2d991d349e176c8919392b76f6edc4f95a69868227dc131956d033e27e497d948f0e461c941a7834d00b61024d3489ef0d5a5854aed8f09291e1ab4b0a92d306fe4ca4881896d02fe3bacbc9957d36b14b4e96992b302fe4b7a784cf2d1e1266dca2c837f03de5b0c78655db8ff60b04aed556daada0d3c1a6805b2ec2571c4f8906913de1ab43b0931eaec355b44fc835108125d84a9d990b07865fcc98c9211138613bc05399b73372417c0a88ee930f255b4a9d83c313f25fcc4e183513216) (q (ReplayFast.packedGroup 6 0x50f495699db1a526f1cd12956927be4f84aec91730d4649e43c48a852b8631ac921976d2c7a66548aa90071fae27046c393ef24d94f264fb93c92a9549b6acb93bd1c26325c62b8fcf37a666947338c0f1a52639c82a9bc724da5074d1296d91b265eec6d49081212240bcbbb93fb27a3387c9e893c3323234dac5cd48933466944d518f0913ee0ff416a86bb02f65254c5c80df01ce5c8c4f6829f356a4904a1a89f31182158cbcc849312ae25b49b4915b26566c748f59157248562e6c5c84b733c656a416a99f907b66c3c4f958b987fa0b54a4a99f91e1227dca4488b113f220eccd19a5135461aeccf1896d361e06644f983db36e656fcbaa9025317249e412b820313da1774c8c97992dda3eeccc490b709de26b4c1295a901026cdc18d9379200962e628a9a7f13f20b54d2899a307fa525478489f703324c4cd519b0f13e66dccadf9755014a402ccfc83db07a625b4458883b02fa05ec35d99e32b52020411d81af036a06e47b398b909f213dccb5843d27420a2423b84752c96244c80298b10d166aa4c3b58b992da27dc1fe81e313864f6cdc09321087a4e84c5c872d286a11a4d049516b3c7145427a8259098a678aad4c2d5292a67e478489f7291227e40cc9a7f33466944ad4949534a20a7c9209b0f13e556a6adf80a52eaa56a4101823b035e06d40dc83fd361e27ccbd184f103c64f6cdc084431eae0e52ad4d5bf2eaa4094052851507fa0b54cfc89f7116220ec0cc817b35461aec98998e924f227b42ee96ed2f326c3c4b689f3366e0f4c27b9a9530225e74c915489a9120f74d8789f2a91369fc16a851501a667e411f8fdab4ff668cd288f0913ee27e428a82d51db220ecd3f99f934c6128cb029b0f033213144f9973f291256a48d09465367e6eb482f824b09c264b4b8b828931c952264fc851505aa668c76c9a7f33f2694478489f710764bec0cc9aa3361e5814251896d0ec217a4a4489ed30b627cc26282d533f21454982968d048208ec7d2943f341e51daa44d471266a4b64bde87252e8e54947945a0fb1c24e4ad3fcf0913ee0b5428a8ed934a2668cd3f89ed30b63d04d0794890ec20ff4d3f89ed014e52b48ab82571db25f24c2d953313f23c244fb82d51076668cd289495043e17a4b9a959f043e082ca4a9119351a4094c7e975520c1567e4f99b732b7e5d548128efb2b3e1864c70865526da401480a97071f3213dc7969468b41f128c0cc9a0f25f65a34b9e536d93e60c5c14492a6a0c36b64adf548987ba6c3c4f95a7fb4fe0f74d8789f2b4ff668cd289aa30f0254cc4fc8f0913ee0b5434f83fd34fe1d84a449495042e087c83097bd0e4a4db4807829f2482400cc1f89f2a6db56fc052975526da13dcd4a896d1df244aaa44d4890bb63c244fb953334fe668cd289aa30f0227e416a85151db220ec34f900902fa61844b684a32aca4cd4c1491b336ce478c80b97bd1eea1e940cf8f2d23b6699c81292cf05d6081cddb9350a913176c78489f72a6669fccd19a5135461e044fc82d50a2a20ec4b684a32aca581499a982936ce13148f197bd033e1c94796943534ce40941e983db05065d54c089001259e0524b9e84e103856ede8ab908cb4a3107c210972305aa6944baa92eb30c23c244fb9bb72b7e522488995a10f0214544b69533201227e441d9a7b03323c4c78489f7083e1084b919bb734a25d54adf92eb2912444c16a89f9083220ecc30896d2b421e0434f9b6b34f6066480b8f8131fa476cbb68207047e42348ab857726a263848a6953331c244944fb91130f020bb44ab9982a29b27cc1e982e92d2a5cf427884e1038605340a5914d2442270cb8c4f13a66a69fc1ef83dd07aa519411f89f304b24b3cc7e9811053212dc789832320663ddad3fc5db2f3169eeb9f89f6ab43107cd2897552b7e145478489f708425c8cddb9489222625b4a9989f91076568493c9a7b34fe3df478489f7083e1084b919bb734a25d54adf92eb2912444cad085151fb60b544fc883b2a6625b493c8a5133466184125825934f669fc9a989f3202e5a747ae94751d9a0ba48d48577091a5a528d4cf0913ee522420f84212e466944baa95bf0a2a3f6c0819533376e5db416a99a325d66184889896d1eba568493c824b04b229441fe89f91076095cd3d9a7f202e5a749a9947531c244942d289f305d23b348ed83d3201246a489590030d221a3ca92913b05aa2034b51513ba27602a40f084f12e7a47cc8b75475a3b627cc9a892a722ae562c89584f109c21a4434794751e66070a9a9c9f730c256fc7ed81031eba5db48048563224a16949a989f71d9a0bb4837926907ea46ac79f96a333f65deca7c5353a6a2455c8d490030fca5492b51c48d2d2969ee351905cb4ff3f6c08189f734fe1a8cdb55a7fa00e1774bcc55a1883e1084b919a512eaa56fc28a918ea227145412a94ed231d522620f9a512eaa56fc21097231e1227dc28a948904aa53b40cc9112a9136c3ca445adda0ba66249039adca9131a8c4f9841f34a25d54adf851505aa1084b919a6325d66184ddb89f91e1227dc41d99a307fa52248ab8577323a4d44b4498e1116246242ee8617296e18ac0cc91db2d3a63f499f824104760c6c18c88a52b424ca4d3f9a7b21e60dfc1c0938903c6686c7b19950a91306644fc8f0913ee107c2109723376e6944baa95bf25d6) (ReplayFast.packedGroup 6 0x6db4c1289ef0ec24b64a4d89ed014e5a3489496f1200a42c41449ba1287e641ab2fdb0f13dd6e8625b9ba09e7b555c112821d1db23cf4b42965f2aae292410882251e7a27b420480a7043a3b6483480512b6a6abc89491570bd26ebc4f7565fa6aa5d9acf6c9f3095662ccb39943733d96abe210992d09d66abcbe78299309a620aadacf3d2aae087476c906922ae6724b429757044a29243a1874723aa400497596bd0d2225b43794f3d93f23cf4428884f2b6a1c8c8a1974713de1564a5055b58bee27bc3b095b49e7b3cf4aab82251db2597cc1f89f313f23cf4d3f89ef1d760a34161975709d66aac3c0896d33e5597e9aa9766b07f3cf4d3f955713f2089476c983f0fce58aac1fd355307e614a79eda7f0bee555c4fc822504223b6416c98611e7a13acc1297cf05320a2cb2f977d24ea6bbcb44978331de6c244f75689aaae27e4b449a7f05b2089479e8ed930c2084427598252f9e0a64b2f977d24ea6bbc524935131c217dc4f984ab2afe27bccea969534ee50dcc27577dad12555c5248ed905b23cf4275822530c20844c1297cf2cbe4d44c7090170bee25b424184c92efa69fc4fc88b71e5259a496c89eeaefb67544f794370ec25df499a565f85b24024766936d34fe17dc4fc88b72386450c96c89eea6db27cc255936cad13555c1128f3d1db20b64c30821109d66094be7828b0532405cd3f85f713f2142c2889b8f2ca627bc04792cf03d65a2414c82d91d6a17dc26494ed00b26af4b2f92752f0627cab44c7810d3e5a248ab80571d9a4304b12952b32c26dbcc13869f0f0217dc4b68483096e5584acc85630ec24a94d6e5827b04e584ab44c2d90a161444b4489f332c24bd446d9275351e12dcd755827b7426baa79ec9f90e2e17dc3af87810d6e1d52aabced92aae3cf40d28a51034e27e4c9289f72ece48d4b42c9ed00ae41a2dd7c9f90e2e605c05384092b2243b4dd787f92d096ebed1e9baf304e620c78096549e7b555c79e8ed92aae57bc93e842102f65af478389f913de1c5c76c92592b2227b498381b1375e6c3c9e595eb13e53cf6c9289f6a4fb64944fb93552ecd57be4f7955713f21c5c76c85e9293a57bcdba805713d94a7e4f98317253d555e4f7955713ee69fc4fc927d0bd25ef496c8725253149f6d3f89f92aae27dcd7285e92cfa20ecbb1927d1e7a555c4fb9a7f13f220ec2f499e09e7b27cc79e89f91db227b44f7973504ae029c827819909261fdc3fc993b1f7651ac8ee4f3d93da0664d3f89f91db227bcb9a968d0ec227cc255883b2ec6095c053931500ae44a445885e924fa54fc983993b1e7a090426284b7060a5cf4a1f8f413436185a79ed86520164a62d0dd8e1267564ee4fc8ed913da27bcb9a8257014e413c0cc872328d264ec4fc90c3029a6db4b9a90f923ba0a64d0d8a751e7a61341c55a1bb09a686c79a843eaaaf69fc2f489f903323b649aa95570ff60b0c97e89f3201a22dc8e194030d6e400cc1f949113da455ccf45557aaae27e4ded89ef2f7a44243fc9678b7b769fc4fc9bdb2e5269fc4fc81991db25d5c9aa95bf23da25b4275828d33e627badedc9f3116e59a496c89eeaaaf5d5c76c819926aa56fc27589f913da10240538257260e4c54827912900ae27bcbb392eb2e6a64b4b5e8f07361e5a34b6689f3200a12acc3299d507c25cf2794c84f307e450c96c89eeb3e71adc25585e9361e5ef43b092d933e61c94b0f974725326f049c88f29319e25344aa953322d263c4af2902524c6187492f972d234e3f74aab5729aeae3b640cc93552b7e13acd3f85e913f2132412a9aab00b25ca4ded948320126184c7089ef2eda1ab4ccb946d2b6a64f4a769b05109e1fdca47961f34ee5ed493a837f34e569dedc1966734ed4d56052834526a969fed3f89eeb173027c27881f503c568ae4fb8843345569fe28a9a7f31726944a448f0913ee668c45889f70bba5e62d28c9ed0332650acd1d48933461454d2898b91e1227dc16a84a323c650d4d5186a32c0a55944b689f9171269fccf199df1e1227dc45899a334a26a8ca448b8927aa6c4ca1e92f11842037c4f69597173a4ef4cd792ad2ad24f7cd3f8c9733b64f8407180e701ca1454c5c8f0913ee0b5425191e30d4655944b689f91ae20ff49e49a51053e0d349209b0f13e54f2680094ff201a64b49e480e301ca400480694ff01be27b4073943513ee14542b189572d7a1a44d7e82e52b8249e4a7e976d30a2169494e55c193ee5704ad886a3331244acb979157351e414ca82891120063f8c2d29374b5fb1a8cd7e918b25294f264f98d21258a57648b993c918ae5af4de986911a526f1cd129ab5369e6dacb8c963d22aa270c4e093ef18d6361c93659df907622c47ed91891f9e463c120823b1cce49e412b99df181e27b45ce9989285a699c6b893d5362650f464b954b18ae4f64a8599db25e23084acb908f2eea45ccd0b8d2b378e68949f786a336d66624d659b0f1a416b2e6109597211e34ac8aa8e13192e35c44fb926f2db235ec6ca8da935961a2c3478c6b20aa507c6d29081205e4fec9e88d87138265b42d29964b597384c61097192e5e270c4e08d3718d6361c9e192372f764204bf39acab4cf27cc2b18957224a462c2d2868b34cd4f46acb90551c265074848977727a16ad664b92f11842565c5c493bd27aa6c4ccd78c5737a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4094d8d984f3446607c9755bdb93f227bc78085e937b542e6b3c84972bc56a3e4f9828d286e222c8b49457351d3cc68cc88872d023cc4990536593ea4d9455f90b8abc76974b3c95e31e7a27d4b7e89eeabc717a4af1967934ba27e479e89f52aca236cdad99a313e60a34c9295fd2b31578ec9289f6b3476974b3c8f3d13ea586c4f75b5bb4ba59e479e89f52aca27e4dad99a32d9227dcd2e96791e7a27d4ab2857736b6668c4f788db21aa27e48a5875f0e2e436c4f9828d12d64dfc3dc95e334ba59e479e89f52aca236c2bb9b5b334627e486a89ef2d06436c4f984ab12d64dfc3da828d0e2e64943af9b3b26d60f5ca2d97290d5a68c4a798f24abc744bcaf195cd115622ecb6c94a728fe435c3398775140a52ac7f88fed267a638436b56c990765b2286dd14b0e2e436cb4888211046192c9475b5bb4ba59e479e956513f227bc4fa967934ba1454d825565aaca64944fb53a3895213941f6937caacb6974b3c8f3d13ea27b4ab293a3290e27e4d7282551db26d6c38b9aff33c627ba9d1da5d2cf23cf44fa92ff0a2a559412a8ed936b627e438b89ef35fe43b4b6c5affa63241b4a2b88b713e612ac1469aff27463c64b02556593de27e4d2e96791e7a27d4ab290ed2db1678e4fc967934ba3cf44fa90ed2db15596b3c9a5d2aca668c4f68ed9304e59544f7818d13f21c5cd2e96792632668cc92875f1e7a27d4cf18fcd2c5627ccd7f81bf2519678e8cb9aa2aacb6974b3c85152aca27bab6cc85131e65b62ab2d67934ba3f344fc8717324a3cf44fa95650fe243b4b6c5565a63241b445b89f335fe06fc9465605811603f48028f3b26796a8e2f486ad32795b662f4871710a2213c88494a70dde5a0e3559682b7b71ab4ded925aaeb36734bac96d8a0cf028c83351978956465acd1c7e70fe227cccd889f49f9b12ac8e58fcca25b50dc1ec912cb4bb27e438b86b734b952be13194aea5af13d496b5aff89de5714d7f9b7eb1af635c4fa54339b0e50cac2bd1f130ad3c26ac59476a9130ff41609854a86750ccc888d929f4f361c9f893ed1b2644846b892a4b2234f94c888fa6b4a32ed432d8bb2a82f27b40538401282d59e6b3c89f8b1af433cc6b9006a9072ed45d9919d0cb6667aa88c9ed21be013ca885759973e5d62c9dcd3513ea68d4c9d5679acf21c5c35b9a5d1db248d4ce4590185326402b94c6470b4e64c2b3cc9f50fe26e32dedc55937094ede3f89a00b63f5404d8f575faebe4002bacd759276d67a675e9000a92334ac69f96d89e6b600491b5b898e2e6e22d0dcc8103e631fab9ececb1d9260c2c00cf791ef660027c1cf811f066002a35cec11d8660c2c9dda2525564a92bddd7bb2df163764fb8d73224263729e5c19f2ed6088ccc058c393ea4664c619274b72f6e5c4fa527da212226aaf7c9f90c9a192c947510ba82a442a80fd01f2a9959564f682632a253b5e6358ed6b38f27cc160831d338d3c06377875f0bd227e438b86e90ea96bae8cc88db2a256a3e86f9358a65b50d4146932ca5eb67347d3571f9da65c7a9bdc2cb26f56a463569a90ac270b1ca2757abaf564a5aabada352ae96b763fd9b8ca54b34a4d3f4ed7b35e3b5aaedc2d52bb55bd64f6809d2dea4c5ad3fdbc734fd69563dc9a54aac33b3caff5827a3321004b555557a81a555acb0c2cb07ae5112a88c36d06f24c52c9cc9c332724422926d23712624932b34d0c50945632e82998ca9fbf27d415384091fbd4dee3fd82c126f624f2caccc971db23252794ced92ede66028efc4f923be4882938cec124e1562642395889f1f12ac8e58f8f127d480e27592029db703f408092ceabab47c4aca4f6f9ede3dc4aea594b9076266a960cef5258167ae6358fcf33d55faebf591550cb241faabada252aea652a76acfcf2d693b5e639910b9f9e6242c0ac9ed01366052d3bc17d205a69dcd2d89eeb43b5b64d0e5a7782fa27bc4fc89f134ee40b488590092286213c4f68ed71daa3b4476d8f2932b259a44fa87ed0bd222c49c188a524f24664a88566993e26dd49c1595993f2213c4fb99592bfe50dc2f487f711353ca6d8789eeb4ef05f44f8876113dd60de8cc8401306d4fce6958d372ae234fc6bd8fa71b2a4fcc9fb8da91b564d4695f97839b0e363ac4dd84b31355a2693c877d03c5655e4b59956a41727d4260920aaefb1feca1b83b711356056c0a9128b08f27b412e9846b3e742c4c5c958aa64725a44e39322b2bb65744f64ebba78e6694c738d3513ea48dcbac9054ab1322dcac456dba9a6463aa00d4232eee387ca0051539386454a913d0c52c89510e1eb9442b11b0d14c4657c392d25f0a9e0c0d503464f02c1dc9f121fa292498952e989ea4ba2cb4d969206d5eee6c397bab0036004c1d89f3258a27d2c18d831244e5b6ac1fda4d3222651add7d76d31f96abe4f990052162671aadad09f36263042ce3c3dd338d625615384f708126252dd0d00128f2526e0a49284b16b07b4c5a55f9984257e2d3fda2532966446c888d3eaa0f41045349340b17762eca83565f8bee5e42aabdabd20013cf64f78f3d13ee555c76c965f349627e410e9a7f0bd25d8cc7d92d92f7a1c9494c58fb93da029c827565facbe27cc25582c32aae3cf44fb9a4b31f627e4112821d0422142c2888ed90bd24bfcbb1949b1e7a27dc4fc9a7f0bd21c943919298a937) (ReplayFast.packedGroup 6 0x4ffc92694072dce4674cda8e332ad6586c70d8d211c0e34a4b7d8d3f2eb266f2aefd2d913d955ee04d90baa49b36c47098dff1a6a27d4a488d7b1b1e5bec70395271c364f4c81d902b24e660cc7179b0b2846389c7148d21283a12049265439a6aa25ec4f8912b13da095c8c7817d02f656fcc4692eb2896414c8a9588583c25694c3e523993e212ac4fb828d08325654942814926aa5d6c86295bf089a128aa4dc2cf218a4baca4d512b8d1e25ec2bb87892255674e4fb975b051a12acaca969f083213accc592532b7e6e843f884a327d6674c225925f2cb2437c04e97b507155b7e42396dea1d727ccb0d89eeb6fb27bcd8789f2b43f4ffcd0f50e1a7ea5cc487056efb1ea69e28b5d121295556d69ea95b4aca3594480250e1b1ea5becd3cce33319b381cc1ece1b2ad5438e84492dcb65727b412e9b2aaad759acab557519b0e4484ba85565acf227c44f7956521c653d40cc983d12da5f32c1ec4973079652e4d687131386652a9a3c45d268d438e87198cf13e5672e1459598ae73107426794792a025ce2ab2d56513de27e4b3c89f13396633441d90e934f261bc0cf84f904aa5a6c8709a85301a27cc8b584c90a16144424e8487253e5bbc4fc883b34f26a14c0689f321d2067cb3c89f104aa5a6ca7a9b7d30de43ac91c9885287255eca2995df047a4cfcc8d99f2addf69b484a50e1aaca63344fc967913e2095441d89f5247243828b5d4f513de25b4be658cd93de633cb1189f2a1c7588c4f758db863a636ac8dd91b31b21102a1cc8db28721ee448390e33109672e4f799cb361e27cad5ec5152f99594614e9650b39759e44f8956513de672cd5e94f5033263344b697ccb39759e44f789f913ea633c41d90e9033e6334ce55abdacf227c4d5e83dd13ee45acb8a96ef361e6c84b4b99c7320240140a394ff2891672ece590eb36b545ae4fb834122d5668e2f196c6a51f179cb635177a7fe45dc9e78e271c5240ec240928f20556d6e8f989732f995596ab2967913e205d44f794f512da5f32aabcd291f4e50cc8ac5565aaca633c4f95697acf227c4d9089f52d2e555a871d80521c56d0e4fc884736855596b3c89f102ee05d44f789570fce24faba8d3ed2ea155a69e795689e2f40ac8525b99a8425bea965ce07278b4f149655a9b92a26a6ac8ac4d13229495620480a724a95f0e3c688dd2f8550a6a149b98b22b097cc8a5395981e427ad47ce3b27993cc63f89b46b24338cc9395bdb8bba57ead11c7790f1a2812a1cc5f5287152663bb94e09fe31fecbe64fed92a2255c8e59ae0aea34fd4ba8534fa77e4242947d1b52db14d9e8908f01a7de68649fb8f00a9034f3ca405569aad24292a55d3ef34324562b59d7e52d6553ce8629ae0b713363cc0099909f6b303c8495177a7fe45daba8d22b1e0151fe9ff966b22c2384ab6cd6fb279a381ca935b7b9c0e5be28a5cd3513ea4fa495595d8a1b74fc46c793f527be3c069fd973134bb4f3cc7a9481a14a38ccab45159a7ea5cc4857d3fb31ea45de9e78e33207655a69e6902aafcf4efc6d397e6a7fb3694bf350919b4a4242a12d4251c615ddebbb93fcb3375ddc710566bacd64ff2b7cd66b1c4165266ca8daaa7e3364c9f853df9b2636aa853d0a727bd4f3e73393cea7a7399c9e9502b9cce40aa7f2c8991fca226a95dd19924f24aea965d2cb275e428461493c73292317c95699db317e68946c98da92e6259ac70f8c73312234a469f99cd1af6363c6d296f91c0e386c71a9273333655a49ef93e32bb245cc9f693f527fe45dc85791591d214af68cc92bcad4b5a948015131a26227e2de6c34132c13d6e7ad89f89ec73d947b1525ba4b627e2a0bceb9282d6c06d8089f6a5af099496b58c391b6630aa5fc5e3297d556eaad9bcca7074e0c4f85943b28627c27b9cf7313e13dd67ba9480a07f106481f53a38a164e8ab41c5e52d056406c8089f4ac270d24b09586185b26182b5dc4f52d754d560ce9354b36766cc4f8558fa146563a986c71b2619574620e95d0ad2f0afcb4b5abd9d6a6af2abad5753275428e84f90a2a4630cfc9185ad3b5a627ba85cc4190986465a907c709241d578e8b993eeb2af655c4fa57eba1966a027fbcff70ca65faab3cd679324a27dab3cd6792bc629d485c9a5d281a4bacd1f9a5d2cf23cf44fa961b13dd68fe4f9828d347d42e6d2e96791e7a27d44fc85e921723c04bd383412dc93c064f789f92172578cb3c8f0134ba3cf486d89f313ea452c38b99250bd229d43ae9b7b10a2213cb6c947f2ea23ed4dc494f3352e27cc14689f511b652ac4f9828d13ea6cec446889312d64d9aa55d4ab0ff6222c4b59721316666148ca54aba1ae27d444e90d5115622eca55928f269e3fb47f898e10dad6dee4f9828d13ea236c2f48a7528ae6decb368eff293257944b598b322d240148129985202a688a9b3d72131664d9c8ca5a23a40e64c286dc9f511b617a43ee90db21a942e64fc95e32cf2697479e89f508423b644f690b92f4e6234c0f87f1304d42e6b3c9a5d13de27e479e89f5217243b4b6c50b9acf242e4d2e95e313de27e4d1189f313da658414680a737b617a438b99251e7a27d412a841f14ea3b64a2b992128d241b479887fb351e4e540a8843b1e2e077a798c9ed014e0954c1396ab303e53fc7985a2393da17a479e89f5083e3b6488c87dd116e)) (q (ReplayFast.packedGroup 6 0xa34ae89ba1088a5c249f5846b08d247c48c7983b25060234288909b2e4d5b764fa89f3361627ba89bd8252f9d546627584ab2a315d2e1eb82cb0a2a13ac2558419051a585cb1b817d02f65d2c04690b306cd584e93c9b32aa2738ccab5596186821454cb054a9ab2e4152dbed65729015d66cd28fcf31cd595e704999a9fcb67ac91b4ebb984266b475d5439a87227d479c89eea21f5c248c75af582f656fcb9193549e7325cc3f896d592a243d2d84d99b29035ddca4050eb92a21a8c4a25439a87227e291cc1492b3550e64fa943924721c9439198f30bd227dc875828d1ae62e249ea8c5727f256d4a8590a718be1c747a493e1229645cc6358c731f9e13ac6ff8d35184227bc60792f10ec21a7c94398df278e66948a191091f8a64ecd8489f513de637c88484ab0bd227dc14684eb083257ac0a496d513de1a7c4fb84192bd60534255828d09d60f5c1658f3912ae4daca2d56d5a0da5b54a9995e5010e0234d7a5b099c2625ecc2f9b091b62443cb55906d1fca5b54b2b8d8723322364a9988bb1a424484af293f1245634a404693f72e6234fcbac9a6931ea35ec6c796fb1c0e549c70d956b336a41fcdbe98fab47768eca545b09a01e12ac34f87610bd227dc14684eb07ae0b2c8fa9b0928264dac1a0840128b66b8c21092eb11124be4766960d34d2544ad84c9f709d66c24ae25b7d8ee66ea2943c69f0e461c9494350eba47243ac4fa523993ea48e4d9089eea47327c491c85151b6214442859b7d095627dc1468d7317124f5462b93f92b6a325c9ec950b33b6452c8b99439033e13ac6ff8c5f184227bc60792f1278e6f4cc9d96131b0e44849f8922b27ea5cc489b959508d25b749aa8087068a0834b319a33259d5b764f892390a2a36c46b98b8927aa315c9fc95b52a16325cced8c5f13de4bc46108c0f278e6f4cc9d89f727b2452c8b99b7d13ea584c8908d8724565cc46ff93f127ea292428884ab051a13ac69a841922c2662cb4f959508d611a4ae896dd218a25cc3519b0b29ee34846948d3f339a35ec6c796fb1c0e666ca93956b284e508ca0e923733d6524c9d9513793ea1454c6f92f11b62144425589f7051a13ac6ff8d731a6a315c709923131ea67ac9ff94911af6363cb7d8e072a4e386c9e9956b3616125c8528e271c5248ec6908f1933e240ac23e96dd246e49cca0e90dda8465092a49d493173d584e28a96df13e94826a989208a47335cc5c493d518ae4fe4ada950b192e676c62f8c21181e4f1c4f792f137a664ec69a9a3536fa4f648a5917313e237fc4fb89f52472584c6d890dd13ea27bcdbe89f12472584cc6f943913ee1c8438f9137246263cc884900f083257ac0a496af116e5b2a86ed9eb1a5652446bd90dd2c265b7c4fa50dd9b0e50cc89093f11b1e4fdcb9896fb1c0e666cd8596cb1c26437291ccd7317124f5462b93f92b6a542c64b99db18be308460793c713de4bc4de98d35346a6df425589f7051a4f648a5917313e250e40cf84eb1bfe27d491c8e1312f6637c91899eb1a5652446bd9bcd361e27bade6cd21379a54e44fb5bcd9b0e50cc7d391211b1e4fdcd1c98f527fe49341eb82cb2f8e6f34948978d30aa476c4f6836d06de56940f0857730f954e64fa87bd11a61fc435196df2a724decbe089eca46344dc897c7b92f7f25ec8a950e1a7de6864a0f90e0a87327e4a1c89eea8775b648155439a87250ec76c97710ec24c0aa1dc9ef13ea50ec4b986a30fe224f2a1dd43913e250ecb0997bea1bb4ffc92657bf93ea637c4b986a30fe22524bdf86a30fe225cc4a489f7051a13ac06a80db25d657ac0a6814921ba4314c469109311e3fb2bdfc9ed0aee236cbdf90dd0d1663e2b65c9f50fe212ac4fb828d2ee213ac20c9abb2eb657ac0a4970913da619cb6596e5225e5794bd39667010e48c4c71561393ea037c4f6857713ee0f5c07280e3051a13ac25582cb25d64a144b981492e4642ccb0988db36a66b82a1dd43913de27cc4fa89f131be25cc4ab943b31253ef63808fbd0df150e64fc89ef287227d43519686a87327bcdbe94392bbe1a7cd2d984d32dd577ea1c89f136fa577ccb7c19913ea1454c6f84ab13ee0a342758497093a1a8cd8587f1250a3c640a690dd22fa68f48848955129a5aac990919911b6236446689c3137642ac4f691632322604c0538767200a5dcccb756dd83325b74a3597272f9d577e28a96df13e950e64fa9439364227bad82c9f7069646baa1cdb7d1ae627dc4fa89ef181e50e43b0869f360a27bc4fb82cb2f82577ad82c5e92e6a57743aa9b0524f227b4b6f8d8722424d54a75940730d64314ce954399ae62e249ea8c5727f256d4a8590a71842303c9e38c5f13de4bc4a0a8fcf34b24f848a5917336fa27dc6ff89f513e2325cde9993b2472384ca1c89f536fa25ec4f789f1033212ac4fb828d09d60b2c1eb938d2e426f34ae2929130aa27b4812919907fe0db41b78577225647dc2ee89f50aee25ec45b911b224a186c3da91893666191ca9586bb222947debe391f7310950e66d894392dbe27d2a1ccd8722424d549f8922b27ea5cc4c7a93ff249a67ac895943913da0b3c16495bf364d501e6d88c2117124f1c62b95b518be4bc4a0a93d527f2542c7e79a592e6a31accd28fc5327648acb988dff214e4f848a5917327e24fd44fa9b05173e27b469a8e1331ea) (q (ReplayFast.packedGroup 6 0x17a43b091431ea6665ccc0989d34663ca493c878313da066493898fb243a66d4d1c90aeaeb3325c35192dd2cca38ec6108b89181e4f1cbac54bdad325222c3ad88305324772baccd871bfe4fc49fb8c6b2b625d64ab7507da0fa61d2b00c3fd09ee0a9c93c878113da029cb0090850796056c0aa9685297a575abaccc57335a5d62d0dcc5734366f5aab9da4d307e4b14ab951599bfe384cb9898f5205e4ffc9e7903b20564f34a938e0722b2622cb7d58bb8f026d9c39297bd31753d864f699b52c2a60547b08f20a9bb27b406f825720d2455ca6e51f993da1024153819909ee580412b80a7069e5a148fc5287a50e4b627dfcfbf13f16006c00950d1fc969667e79a58a8bf1a7c9c1504393de303c9789042ab63361c6bd8d8f1c2637fcd1b941d31ea4ffc9e790a520564f3471995271c4e38a47038481126258f48485ab18bd222c4d5854398bd252d27fbd1551fee41fc2d488bd0c3168ce27c921a9f7f3efcd1992fb287149fe0cc927e9f7f3efc4f689f5323250e2bd2c5e9107665c27dfcfbf13dd47ce7098dff18ae5cc4c7a8ebb27fe66b4a3599eb246e5074d838e072a4e386c9e9956b214a389c714902b126249cc8e890dc9d77384c6ff98f5333e492cb7d8ebaa17712ac20c928321753aee7198e07307b37fc709924b30793efed198fbf0d6e4e0cd1987730f063efc4fa89730d6e3dcca1c8ebb0e461d048f997a535225ee4ad8895513ea517c50288bd32e13aeed1987612bb9517e4cf89bb2c9d3efe4fa943934666b9406f80a70802534445889ef0ec2095c0cc86b712e617a4c8c94911f7e20ec4f789730e861dcc3f8945f3522267c75d4fbf9ea61bcc37b8fbf0e4a1c8c3489bc136b21b1c80b97e09d772694cb852098c4a4822a98c97b2a615a064f8851502fa03948c7507382f65742d19c9f534663ce44f75a3393de27d4d1986a32d0d452e9e38c5718d667ac7e7819920aa48dc5ce973d28d6095c9115b5da83e6524b98987b257e4fbcb7d9b5cb0f7361c7d3941d27ea6c1cd84ce0736116d769fa96d0b76b27b412b81992e26029ca48993ba68e4a0ab6cc9ed08025244c2d99b5325e58528acd3f52e6263d49ff9159279e389c714903b090224c4815963d2db168ce4fa9439323268cc6b88b8927aa315c9fc95b52a16325cced8c5f13de4bc46108c0f278e6f4cc9d8d35346a6ed4709943913e227d44f69b5d18d667ac7e7819904ae34acc3d85151492142c28896dd21fa08ec6d88d711a6a34fcd0e8d7b13da20ec4fa80a704ae2e7c60789ef1bfe2e249ea93f92b6a4f64a8599db229645cc3f890732dbe6c3cb5598271b0e50cc690968130ba4fc46c797311d764fdcc7a941d360e381ca938e1b2c2a55aac3dd87b13e26d740cc89ed2d1a657412b8fcf18422e2460793c7192e27bc9788c5733d631acada8c5f37a66ed4a1c88b1107668cc6b889f520da5dbcdcd983b047609047098dff1b6234d45c493d527f256d4a8599db346a34ac69f9a1d13ea5b7ca19973131ea64ec9ec914b22e6361c9f893f727fe27b441d80a7116241b4bb787f1304e5344919994f249961ee83989f4b2bb68cc6b88c211712303c9e38c9713de4bc462b9b5d33d656d462f9bd3376a27b4a1c89f5014e27c412b81991f9e31ac70980df328660ec11d824132ba0b2cb468401292a5114a6883d3246734ac69a8d3f343a35ec5cf89ed17124f549fc95b52a16676cd1a92f11bfe4f648a5917318426c3c24999571a424ba46c394331f4e3aec91991391b1e68dc9fb941d31ea38ccab58e1b1c0e5f9cd28987ab2bb05f44f680df04ae6ceca48995d30b652548ae9444a463637c918868f138625ec41d87f1276e557435196ab2f52267c4d288d9101e6632daec9f5376a27bca1c98df2462270c90d587b973e61ec4f65bb5a87227d4c8c9bb4a92327b412b80df2d7d520e5cf89ed171248ac9ef8d8f1af6520ca48550393da037caca95d52a066d72797c4ab2dce467479795d4a907520c9d9587ba1225f9c8ce999eb76b27b420c9439107627c44fa87f120e612acdda96ab2cfa5dbcc3d89f5287241cc25589ef31be10649d5587b8332095c05397132d024a0addac9f520e612ac4f6841913e2037cdda89f5287241cc25589ef31be10649d55bb58332095cb8996bf25054eae41d89c33386493c9d587b909de50d4dda987aa0e727bcd8589f2a2bb3d048ae90729f7b27bc351857712e623042b189570fbe5e647de90cf1ea2192487d4f51a19e3d4480356ddaee228ecb7f8abf2cf968ced19966513e968ce4f789f51e7268ccb6e89f1287227d44f78199292614545249a4b213627b4458825720da5dbc87e89f5213627b40cc9a4b0a2a637c458906d225e5a3411d976f04ae029c288850b051a12ac27587f1093a125cd8586a32d56609caf584451e325a04973994521be3d3481183532c39524e4fa9439292664644f6512fa25e6222bdfce272fca109cd94c1ef3651524e4f889f528725b74d198199051a658492980a704ae20ec458949302fa05ecadf97bf25d66234ae995eb20a66514c1d977120d965164fa897b035a078cba49944a9276e6c83657bf851a05f40bd95bf311a4bacae990532f7d68ce4f99b0f13dd5b76a1c89f52dba64644f6509b8a2a236cd7756ddadba27d44f78f3913e2095c0cc975b24a656fc27584ab0832) (ReplayFast.packedGroup 6 0x348464b89f125e2315c61091b133d649bcce699112ade35f49cb8d712e1e1774a5e9962ae1f27cc1eb84eb0582066435189ed358a037cb87948106aa25b4c5a935b33aa4a2a9cbcdff2eb24afc9f79a1927ee3efc16095bb1a6e4b144f88199192e1a8c9788fcf18d638ec62b8c211712507c4b69a3926b65b44607909109ee0ff4dda9597277e2e7412b9ac5014e602cc099396b6bb36c481c89ed04ae6d746b8828d014e4a044b6934708a6431adaecc572b6a317c9ea93f92a163d246908d29378e61fcc8891611f9e31ac71d8dff1af66d74ab799bf31cd431e9ad9904a61f216caa696eca72f4e5cac255bb8d4625cc3f8893ca3632e2460793c6b34b5d6495f8fbf18ae2e24ada8c5f27aa4fe4a858f49214e4f84bba8d211a526f1cab989f3258a64ec64b89ef0d464bc47e78c6b1c7637fc6108e1312da6694bac88371382681c4b692bf1f7e315c5c495b518be4f549fc950b1e92429c9f097751a4234a4de3957313e64b14c9d89f10332325c4f786a325e23f3c6358e3b1bfe30841609b21116224f4ba292d526b634dcc3f88972d3222444cf9911181e4fbc9e399eb2ade35f4d0c93f723621d9cd99927904ae56ec987905d264627b48639989140a55347e9901aa363384c95f92f11bfe661c6b8941f236268e45cf90af28e666548aa59a59b625b7c81c893d1a6e61fc5cf935b0ff664449f793f5334a35c41468c0f278e67acab78d7d343252acb988e271c525b4423f84812df653dca1059a59bfe5d6495f93ef27ea25b47098e3b18ae30845c48d7b343252acb988e271c525b44c52892f2df6495ca0f93bd3349661e14683d710b6661a8d8ce13257e37fc6108b89283e68e485796d11c4e38a484898a5125e495c9df51779c4e63d4c529176b5a71a8c7b9876112ae6b4c8d897e32d8a1b7ccee593baaee5d628e7d7bd25b21c94cb25713833213dc4f694912e265c1cc0d98132b0a115c941594d98ae2e24cdf994cb43f5b9c82a50219af66d72a40c25703323b1c7649813148a65a2abbcf27371a580cba359a5b3d655babacd75913f16f465c49bd0aeb35d6462b8b892b6a317c61089ef25e26694b9a8c9737a6303c9e359a59712315cada89ef2eb24bc462f8c2118d63f3c6398fc5334a303c9e35759aeb227e2c3dc8b10bba1e24bcc9988aeb3599469b8d871bfe3efc5c493d518ae4fe4ada950b13de5d64b9a8c9727b2676cc689a352ae661ecabb89f71ae64484aba93ed24564fdca40957713ee27bc7df9b0f0d4627cca5e896d127952066d89b0f224234dcaba922b2e62458471d8dff30fe35ec6c796fb1c0e666ca4057ddaa3642c4cbb9763054e5f7402887fb20424d02abbc9ef2eb21a8c4b690f3127961ee7df8b8927aa315c9fc95b513de5d64b9a8c9727b25994a8599db31a234dcd1a95730d464bc46c38e3b1bfe3084709896d0d1e270c96e9b61370224f448989f31a4261fc8e587fb2f1234a47d3943336da4fdcc3d9121297a0a34bf98db12e6263d4abb86a312da24f43fb94a5338555de6b98d7b2aee363c71396fb090211fcd0f965929ee508c760989f283a303c8e7956f081264eac3dc96d0d4624f43fb94a5338627dac9dcb9d2765630645889c312da1a8c2ee87892a866304bcc90e4aeb327bc35192f12cca34dc6c38e3b1bfe3efc62b8b892b6a317c9ea93f92a16429c6108f4927c26344d1a95732eb24584c9d9121312a27b45ce9597277a61ec7df883b2ec652d2c3dcd732aea48acc3d97bd25b21c94c81587b992e67acab88d7b1b1e68e496e94b51a4255bc1fe8db130f552d6bac993b13de3efcc4a89ed18422e245ce9597277a4f5462b93f92b6a542c8538c5f1e924f84b3298d11a6e68d4ab98d8722424fb48b08fcf18d61a8c9788e3b1bfe25b496e94b5127a27cc690987f192e4b14a5e8d29286667ac6078db127ee5cc4ab792672f766df2c9dcfbf2cca27bc62b8b892b6a317c9ea93f92a163d2485393e12eb264ec4f88199192e361cc688d37346a55cc6b8957527e227dc41d976322c21a8c9788e3b1bfe30844b692dd127a3484c3f87fb1a5250cc6bd93f71b1e6bdc6c38d7b1b1e3efc4f992c51a4227c40cc8c9709ee45847e78c6b25e2599469b8e3b1bfe315c6108b892d3247e4acb8c0f278e67acab79a37283a59ac9e7903b20564f3471996f91c0e5f9c8488b9d2a3665d4b83928ab5ef36c4b98966b30fe35ec69089f31a6e55d427b91611bfe315c5c49b5d279e55bc81d99eb20564f3471996f91c0e5beca8d997535ee6f42c9dc9f710765d8ca5ac7610bd21a8ca5292dd371a65f44f987f72286665ccc094b51e5227b40cc9279014e5c4cc7d993aaeb33efc5c493d518ae4fe4ada950b214e317c7a493e12cca634469b9a352ae627bc35192f11c7630844b692dd127a27cc690987f1a523e9ca19975937ae1a8c4b6893d0fee4b744f994a51b0e38ec2f4876122863d4cccb99811e5249e4dba89ed0332522450e8051014e36c4c3a9a3329f64562debcc97297a36c46c38c57181e4f1ccf5956f1afa363c8ac57599bfe3efc5c493d518ae4fe4ada950b214e317c7a493e12cca634469b9a352ae627bc35192dd1a423e9c694987f28664fdcc888e1313ee35c441d97632eb2361c35192dd30fe35ec6c78d211a5234dcd1a943312da24f43fb9b6112aa4b54a528e3b1bfe)))) (q (q (ReplayFast.packedGroup 6 0x1cb48a8928ea13b2e249ea8c5727f256d4a8590a718be3d249f08c6b18e642744f6825703323f3cbac84ab1f7e4b145cf9a1d138227dc41b92bf1c2627bc9788d711bfe3084d87931d1a4213bcaec9173353a325cc488c0f208634a495298e727de49bcce68d7b34324fdc8358d372ade507cd1c903b1b62037cc1d823b04823d84ca18e072122126c24989ed080a34dc12b81991f9e31ac9628b9f277e46740539833227a476c1c381e29ec327b406f84051bfe63d412b8e1b2a4e55acc7d8f6130b540ee6ff98f527fe35c44fb8b892df6381c70d952727a655ac81d8e271c5240ac497893124e6495cb1f9424a0d725b44f6825703325b7cb0c906b326e1fc446998df014e101406f99430d22668cb52904f206e126ca1a847f32096a764e08837263a3ea4d0386a3302e22c44f68ed90ec217a4d4e96031e4e1d0cd4097472fd660ac8609157224e1974b76939310b21564b52509db43a27044fb883713de27c434f8761116217a49c58f7326021dccb278fa9134a5fae4b6974735225faaca6cd371a7e6532a77c7890d1e270c4b686a329dd5e96d3b94952b7e4bacdb95a1db43a1a3c4e189f717124f5462b93f92b6a542c7df975913de5e9479e8c9733b64f646c392f11ae237fc62f8c210d4625b4d87909d122627cc690987b2bb227b45cf9173181e4f1cde98d29254a3e9c91889ef13ee3efcbd2896d343a1a8c4e1909d30f65374396921aa46336c491893f51a6e679ca4197311c2637fcc7a93ff1b0e35c46bd8d8f13ee2e24d2893b32ade5074bdd8e071c36549c9e9956b2076389c8158481126249ccb1e90dcb0670b0c2499a7702f65254995944536e669047c85a1d9ae22e249ea8c5727f256d4a858fbf2eb227dc4f797a51e7a325cced93d918be31ac6398fcf31225dd48b988b11076361c70992f11bfe3084d8789f31a424b146948fa7378e6874acb99190bba34dcc3f979928664fdcc198dff1ae22e249ea8c5727f256d4a858fbf2eb227dc4f797a51e7a325cced93d918be31ac6398fcf31225dd48b99b0f1a423e9c6949bc725e220ec4f99a1d323261fca1993f71b0e35ec6c788b10bba5e6469b9597258a5d8c7098c21236267acab79a3731ea4ffcb5d8b9d181e5f9c7038e1b2a4e4f4cab5903b2fca40aca8d8ebb24e560ce6d8939135de5cc43fc87f731ea4ffc9ce8b9d37a267acab797bb1c0e549c6079267278a60cca8d92732fca50a29cec96d0c7218dc3189aad245d5aee161896d0d460664b4682573286037c249849b292a60ecd9996bb36e608ec12095bf2b164e748b781af26ae455c317908cb43b325c62b8b892b6a317c6358c731f9e62449ea93f92a16676c6949bc71ae24f64bba91731f4e5d647df89f72ec606646ff8c2113da2e7c12b8c0f2086639c9379a1d28664fdcce889ed014e095c0cc968d058625b4ca1949101be5a04249817b09365254c1d96bb288a65ecdb9823b09f24004bd1931d273a13bc0da81af27425d2423b8912b3a336c47098dff2e6263d49ff8d871ae235ec6c78c6b13ee2e24c849a511c4e38a482a893133a1506660789ed2b2e2e747df8c5718422e24a5494191a423ef469b59d19b0e35c44fb8dff283a5eec7038e1b2a4e4f4c81d902b24e638bca1299d11c4d5e964f789f1192a450434f8761173e17a4980938b1ee6687e6b88b8927aa315c9fc95b52a16676c9ec8c5f2e6a31ac6398fcf31225dd48b987730f0617a44fb88b110761d8434f8d871c264bc46ff8fbf184225b4d879a812e8e6f044f98d21352225549628d29254a3e9cd0f8fa92f4a679c91594e1237e34dc6bd93f71fce363c9c99a390abe63d46078ff71c664ff4c664fd38f6e3f4c9c0546faf4e20dcc4c50cb919623542f490cb28de1dcc9c55a1f8f061dcc90e59099c2637fc5c4973134a263d482a8e332f76633275dd3c328493ea64cf8fa8b4a369448ce8ebab063070c967976d28b964ee120958aaeb327e4bac993b315627bab9ecc57246e5cf4a3598313212687ac55c96d302e5e24be651d992da43cc49e5177ae125a12d02d789302d44464e2911132ca1c7c90d4ed19da26e82822c8473406529475f593b9712315c6358fcf2b6a317c639993b3122325cabb9758a0873084821516b971266fa77ed1551dfa5db4cca59a593e2450cd2d593b93de6c3cc9d54a9971227b45ce94a8b27764ec64b89ef25e2315c5c495b518be4f549fc950b1e92429c9f097752eb238ec6ff8fbf184227cc69092c51a526f1cab999a513ee35cc952916b22c2303c9e399eb24de67346bd90451b625b7cab7941f32925cc48909b08a2d727bc978993b1a4234a47df8c57171256d462f93d527f2542c7a490a727c25dd4de39573334a27dc6b992a5192e1a8cbac8e3b1bfe3084709896d364224f4c3f8d7b22d627cca5e8fbea2d736c48b58e271c52629424091b5181e4fbc9e393f533d668148bb5b09a7de5bec9fa9b08a08b27cc4fb828d13e2066435182c107ae54d4d82896d302e411449e92d526b625548ec88972d3222444479721267e6e8418d83191da2463c8c29189328662ac12c861713da4c8c80f9726a2ef6524b988dff1c2645dc8b559a59f7e315c5c495b518be4f549fc950b1e92429c9f097751a4234a4de3957313e664ec4f88199192e27bc3519759334a56ecdae97592b7622c47df89f3258a) (q (ReplayFast.packedGroup 6 0x27cc8039207202642c4c834f4faeda44da8bcd01322f258dc80194370bce3d3acf8d30313da095c7df975928de27bcbab8f3d24a656fc8c780db2e124bac0a495eb361e27ca88ed4e509d64474cf88f32b36727bcd878fbf2eb251bc98199b3083e1084b91948913e566ce7df975928de27bcd8799b2ae9b5d3482b9004b3670b5427589f3051a12ac1eb8f192f8e58dc04692eca60727e47df9759260651bccd98fbf13e25d6498184190d6e51bc2f489ef22821d844f691f51da2158c4ab997f1f825174af59ba4b36727c435b99b313e627bc8a09af927ce27b2cd9c9f108321adc26085e909d60b0c255998b336627bcb4f91411ee6696c9c1930113da5d1c0cf9279081262549f3889920ca561cabd9214b74b158c4f88761116e3dcc9809ba52e3d3b46a9a89f3282640fc2558ed0a60727e4981914113dd4c0e5c493d518ae4fe4ada950b192a676c9ec8fbf13e217a46ff8c5f13de1a7c3b0938b0efa1e0c3b98c6b1f9e31ccc48977526063dcc9809b7713e634849628d29378e60fc82198e724de6734c888fd72c6255bc6be88471b62384c4b6974725326a44c2296931ae66c5483f90e09faf3efc4f8975928de17a44f7869f0ec24e2c3c193031ee64c04dbb89f3258a348464a8c57171256d462f877d18d631cc7e798911a52410cc73926f339a4f549fc950b33b64f64bba9bc7307e12ac1618fd72bba067c6d8927934fe4a646b95a7f9bfe384c6c391211a4234a4d3f922b2e6263d47d393f513da10246bd8f2f1b1e3de4b7d97bf34f16dde3b09b772b024464b3f88b71da66e94dde8fe720f268eca0794090b653f5e5c493d518ae4fe4ada950b192a676c9ec8c5f13e25d64a378fbf0bd227bc34f876127161df46358c731f9e6244bba93032086639c6959bc7307e27cc69092c52bd649bc0a699cd248a3bb64f984ab058627c43b095dd033e4c0434f8f731b624e2c93c89ed12da5d1c94c84091ae635ec7978eed2a663f5caff4f2f9a4227ccde389ed1c2637fc6c38fa7286644840538d8f27ea5cc4b7d98f51c0e549cc1e831d35f659ca981cfbf2eb251bc4f789f10bd21a7c3b0938b13da0b544b693031e5e067c4f9941307ae3f5c20f842128853f5e4f984ab13e21a7c27595eb2c6e5dcc80996f70db254ac27c8fd69e5f27c434f93011ee645b2a17c9f10e3a1df4b05942f24ee1ac48845bb9b7725efaa37c9f928de27dc79791a32eb242744f78fbf29321774aa188b110760b0c351939125325d8c49b9a9524493cbe4f78f2f29336c3c4f94f2f93de51bc8d19735192e27dc41d8fbf213a5d6420c9779181e13bc4cf89a5331654a479789c524365e24b5588d5119660ac87ac6a312da1a3c87a94990df53cbe6b88c57171256d462f92f118424f1cde98b9f13da3cbcd0b95711af634dc9ea93f92a16676c6959a7f27b25dd48b989f71b6245846ff8fbf1b0e4fc49fa94832e62363cd87999aaa531a8c3f8897322fa5aac4a69528b33727dc41d8db11ae25f74ab7999aaa53471c40887772a51468e4f791a3361e27ca8d1cfbf2eb251bc84e89f73366468cc8c84ab207e0b5426082a707fa5e94a4a932b2062068c0719a6305be5c2caea51a3a13a3efc4fb975928de66cc41d82d513da22c481f817d02f612acbd29753292a468c0d18ebd3482511427784e707a6560ca8151a38832662c202817d02f612ac16a97a52ea6068cd2090b1234643baa37c9f728de20ec89e91510bba3efc4fb89ef213a41cc0cc88b110765d6420c84c1058640fc25586a32722646485a817d126e1fe43fb97632f160a9c27b9a9521763eec8189283244641d493c820300c648bcc9198fd210e402c04f9076a2a360344f9513d93de6c3c4f68fbf13ee27bc84e946f20e620ecbac89f321770b0c12b81992ec613dc053970731aa42ec85891a380a2468a839c9f10d3e17a49808f73253151be84e89ef13ee51bc8a09073227a20ec8a0975908323efc81f99192e8a13bccc59150a27b42744f7914120e647044f9515185aa130415383fd2f4a454489e9031326941ce7df975920e65804d8789f2ac030ff4153903f2ea605f4b38546f93de6c3c7df909d2eb227dc4f789ed28de58044f984ab3769580645889f10d3e1d842f4938b26023dcc7d487732c025d144d297eab3375beca0e8e072846509cccd9512a13b5d6484e89f722d6550cd0e89ef340653bc4b68f8130f545ae84e89f7343a40e44f7909d22d65dc4d0e89f711625a64cb1516ba2d642748e09a1ca2d742744fb9a1d207245ac4f7909d13ee3efc4f99a1d2eb210142ee88b12282473cc8c96baa2d73f3c62b8b892b6a317c6358c7322d63f149ea93f92a163d246908d29378e35c49528c2137a22e744f7909d13ee22c42ee9799214e4f84aec91731f7e27cc96291410332565cd0e92bf1c264bc4bac8dff0d46473cc8c9963192e34dcc3f893533d6303ca0c93bf1af64fcca0f9091343268e470398f51c36549cab5915536d6584ccbf574d93da04bcba65639976a2eccb73919d0caa58e4c8293a105123ccab1cd6e7314a58e4b249256ae7b27b412b974d025a5c9cb78509da13a27ccd8789eea46f315c5c492372e7a3e0c80a978f33ed6536694994ca2a35d54bd25a03a99a24e48a9c7bb22a542764fb89ef343a427434789c1106e605cd0186a312da43ccd0399c31f52) (ReplayFast.packedGroup 6 0x5c0cd258b8927aa315c9fc95b52a16429ca1d8d2127c6325cced95d90a2a36c4285851113e62e7c9628dff18be30847e7819904ae45dc6b8917334a227c4a1d89f31f7e0b0c4b689ed08125d64b819a4b0a2a22c44e1868f225e123cdc0921b26521cb48ab9bb2b4a331ac63998911a523e9cde393f51f526944b6e87f130ba63ecc1d96ab13de303c821823b11b24bc4bdc98e72c2a25544a6926f237e673482a94331af6507cc845a519bfe50ec6908b8927aa315c9fc95b52a16676c85393e32bb245cc7e78c5f18d631ccc488fa727ea34a4de389ed1c263efc6c38b9f13e64b146108d3730fe50cc6bd97311b1e63d4d2893bd337e47ccc7390112a1a55bcbdd8e071c36544ccda8c0f2a364f12897d06d0bce44baca6d75913e25c0cd258515287627cc7df89ed329a42ec4e29a0724365de4bc4899f2d5627bc46588d5305643d2ca6d759092e27b44f88fcf1382384c7df9703257e5d64d258b8927aa315c9fc95b52a16429ca1d8d2127c6325cced95d90a2a36c44f984ab173e4b146ff8c5f184225b4ca689c111621a3cd2191530bce56348cd96ff1f123e3448688cb0de61be4c0387771fde5d2c98c594d98d631ccc488d29378e60fc8bb8d71344a4fbc9fa96df2e8a34dcca684ef1af658e4d0c99bf2e62639cc7a956f27fe507cb7d8e072a4e386c9e990a5205649ccdd89424a2ef57ac0a49176ae97267c4d28a049da357ac0a499f0a2a7454cc445703aeb2125ca1d89f313e227dc7df95eb029245da771c9ed080a107420d92f928f2540402b8ee32e064ca2909c1db08cd3b8e4f68ee324256b4e4f89ad313dd60066c7922b20413bc669b8d291de237fc9f793f518ae3c049aa980122a946d66b989f71bfe4d9c7148931090246d49f793f526a96eee38e877d37754d566ff9a19283e5cc4b7d99b3b1ea381cab4d3ff2a4e55a2a1ddb0f13dd58f66c798f51c4e38a49ff848112624f3cb1e943b21494c0e4fb912109d668e4c7a93ff279e429481593cd1c665f941dc9b44b37b34a49158d3f2e626734cde9b08a04368e4d8455f7874e57da882c9570d4625b4882523793ee13accc59ac5051a3bfcac2577598d634dc62b8b8927aa4fe4ada950b18be30849e3941534b24a9485393e12eea34a4de3983f1bfe3efccf5994d246e40828bbc9ed04ae5d5c8bb99f0ad675acc815546f8e3e57a2baccfbf2eb251bc98199b3083227bc9aa8ed113e65d2c161903f051a12ac0bd817d2b2a27e4234819932820a9c27b98d3311a5d9cbb484531dde5134104821503d2101ca909810b28317744f984ab051a13ac42388d72f2259b449a96372e42650404698309da36c3c4f753559f7e5d64a379303336627b49aa89f3207e05ec0be99f0ae9727cc146974b1da259ce1eb9b04a6ab6c3c4f759b3b36627e2cf8d2532ecd66ce4f79b0f1f7e5d64a379303336667c49aa967311ae211c4f9828d058629d42ee89ef033213ac24d98172f2259b4b0f89352e4257fccea933f209a0c648ed9831011a021c85892eb02966094767843b047609048c7847b04b247fab39cc57171256d462f8fbf2eb251bc98199b313de4bc461093552ce63cf464b9bd313e60a341618a7533e20664246849b31d225b44f9828d058617742bb98df2dca6a5cc8c87f12b9a5e9c42795ff235e48bcc298ecf23d963a6c749bb9313e69aac74cdff336636c46c3946f22422e249ea8c5727f256d4a8590a71a424f8c7df975926063cf464b99db2bb234a4de3983f27da4fd4cf885dd1c2661fca19957f2ddd59ce5c48c0f278d5bbeb9896ee9ef327cc1468e271c525efc240892f12623de4799557fa242361c7e78db118ae2e24b7d97bb1b1e55bc6bd98e71ae659f482190f318d54d564f79b0f336667c47df975928de4c0c4f792f10332384c2758c57171256d462f93d527f2542c8538c2113e63484161828d095657ac9f18c0f1e3205249e3941534b257649aa976d0ec2457cabf8c972c6e59ccde994371a526f1cc1f98e9108e68329aad46f2eb227ccaf58149029a0a34255990509d63c647df82c312da27bc3518c0f33e21774922935527662704c5253b397124f5462b93f92b6a542c8538d2127c63efcbac946f260666cc4f792f118be30849e3941534b25764cac9bd31a526f1cc1f89f3258a67c4acb8fcf1b625d5cb848b9d276649bcce694a91bfe384c6908d29378e50ccb9898f51f4e4fd44f984ab051a0b0c2ee97bb1c0e549c70d983d2a263b047ee5355a8de27ccbac95eb029a3efc1619303336627bc25586a3248a0a34c8284eb1e3225b4cf885dd25e236c47098c57171256d462f8c2126aa2704c525355971227cc60793c72bd60524275828d09563c6416192c51a421774acb81991f9e37fc6c3975722423cf49aa95bf2002325c8c791851e3e52ecb0b900930c26f4c12b8259048206d481a8d731a522e74af29b832dd24a8cd4b99e727665e9c3fb8d372ade3d6cbdd8c6b259563a66908d29378e27cc1f089ef0ec2325cbb69521258a565c0cc8db109d637fc62b8b891f4e5d5c9fa98e9173a4ecc93799cd28665cc4c7a91891d9e5d9c04391fb038a07ac82b923b227265447e95057b0ce544cab78e1b2f76381a7e9c4c51e4146268c4817d31a552a6ab794a9225631aa7eec31d2fca191cc8358d3a6aa5d9ac52d8a51e66634c7ee8fd29e67))) (q (ReplayFast.packedGroup 6 0x3efca1d89f3285e5c0c4f890a713da0b0442386a3358a472cbfa92172efe1fdc75f9481033213dcd785713ae2650bcb8189f1214e211c90a86a323b15e7ed6291f12f3e4a2a90ad7590a2650ec7df89f709d648544b9819937a94856a1d97591f7e27b44f99ac513ee0f5c275828d080a0b041e48eff23e248544fb89ef0d460a341eb9b0513da101416091cb2fea485cbbf92370fee3afc0cc8ee2a42b10eccea814b2429429e4f7943b285e27c4de3819912da429c95f8fbf1a422e2462b95b5192e5b7c6d8970322c238ec5cf89ed18be4bc4be687fb21e631ac7e78c73312260d46b88c0f2ee960d64f992c527aa315c9fc95b52a16676c6908d37317e3f3c62f8c6b18e66244c3f93e51e4e4f8caec9a4d22c230846ff828d181e410cc73956f1afa68649b39731306a6c24a1096e7233a13dc20497072b096f1e8e58f4513dd429e6b9943b285e5b7c62b8b892b6a317cb8189f313ee27bc9788c97173e30846079a2737a661fc6bd8fbf258a4f549fc950b33b6348469b98bf344a3c9c9f195d9349a36c48b08e3b1bfe62accf5956f283e6524b98912136115c0ea17957713de3efca1d942f12da27c4bac97030a2627cc423819913824c7427790a737aa3f3c6358c97258a315cde3942f12da50ec4f9975913e21a8c9ad97cd1f7e5c0c28989ed080a0b0406f88470332270498e84ef37aa095c146885710b60f5cb9099d5112e661c30d976d304a5d32de3cd7125e24afc6908b8927aa3c9c9fc95b52a164f8cced95d918be31ccc488d29378e60fc71d8b9f184237fc607904331ce49bcce693e527de35ecd0c9b2127ee34dcab793bf283e3dfc7c09a3924ae4d3cb685bd593da101406f89f3058227dc14683d713de1a8c9ad933f06360c64dea89f7011a502cb9e5bd5a162052cdea9824a14f50bc8225703a87634845c493d518ae3c9c9fc95b52a164f8c64b99db2bb250bc4f88e131c762e7c4f68fbf13e64b1462f8db12dbe5c0c8539131033234dc63592bf1f9e62fc6399a4d312261fc9f28f471ae264bc4f750a79b62325ca1796df1f9e5c0c898884713824c7427789ef1bfe3efca1d89f3258a2e249ea8c5727f256d4a8590a71a424f8cced95d91a6e62fcd268c5f18d631ccc48987f27ca4afc9f793f512da38ec5cf89ed18424bc4351935b2c724ef4cf5956f1afa6864b9896d1181e6e62c97cdff13e64b1469093d518ae3c9c9fc95b52a164f8cced95d91a6e62fcd2692bf1f9e317c639989130fe4f949f793f51c7630849788c0f2086639cab78d7d34323c04b98992f37713d1e6ff93ef27ea2e24ada8c5f18e66244c3f8e131af64d547a3956e9e4f4fe48535131992e50bcb6f8fcf2e0636c4a1d8c57171231ac71d9130ae074114a17d7591f7e50bcb8189ed1e4e0f24c4c57039f7e50bc79382a713da1024a1d89f305865c0c255841909821adcb019895014e13dc4fb9ae520624a0c4f79bdd8bd21d84dee9a5a9e4f27bcbac97032c0650ec4f98fbf285e1adc7b987611e4e6eecaca89ed106e0ee42f49a5b334a4c04d34819f356213dc84c4f27ae063c9cacad43b13e63efc1619703095650bc20c86b72c065d644f689f709d60a34af59595029211a423596310a1e1424a9a97c723ea5c5c92f8253354958c64f989ef1ee61d844f684ab08320a34aca84c1058617a4d2d93012c62067c27589f3089e1144b7b98091f2258daa17d759285e5b14b01970328763efc5cf89ed07720f3cd0f89f309560b0ca0991f533b24bac4f78ecd0d3e6dd49c15a1f93de1adc2f48c9527063dcc9809a1eb34b27cc25582c305120c5c99f59d993e613ac14697c72c6e3c64cec542fac065c0ca1785e92cfa1adc3fc87f7334a27baa17c9ed014e3efc204943b13e612ac161975913ee13acbab942f0a1e1424be3941307ae6c04a2d91f531660e6c21090012b164be4766950ea85f5d6424b943b1a42580c64a89f32e0627dca178fcf18ae2e24ada8c5f18d631ccc488d290bd236c49ea93f92a16429c9f199db2bb235cc8b989ed1f7e5b1420484ab05864b14af589ef2086053434f876131ce4914d34926f339a35ec797542f8bd250bab62d6032e065b1441b92110e461c944e08fa9340e25b435b85e911626f04d4090cb129a27ba9dfd3d527f256d4a8590a71a424f8cced95d918be31ccc488d29378e60fc95f9a2527de61fc6bd9a1927ee34dc7098c21181e410cc73956f283e68e4c7a96d127fe42449e793bf214a5b9cb59592fada24674dcc56c5a87627cc2558fbf058627b4bac89f709d60a34b62850f0a1210141eb933f092e58dcd70808d28160f1cc97958aad8b50ec6909603192a5d644f9970313ee5b147e78c57171256d462f8c6b18e6624469493d527f2542c85393e333b657646b991731f7e17a4b0c987f092e1adcaf589ef029a1d849228eecac3317a4b0c96310e4a6132898d3d527f256d4a8599db1ae6348462f8c7331224a9485393e32bb245cc4fb8e131bfe61fc6bd93671c4e46d47a3956ead8b1c743be96c50d6a1ac48985603ae063cf47df4f278bd23c9cb019298ae0750ec4f984ab1f7e0b0cbac89ed13e21454b819a4b329a10248bb8419054e130485d977909de267c4d2984b2a526dc482d903122ae626427b89ef13861a3cbf99b952f6154a6a9489eea2ef5d6424b89ed1f7e6534204975913e2) (q (ReplayFast.packedGroup 6 0x20ec7d4896d116217744e0974532e64c3abdfd0431b0e3e9ca1998e733b24fdcab797bf27f669727abcd711eae22c42ee97990d4625b44e099732a9a6ab487299649eaf3e9ca1993f72b6255bc82198e6a1cb1a2c8728a8531ee1be2d2eda3734b94d66a1d89f313ee0a34baf83d709d65d641e48eff26b250ec4f983d709d60a34bac85150a263efc1609bc72f8e675499f900506360c640a5843b1eae5c9c0cc92c6aebf50bc2ee975f2cfa6304b10c9f12c424e92c60c9ef2eb250bcbaf943b1f7e27ccc608c9737a61a8cd4a86a335de233c46e883b0bba25b47d49b6125aa2554a70954d22ca6ab43459298b52b0a9c2ee967d0ff66bbc8cc88b11076106426085110a166a5449b8fbb338259048189a89033243cc91184f724f2092cc9194d5242563062ee97bd25b21c9494c5bd39f7e50ec4f992c51a422e249ea8c571e4e4fe4ada950b27c634dc9f499db317e6934a1785dd2ebe6bbc46e88cf11625e6483f8e1325e240e46c3967d1b62317c6108dff37a635c4d1293f127ea1fe43fb98c1273a6f4488599eb1a5261fcab794332f765bbade9d43b13e63efc9628d2117124f5462b8f2727f256d4a8593e31a6e4fa4ced98bf349a50bc2ee975f2072361c6d88c5f184237fc89093ed27ea6f4c5c48c0f278d6f4ede98d2930fe50ccb9898f52a26386cabf8e06a0ff4554cca87670ede41fabafd42f2ebe27bc82689f72eb250bc2ee943b13e63efc5c49527282a325ccac821d044a08a4b9a84f723aa635490f90b12ba259448789562a82b37fc6d889f7224234849ea8c571e4e4fe4ada950b27c627cc9628d3727d235cc8b98d8722c24bc46108c0f278e317ca0a9a59317e689491597310d466f4cc3f8d7b1b1e6c24153828d0832130416184ab0a22142caf5990512da67040a6844f08a6546493f979d1386607499b915722124974bc596c0b61338ecd845527a85e549ca52896d2f9a1fdca1195f1192d508ea938e3b1c264bc46ff8db113ee4134890943b1a422e249ea8c571e4e4fe4ada950b27c63efc4f992c51a6e4fa46b991731b0e4fb49fa8c5f1842676cc5f9a2524565cc4c7a95691c0e5bec6c78d7b30fe6f4c60793c6aebf45044f75563aac65d7aa93cfbf2a4e3cf464b5527aeb250ec4f98fbf0586384c9788dff1b6227dc82691211a422e249ea8c571e4e4fe4ada950b27c64b1469b93e91ae645cc6c393ed27ea50bcacb8c5f1842676cc5f9a2524565cc4c7a93ff091e125c60793c737a661fc6bd8d8f2df6381ca938e1b27a642948159273284a508ca0e956f33d6685cdc08b9d241a3b42826d42f0bba235c42389ef209a325cb0f92d8a09b3efca1d89f3258a35cc69b8d2117124f5462b93f92b6a542cced98bf344a50bc2ee88472eb2235c4fb966d2f223c9c9f193e922e636c4acb8c5f184237fc97897f70fee41348b08c0f278e6f4cc3f8d7b22961fec27589f3051a106425585110a1624d4c59916931e2626cd44808d033260c28a5ce3b1eb6452ca0f994922424082826d42f1b625d642ee97910ff6235c4fb943b13e6211cb3686a325e23efc9628d731a6e34845c493d518ae4fe4ada950b33b662fcd128f2727c64fa48b98c5f1842384c4b6935b209a1a8c4f9896d26b606642ee97910ff60a3424b99413209413671d8c0f278e6f4cc3f8d7b209a404ca8d90451de141364f9828d209a36c46ff99b526cd50bea17966513de50bccdf8f452b75536e3b085e922e25d1aaddc6a31ee61d842f4917112da5d1cbe64f459f7e50ec4f98f452eb266fca1789ed2b76102410e8211044a536cc859735337d642e053949112da5f341e4883b294a1fdccbd91433215536e4fb84eb07ae536ca4891369e8b66fc3b0942f0d4617a47a28fbf287627cc9628d2117124f5462b8f2727f256d4a8593e31a6e4fa462f99bf2e6a3d24c5f9a4d2eb250bc35189ed0bd21d84d3495bb014e36c42048e3b0422089476c904f20d2455cda2883b116259f485a87f90fee450ca1c97d13466606c348948d12da63e4ace5b459bfe27dc6b9989509d6457cd128e13336a5d427a2cf7322e25d1cdc659bfa87627cc4f6942f2b761a8c4f899bf1f7e0b047a282a7368a037c8ec91f8b68b6b144fb828d09d60f5c9299293368a536cd5d979f28f25fd49064f4593e25d64cdf89ed01be14342898fbf287627cc9628d2117124f5462b8f2727f256d4a8593e31a6e4fa464b99db317e6934a1795bb1b0e38ec62f8dff1c263d146358fcf2db231ccc488d291f4e61fca1993f727f64f3c852902b279a38ccc7a9a372ade410cc7359bf9f7e50ec4f992c51a422e249ea8c571e4e4fe4ada950b27c634dc9f48c9733b662fcd26942f13e256ec6c38e3b13da317c6ff8db1337e45849f399bf285e1a8cadd91d91f7e27b4c4a89f6a7cf31ac7e7989509ee06649f38c7313ee35c4c059891344a5f74c3f9800b37f36c47df943b13e64b146908b8927aa315c79393f92b6a542c9f18d3727d2325cced98bf349a50bcadd8e3b18be37fc7098f4518d63f3c63998911a523e9cc3f93f528665cc4c7a95691c0e5eecab799bf31cd3d16a17896d2f9a1fdc7a28955294a1a8cadd89c30d1e244c83e87c3280a47649278ff52eb956eeadd942f2aed56ee4f7942f2b76429ac00cd7b3001429e4f790a71f7e50ec4f989ed2e0627c420282c12e26) (ReplayFast.packedGroup 6 0x55cc64a99db27c26344cf099111dfe64743fd9b8cb3c327dc6b8883b2cfa67848b987f90fee34848a198bf236e6894608909318be31ccc48981721b5647679a828d224250bc4fa89ed00b63cd4204991d2e6a5844ce48b8927aa315c9fc979b1e4e55cc64a99db27c26344c8885e91b623bfc71d92c504c63f3c6358b9f1a6e27bc6079b690ec21ab498093cb212634847b9948f18be62fc94c94db36ae31ccd268d731f1e4ee4c489a2531423c029f9d91d291e4012ab9d911285e27d476c99c8b22327d4a1789ed13e2644405394e6b22327b44fa84091dfe27bcc8887fb12da5f32c88d73513e20664a1789ed04c6523c69b8b8927aa315c9fc97352f36325cced8fcf18d62e7c607909318be31ccc489a351dfe27bc4b697cd0fce3484694987f322227d479393e131a255cc6d88e3b1e6a50bc4f6826300b6384c6ff93f31a6e2e249ea8c5727f25cd4bcd8c9733b63f3c6358b9f181e424c62f8c73312268d477f89ef12da5f343f38d211a5261fc4fa8f2727c26344ab98db11c763cd4a1789ed04c6016c7098dff26ce22c4c8e9b572772639cab799b313da098c02d935910b66724b089771349e5bb2cd9cd871f4e50ccbdd9a3727ea66ca9f9c9f71ae235ecc8e9b572772639cab793f326aa4afcb1e53679a6e2e249ea8c5727f25cd4bcd8c9733b63f3c6358b9f181e424c62f8c73312268d477f89ef12da5f343f38d211a5261fcc8889f51e4e4f84c6895731b6238eca1789ed04c6016c7098dff1ae635ec9b38e271c5211fccd69b57212e67acab7941f236a65246c38fa72f765cc4890941d27ea500277fd42f255227d42648f3509560b0c4f6826300b627bc77f84052f2a6cb48c094ed063a27dc14684eb07ae47d4d52900502966efcd6b4eff93de27d4a1784c91e6a12ac16189ed2e6a098c02d8eff205a126c0ba849f358627c4d989b49033e27dc204828d09d657acc649181358e3c64c82814d20a60c7485891df32d2404c348890b121e24cc4978f969dff27bc4fa942f1e6a5cd44f68eff081227d44f6805b04c612ac26494ed13ee13ac1469ad70bd21ab416191811dee42c47b9809b011a536c98b96b72dd2598cbd3889a9dff5cd44fa942f1e6a27b44f884091ded6a964fb9aa506923bfa77bc4ab13ea1324161819913da098c02d9181358e0c748ef8ef7033212ac4f68263051a13acd6b97cf2582083406a80db30c93bde4fb883b263a13bc77b814b35926b5c87393a105c6028424b968b23493bde0cc89ed04c6016c85892c11dee035406d820d23493c06c73987f1af63c02ddfc9ed080a098c02d849b09126efcd0a9af313ed3cd64f79b0f13e53c066ff93ef27ea384c78093551e6a492a90cd2192d9a4c5ab73c7fb358d57c6879967cae6b27bcb9a89ed13ea1024a1789f533922e246ff942f181e57c4c2089f5258a34dc9ea8c5727f22e7c8498c9727b24fa4a8599db13da27c44f7805b2ee2037c06a80db2dce08341108ef7315627d4161918125d65d6485858aba8763484c5f9a4d31561fec4b697ccb15727b406f8db131566f1ab73c9ed13e2037c6d880db01aa5dc45c48dff285e303caf8984113ea4b1469b93d518ae4fe45cf9093192e4f649f4950b33b627bc4e1805b234a38eca1d8d21317e6934b73816f2b8e43c41418ef3302e5e244b697cc9de725b4be690f32f125bfcbf98ef2adcf27bca1795f113da27c44fa80d501b64694b7387fb12da5f32b73c9f52be24b1469b8b8927aa315c9fc8b9f181e424c64b93d927d2542cced89ef1bfe50bc709977113da27c406f80d501b64694a1d8d21317e693471d8db1308209744e1805b3156361cde38ec12a365b9cad196f5013a4fb4ac796cf31223bec7818d2930fe5ba4aab9433249645642af8d8f0c2e35ecc54921b1ae56f1e71d96ff12da5f32b7fc9f5258a270c70990f32f121fe44fb8d7326424424d12868d2ea266ac18e99b4a87722dc8e187e72806537a8d2c17525d64692af8c9ef361e27cac20c4ef09d66104bbc575982964b1c9d0506793da097406a9066b35725b4cd58f92a85f50bc4fc568581b65a12a17d42f2eb245044f75759aeb257c4a1d8515364227baa1dd43b1f7e5d64a1795f10bba236cb7f89f709d627cc14689ef36420b0c25598672dca125cdcf9ae0aebf5e8ca3b563d9b0e384c6ff963ca6b320dcba255f1abe250bc8a089eea1b737fc6c393f127ea384c6908d2930fe58f6a198d7b2e6258f486d55f1abe24d64baf97590a2a3efca1d942f03326f1c4f7883b1f5225b41e483b9077e17744f982c10d466d84be692d523b22554448989912aa1a8c41d8fa912da22c42ee89f313825d14cb9954d355a5bb4cb288530d160a9c8b294e120360c7c883933f26764cac98482891dba118c2329a10b133626415384f730e202a48c391a7273157c64f793592ebe5d6441d85151f5225b4a52942f1c763efca1d89f31a422e249ea8c571e4e4fe4ada950b27c64b1469b93e918be37fc3519b612f9a4b548ec89550fee31ac7a48fcf18e662fcd2695f1192e6244694987f1eae50ec62b8b892b6a317cbaf975926b2145435191d918d631cc7e7942f294a25b4be687f72be2325cc48987f1a4234a47df89f3258a4f5479393f92a164f8c69b93e91e9262fcd269b6112aa4b5445885dd2f326f1c0cc8e13077238ec1608dff2f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x13acb11828d285e27d4b9a85dd1b6231ac6398fcf13de4b147098d371bfe066412a91b92ad250bc7c982550332588c4fc97350bba27bc8e093712f2254cc3fd9262aad3361c890948f27da4fd4ab49b0f13dd55a669098bf344a48acb9898f52ad237fcc7a819913ee13ac14689f51b623f3c16184ab09923cf4288849734da325cc82989130fe62047038e1b2a2638a491d99b508fa02348af972707c25792ab4ce3b2ad25d447038e271c52620423f892f126261fcc488c970ec20844be7901135ba4bbc79951b793e232543b098912aea64748db86ad0e4a6a84a6d8f8f2f22361c890948f27e248ac9fa973131ea6f6cc3f9a473102381c70d95692a2638ec7138e291ef2132423f95eb34da5f3c86f9659036a5ba49515bdb916e6f6a8dcc9f513f227bcb9a91b9192e3cf4bde51b99bfe384c6d889f7237244846c389f52c464b146b98d3718ae2e24607909f18be4f549fc950b1f263d248de8d21317e6894915973131ea3c9c9f098d122e64fb49fa8199285e5cd42ee8c6b18e63f3c4f79891348e61fc6bd98811b1e381c8ac8e1b1c76544c25599b136623de2bded7bd25b21c94c8151bdac4627dca9089f9033213aca1797350bba27bc2b188b712ae1f9c8a7943b238646f49519bdb2552564c96b927b2d72608a8dcd42f1f2609540cc962313f25cd42ee89ef23824dc4bc895330ff6498e4fa89f709d60a34a4795e524c642c4c59933f23966d827c9cf9313f246e4b9a89ef374e270c2ee97c3107622c487988a51f52681cbcc88cf2f826af44b18a052a9a688c3b399950c2e1564ce19525200e46ec7d557c1ae6a27bca1791b913f26e9c7c990f31386486c0cf946d2c465f044fa84c9232e107ca7157c192da5f32c75c5dd31d628127c9d1b92c4627d4b9a89f913de6e9ca368c970582270c5c4959713ee3e4cac78b9d01be5f044b69abd1126525a7c9d735285e27d48dc89f913de6e9c7c9962313ee0f5cbe185dd09d65714812828d25220e7c6c39121258a34dc5c493d518ae4fe4607909f28da325c9ec93e91ae645cc9f69b052a16676c7098dff2aea48ac9fb9855361e27bac2ad87f1af6363cc2a85151c764c0c32385b926ee5bb439e8739115622ec4478a0512c66af2c2ac9f507fa0b04c2a94bd01ca46944b697cca92f5e249904f9393f25cd488896232e6a27e44f7942f1f2646e2ac7cc57181e563ca4b4f9393ee0a3427589f505820ff49dd929107360e5c1bb837b1f265b0c18d814b322a51b44f8850d0a266a24b9381992f2d645618d9b932a4264540cc9a892e4e5e5a8dcc9f913de588cb9a85dd2372691c0cc8dff1c2636c44fa9623258a34dc4f78c0f13f25cd42ee942f340a6c3c6908b8927aa315c9fc909f2a164cccc5f95f11ae668944fb8f2727c64fa48b9984120223b04d36896d09925f3471d97512dfe45548cc84090c8e16e48c3584193ea588c9628d3713de303c4fc97350bba46e4d029b0f1a422e249ea8c5727f2427ca859333317e57c46b99a251e4e4f8c9f4917313ee61046d889c31c2637fcb758f0513f25cd42ee95f113ee588cd6a850b2a416b56a17817513ea1324b1189f92e6a1774af889f7051a6104d6a95332bca62cc043926306360c64b1b90b125d6052c02c843b35ae11eca695ad593f25cd42ee95f113ee27d4bab942f0992588c146984113866b5496389f5099227dc765831705326bb4dc196952c821fe4043805930a54b1eb2c814b1e3210ec21092c71e363c7478a847b08ea5db40e19ae3010e0f848e24f059c765d447138e29336a11fc240808d073a5964b749ad4b48f27d44f787fb058625b4be65521848254828e2d4d323896b5695197892fe55bae4f784ab23966d82999c5dd13f2270cced9333192e5bacd6a86ab0d4e213cd23582393ee0a34a1789f505861324d3684ab0876608c7829a892cc65a540439b02b40b27e4b9a85dd2f2268144fc4efd8bba22c4bcc8efca92f3f3cc48562393e6588c4f752f7ae1243fadedc7e70bb6470cded92f70c5a18aca4b9b66aa87670caa187eb29bd5fee2ee97faa9c727c4954972329c53bfe2ee943aa1ef27cc3f290f6ad730534b5c50919b1e51accc853bb93ee13ac046839d06824d72b9ad73513f15f9ebf393bb1ae244848484f359dca51dab9ad42f2e6a3cd477f99112ae66beccf089f7106e4c5cc8889ef0d5a1d844e099e113ee20dcde189f513da55cc202942f04c6016c9f98ef532664864bb58ed9272605247b993010ab2530497c53f393ea3cd4b9a942f13da55cc20289c127e63b0cb61896d29654fceb9a89f51e6a50bc4f6805b2ae61014160826327e56bee4f789f533925dac4f6840500b65844c80956d04c66474d7d8ec11e066d647f0815737456bee4f68263291e1ab44fa840500b6584405399c905824fccb6190b125be6bec098829f12da134425e97f525f25e4ccdb933b09e25e8a98bc19f242152ce829838729656786c8889ef33c217a4c8e59e1aae63cd41eb89f513da1014a17826300b6678477a809b3652023406e931702923c0c85959e1a85e27d44f6805b1e6a6444ab9840533c227bc35692b905825cd413193f2a16742cc90152b993ea0b0418e92b92f8d64760cf8199236d678677f98ed322155ce77f99111c7627d479a92c52e6a3f3c5c493d518ae4fe4bcd8c6b173e34dc7938db10bd2) (ReplayFast.packedGroup 6 0x5fdcbc888470fee5c9475f819904aa523ab92c9f513ee66ec802558f9b0e44847ef8b9d2b1e66f277fc28d2baa3bfc4f755fbb54657eacded5753379656e765870932b557ee4fc95fb13de50bcb9a905913e627c44ab85630fce22dcb929537286a27dc1a089f52e6a5ffca9a942f273613ac800808731de4d74bb690df202a465282cc9f5099e016416b9058abf757ec4f859cf89ee066412a815d03de673aafdd7ff13e61774afd89f7116e50bc4fa87e72546500c8e19735054e4e6c27584cf13de5c9493d9435327a5db4c77927500b25d9ca1d5275a4ea4bf4c8b58ef93ee068c04398eea8771774a1d55d589565752bffd7ff2e6a50bc7ef89ecafff6a8ca17973513ee5ffc88289eeb137645c4f75105a20a27cabffc9ed13e209749cd89f500b613ac20c84092ffe54f477a848731355ffe4fa80d52e124bf4bff520f84ba016c2678153031e53349075a8b93ea3bd4d459004b54727bc3b09aa2ae6b5cd44f7914113f250bc4fa973513de46dc8d28b8918ae565cb118c0f1f2631ac84f8c5f27aa4fe4a858f491f9e0b0490894e31c76506c64b86ad25aa176c3b0999532b2066412a948f32020ff46c38f2727c2634463992c51c2634dc6ff883b11626da4a3899651fe63ea469091552a9a62fc8c696ed349a6384812972b27f60b0414684eb07ae42b497653fb9ae268949f893fb13ea0b046cd8d9d2a3665dc90e83ad216269b480c975ea7f748ac9fb93fb279e429481593cd1c6663d4d1c8d8f1af661fc7e293b9173a016cb4680a7023e55b418e949f34d955b6053956d03320954a4783fd23b64014b8d8f0334823cacdb9541b93ea588c9628b8927aa315c9fc8c0f213e542c7938c5f1f263d249f098d11a6e31ac6398fcf312268d4d26942f2e6a565c8db91a513f227bc90894e31c76066412a948f32020ff46c38e131bfe177441d88b11f525e64cb2941b1a4261fc69494331f4e315c5c48c0f213e317c7c98c6b18e63f3cc48973513de4694a1789f513f246dcb1194e32b2e4f549fc950b1e920b049088e3b10763ea4cb2941b30fe34dcd1a8d211a5250cc45885dd258a3c9c9f098d1349a066412a948f07fa361c7098dff051a13ac1eb912127da4fdcd1b84eb0bba22c4bcc8e271dfa5f94cec842f365168de9fd93cf214a40ac9e68e3331ea68dcab798e727722e7402d80df014e047c32796ed204a4bb418e8f349f4f3e9c9fb8d711af656c46c7956f31ce4ee45ce805b01be5a34053811f0c9e5bb48129baf13ea016c1fe82c11b36546ccbb96b725be3b94a4f5bafb47263d49ff93cf214a40ac9e68e3322aa4044dd79994a93f04c4bafc4d1097a5d7aa0dc5dd0fce506ca4f932511ba63aacb2c9a5367148464fc973513de469490889f10bb61ab49808f7332c948464fc9735234a20dc90896c70e4a1c8ccb256c793ea588c9628b8927aa315c9fc8c0f213e542c7938c5f1f263d249f098d11a6e31ac6398fcf192e6244d1a9a4d285e066412a948f236e64044fc973513de46949ac94e31c764afc41b89c12b2e384c6ff85dd11ae470445897992d8e61fcb4c93e527de5b0c6b88d7b34324fdcd998513283e27bc8db91a52e6a177446b96c72d3222c4a179623320227d41fe89f9106e48447c9825503322704160805b2d1a029c08f864f355a5bb4cb290251f7266ac18e831b06325c9cc7e541f973a4ee4c73956f283e68e4c7a93ff279e429481593cd1c664554bf29011332a027c81b818122456cce6ff89f52c464b145c493d518ae4fe4607909f2a163c9c62f8f931e924f84c688d3718d631cc7e78c97312268d4d2691a5257e50bcb9a89f913de46dc8e0987f27ca4fbc4e08837033209549ac948f2d8635c46bd9a1927ee177446b96c72d3222c4bcc83fd2422538c71d82c12b2e384cd99938f30c66654120823b02de45548579a39283e55bcc7393b9173a016c053811f0c9e6ab4b76939332ca4094c708fb92eaa6b7ccd5829f33e61344be956c39162235c2ee89f507fa0b0442d88552dda193cd0990b12d86414c1c39a0b3355538e0cc84c9232e1454a76841f29c546964fa9623236e0b047c989ef2e6a50bc4fb828d09d646944f885db07fa4eecc8e86ad3542523c94990b100a625b495c91812f2552f64b19a90a34b50bc4fa91b71f2609540cc89f709d6588c14682c113de46941fe92912776523cb61839b072e437c1ba837334da25b4a5184bd2f9a07accd094bca34b09544fb828d07ae6c1428a8f3d2d0246928dbc9ef13f25cd42ee91b723725cd44f789f9285e588c8db9aef11ba177446788b12f3241fcb3e9199207220ec6d88b8927aa315c9fc8c0f213e542c62f8f931e9231ac6398fcf2b2e37fcbfd87f90fee6d94bdd98911f8a325c9dc9143173a18e4bef57bb93ea4b149ea8c5727f2427ca858f2718be3d249f098d1349a348412a81990ff63f3c6358e1330fe34a47d3943327ea5cc49fd98f51c66544c9e98e1b214a381c81597bb279a55bc71d84c91e7a24dcd368fbb192e476c8ef98e728b24ee43488b9d3196242a8dcc9f126024a643568f72a36f50bc4fa962313f25cd42ee8db117124f5462b93f9181e427ca858f2718be3e4c7a493e131a231ac6398fcf13de384c69b8dff13ee35cc2759173236e2e249ea8c5727f2303c84f950b1e4e317c7c98f4927c263446b9917313ee)) (q (ReplayFast.packedGroup 6 0x127428585112e6a12acc13967d2bae4f04c4691c913da403c1418f5b320a5a34c7d8f4d30b9472680080a32392413ca72980d0fe24bcc41d89ed304e50bc4f8825d2a7a5b74051904f262a59ec0cc958d2e6a50d41449ae728de061cdac54e5b20a5394b3b9a55311159deb468f4ca78327b412e98692002028c9e09677209e06e40da843d286a0a24d73900528de523aa72d4e508fa11dccf24f4d9e9a4cfc9538f411eaa420c838586993da403c141986926e63d6c82998fb36b2477ca58553da5e627bca1789ed301a54f4bca9b20aa7b1fc4d90953d2cf94d860a481a126c14bcea17980d2e6a575c4f79b2113da27dc14684eb13e20974255979502ea1fc492992f313e2125c20f8421221d4bceaf58f192eb6052486280a703324bccbd39ae12a6643fc4f697712e126c6cc3496593142627cb0850ffa1fe06d40d6935d2a22528a979c9f1033227b4053814913ee13ac1468f19304e4bcc4fb80db311e6234d7052f3a1fe4bcc85581b5311a6e0abadc7f12eb6270c4b589f713da494c255828d09d657acc82814d0292667491e90c52ffa45147b68f7120121abc2f39b4b20026234de09007289e6b844aa894d22f23e1ca998767125a5ac28a2d1092bd605244f6925309560974c138f5b201e4514b84900127d6015477a911caffb1aa4bfe567393ee0a34b39503593ee13aca9090353601662e392884d26415d6e4fb89ed24a613ac9cd825d083212acbad998b2d3e6e84b8493eb00aa43bcb2c97b51de9575e4f79b0b301954f6bb8953cb50f27b413180a7282e6a1caeb573593e66034d8589eeb01b27e4c06942f13ea5cd426789ef33020b04bff89f10d5a3f7c1fe89ed374e176cd49991d24f213dcd3957ff93ea6034cc0942f2e6a4e6cbff82a72ea60ff482c9670afff5ffcc06973513ea50bcd53819935de0c7418b9110b5df5ffcc06973513ea50bccc088370582133cd775111a22209549115aef93ea0a9cbb1932ab54f5cd4a17939b354e66064f789f5301a5ffca179735099e20ec4589981054e3f7cbb189ed0bba6bbc9c898c30ff6014c7dd815d0332095427b95f12fdd66064f887610bd266048b88725253164ee11d993ab01b27e4c0697ff285e27c44f789f313ea53b4d69580d93f250bc4fa980d00a65ffcb9a84cf26820a9cdcb95070ff60cbc4f789f30ac6531a9a0d34113e65fecbff5341a85e5cd49cd9aa713da50bc4fa980d00a65cd44f997ff099e0a9c20493411dd66714c23580d93f25cd4a1789f5301a626c0b98a4729ce6354a17973527366034d53989b13e627bc2b197ff12ae43dc0ba9542b1ab0ff4153939b31aa59c420d9856a9cf539c8e089f2a9cf50bcc06973527366a9e4fa89ed354e539ac4dd42f301a626c76c97ff2e6a27cc4fa89ef29da158c4ab876121ee4434c5d89ef13ea133c4f69b2b00b6101412e920f35164014b7394c4b137626ca17980d13e65ffcb9a89ef2a025ce428a9bd8ae7309548c75501a736416482f89f507fa0a9c4f985631182133cbb880e32e465e64a80973922fe4caca1a936923d64054ce7952eb13750bc4fa980d2e6a4e6c4f69aa729cd6036bff883b13e650bcb9a980d31364e6c4fa89ed00b6133cbb19067363a482abffc9f92e6a50bc4fa84cf2ffe014c996831d208227dc4f7828d213e6b141eb89ed360a6c7cae39140b63f27bcd8f95d0a13f2e249ea8c5727f25cd44fb932d181e427ca858c5f13de50bc4fa97ff28d635cc26791611a6e37fc6d8938b205a4c044f88c9537263dcca6d93d933b631ac9f48fcf18e645ccc4890f137b6597c6908d8734da4484adc99bca1e35cd4996942f1fbe27b2d8fd39b2e466c7a980d42f2e6a5ffc996938b13ea133c029831d2082571c83389f7010e27d402984eb099e17741539a6d068a630c3fd929711394e2ea1789f5265a5cd44fb89ef2ffe0c741468053099e4e2cb9a942f273627d499684cf2ffe014c18e89f7051a4c042ee82a734da630c9a087fb21e22274bda91aea6035cd4996942f1fbe27b29c5c9f10ec21ab42f4938b1ee64c040ae927929b6063c77386f10dde5a0c93e933d2f9941064fa82a1057e4102996c9f913de4cb4b9a89f713ea6a8ca9a89f3285e5ffc96895d133ea45044fa805313da101497c98031dd6576c88359f582e26b4aae8d5d1228227b497c99f5363d4b464f985632736255c968532d93de50bcb9a97ff354627c49cd89f30ac6255c968c9f713ea54d402984cf054e0d0482c9b972a0e40043fd832f25a24cb48d7d533235d6a8ed5189f3285e27d4bff80532e6a133ca0182a7229e4d0419789ef13e61f9c4ab9bc8a80727b44fa89f30fce1024a0197ff285e27c4b9a939b116e014c26782a720ce4d04daa8eeb1ebe5dc48e190e2afff27e4bff8eff0bb65cd44fb95fb13de27d4a1799bb28da1ab4d5081ef323a644acddc5db13de47c4a3686ad35426474cdd92229dff5cd44fb95fb051a27d4a1789f127363bfca9a83d7360a416480056db93e25484b6d4effabf65cd44fa89f1285e4e6c4fb828d2ffe13ac26785dd1dfe3b1c764808d054e0e74b2c95e52dd26e7cc46977d2f5e227a77fd42f13ea57ec6d88d73258a34dc5c493d518ae4fe4b9a89f7181e427c64b93d927d245cca8599db051a5ffcacb91611bfe575471d8eff1a42563ca1797352ffe57ec4f891f10bba) (q (ReplayFast.packedGroup 6 0x38d4d4752739c6a49ca9ddce3327a54fb67199a8ea7e3382470d54279c0e509a9e7ce3b279d651eca393f0a2e745cc9f85a4db49a4fb2d4fd94727d94fbed2693eea55b651c9f750a3a1464ab2cd7d9af25596736ce68d7ca85f50bc4f85bddb7ba27c2cd2d9a5353d6b86d7089f2b1cb6694c725359a6b227e27d4cfa913f13d8e7b48f62a97f1c6ca5f4f9f916e3e7ab54c9f7136a20e4b54592393f226744de931cad135a24c9155cdae0e4012a15c56b2855575e2ac94b6b7971c0c3839bcaa85f06640f181b130755d4e1609753095610642608515094605ecc5751338ed2158c45b9132ad0b5a144f6539f9b0e448491558dd9b0e6372b27c9f9138226a441b964ea1f727bcd8789f2a8571924a1590fab2f316accbc5735a1da4422993c9f9107626b499350bd8ed219fc85e53ad8d664eb2cb2c9f913566c42823cd872242411abb8d7710bba6722899c5a322655e168909a18aedb5db43b09784b01b27e4c069965323227dcb9a939f285e6034aeb99652b9a27bc14693bb2baa4a1c4fb828d09d64a441cd839727765d4cb3989f127365c8cae3959b200255148f8929302a6052c21d84af09625b6c28999a128ce694aaeac28d09564dacaea539fab9a5cd44fb89ef32ca6034aeb939f051a13acc3385dd2bca5b94046808722124034b3284ab0832431490055cdb01a6594c8c95cca4730a0c20f9616ab9b6034ae69b2113dd6b864fb83d7051a13acb399ae124724a12ae6d5cd2e6a27dccb295d7285e12ac9b589ef35d20b2c4f789f7051a0f5c255936b09d6270ccec9ba72d02176c38e960b0ec25fcc4469ae2ad031454b3992eb095627dc14684eb2d02097c1269293206a052ca7959d9b3b227dad74c9f7051a13ac9499141249f09540cc948eb27327c412a9680a9e711d421d55cdab9a6594c8c980cab9b6034ae6980d29e664e4aeb924f2e6a27dc14684eb32ca1774a1789ef30ce1264c9396e535d264748b497a73542599aae6db2113dd599ea479666b273493c4f88199285e0954a79973513ee0a3427599650bba575cc06948f30ce1264c9396e522d25e9cb33524fb01a65942ee94f32e6a12ac4fb828d09d627bc9cf896b30ce1fc424c96e5249e64e4af295cd109e44244c587b5204a49ecbfe9509240e64c436490a8a9e76594c06991932ca1774aeb9735301a27dc275828d13de6c8425595eb0292619cb7295e52f4e021ca795b83810e6e0acb2d42f13da6594a579905372627bacb2c9ef301a6c84cb28fed25e627bc3b089ed2bae5cd4a1784ab0596107c21092f935024bccc0689c13316505c41b921b0e466ac2a0bd96508423fb4b9a942f2ce6505c9755a8188026a0497d8263282e5c14b5f80a725d6417c9029a4132f659bca47900509ea13c481292b70bd265e4c9898e12e4204dc09a92a707b60ccc5015a81884259cca0b92eab2cb27bcc069b211fda50bc9799735320a27bcaeb980d09560b2ccec89f737264aa4a0b905f13da029c3568f7304c625ac20087610bd222c441d87f132ca4e0c8b8991d35023ea4d48948f119a236450292b71f8e4e4cc9898e10ab24094c9f986933d1676616584ab07ae676295bc9ed08020a0c14492f934824ada7f6d90525e627bc3b089ed2e6a6034a179ae50bd26c844fb826322e213ac1468fed08425b84c5090c536360674a4758a1b20a60349799ae52bae27bc7f69b212dc227b405397350ec217a48b8942f04c627dc35687f1323a4e0c7b9948f3142402402a910924c26bacc479560b14310844fb828d09d612ac975988d010e6e0c94b804f31424aec44e56e18ec217a48b896e134ae582a7f6d735301a4bccd7289f7051a13ac4f79b21095664143b085e922e227b4aeb942f250a3c640a49b1b0d5a25ac3f8938312923fb4c278a6f2a664d7a7f6c0a70d5a17a43b08fed2a66227493e8559257a3b149ae5b1b93da17a413189f70ec21fec86280872bca028c1a29533370649f4d8d98ff2e756416a17980d13da4bcc4f79905232e4bec0cc9ae504ba3b6495780a71e4627b476c9ae50802607cc2d896b03321d8441d92eb11623ea475e85e90fe265949ab9a910cba65c2791cf2334663c3cc099a86a32f60349799905285e27bcb9a9ae513da097476c883b364205d428a82cb232e585c25c84c703320a24be5960b291e5a34b5f985b200a04b4b93590593da4bcc4f79735301a64144fb99610d5a1fc4da35905a85e27b44f7980d364227dc929990525d601540ba973527d612ac97985e9051a13ac12e8ed90fe21234d6b96552f6a5e529afd637011a4d7a9aec9f721be4d74b339820af2b599cd8d590593ee27b49299735095650bcc0692f30bd20a34275825d1db21d84aeb8f192bd664140a490c52f2a563402a90272cd2089410885110a165bc4802920108f23cec2399533287e629ab34c9ed13ee494c255828d09d63c64af58149218a0974bca958d00aa05d4b3484b9098e5d6c0cc98ad2caa5a341fd9726ab1b27dc2759001311a6b64b2c579593da013cc509026a5e727b4a1792f32f2a6034d9089eea5e74bccc0687f110765634a9e89ef285e27b4b9a9b210956125cc1393ab295d609ea9e980d285e27b497989f12dba1fc441d9827303e50bcc0692f30fe259ec41d958d12d627bcd9089f1033205d4a9e849727823c2cb5e53c1adba27b412e983b0476) (ReplayFast.packedGroup 6 0x26a44a886a312da5e1cd1592432e8e1a2c33a917b0e0a4922dc1d8c5255213ac87d9b83355560664fc981913862544351896d2f0e6f04bc48851264160764fc981913861a8c4b6981d2daa1fdc92e5733b2d65ccaab3c76913f2559c38989c30bba6ce492d97c32aa21abc86b97f12fe61564bd5864d0c9657bca70896337816b0692d86a312da60727b6c9f91eda1c6cd604f9b92da1a8c4fc90ed135625447cd542793f243b4dbd8dff13562544351896d1f375e1cde0871b1f356deedbd942727e144962af88b1224969be4fc9a6f345e60344f896fd13dd61d6053840930e969bec629a6f1e7a6b42bd3c9f923be5964bd3986eb5a369bcc629ad12eae27e498d92532b7e27bcc6f95e91e7227baaf4d80d2bd25cd487e531bb5a243ecd3798c5058627e44f688db0bba27bcc6f931b301a43b488499190a2a451cb17966d0e3652fcc5980a905fe0c0cd1e9882b23369bcd6889ef31be27e498d980d21da4424c8c89ed0bba5b9487d952103326314bab84eb05865224b399b012b8a6bd40729865072e0e6c0dd9311096e654298dcf3913dd64664f6991913f1585ec62975721f60a341619af5315e1084b0b5ad193ee27e4d6889c310764c6c4fc883b366a514a98dd80d0e2626b498d5ad193ee6314d6880a704ae5b7479c89eeadbb5b74c068a4913f226b441d98c528624c6493990d1247213e4bb7942e9f0327bc4fb8f810b523ec4cd491e912066f2c8255a2b93ee26a44f785a5345666a485b890330716b464fb89f9323227b291cc8b1107641b2c9cc515327248e4d6856dda1f66314255980d033227e44fb9549107650d4b6e918eb4df69bcc068f3913dd514e4fc94532b5d69bed37897b13f2631487d84ab051a13aca1c81750d7669dc0bd988d13de1da487698df1eea494cadf92eb218a403caf9944b29e260148019053297e168c05399311f5a4a144e199650d1e60b4d16543993de57a487d98c534de27bc7ba996113f243b4c6f91090ed213ac14684ab28723ce44f75439a1fa1c5c76c85e928721a7cd72931920da1e0c4d389a10e4e22aca1b91632bca4e1c0dd81bf2e424c1c24a95eab45b68b4222528593de1da44bd90fb0332095c94289ef0ed225ec4d595ab217a625cba495b6a50b4a14222814d03664914ba481e309f268b2af4c9f921da637c88489f90e2657a287ec257014e066492990fb318a13ac14684ab231e5b7487e95e5311e6214a1750fdb18a43ec0dd81bf21fa631caf556dd93f263144d696dd263250bc27c90d09eeb27e487698df0ed269bc87d828d318a12ac4bd89ed0aee177446d8f752006402c98694bf2266168c0cc90d325524314cf69931330a1894aa386852f65434e4fc90ed31be25ec4f685771eea400c2d19133297e402c46d876921f6631425590d3293627b42ee90fb051a631425599ed32626614904588589f261badc1d88d3705434ec6f89f921da65944d5897b0aee3dd48019805297e168c86980a9217a13e4c425a6fb4de4ffc4f689f713f263144d6883b2d524bfcb6e931932964344053825709f250bab54c9f727fe27b44fc96a927a649ccd72931313f220ec458976f20d94c4ec6290fb095627b44fc883b3146066412b918f262606dc0de849b087969bec068f3913dd463e8c79a6f2622035406d81bd25d610f2939c9ed13f226b4c629273292a27b420089f910760664a4880a704ae65ec27c931ca4e7037cc928257231d4f4e4fb89f9135a6c429ffc9f7323227e2cb3c19932cd48e6c62923921f55aa64fb89f9135216accb296a90332029c12b89ef31be601485e90d309f2078aaebc8b12bad6ce64d39b38b0b30274c2c53f1a7e24ffc9e9927321495096d1789f8a32726fc8c9543193f226b441d96c926321fcc3f69804a4e740ac9398e2f28625092845da6b1f764772d35c9f500a269aa7b7c5e9116216a47b796ed1f66422acffc17533fd50c68e98dfea72b4e54a184ec782963b1c76191f132b54f5e9eb8e2eb18b6314c069a9b13dd6a7e6c39121353e4b14d2656339a6e361c6908fcf18d66244b198d87360e686cd6658c5b686631487d896d0d6e69144fc9235345e5994a52893d13da6494cbe89f5014e27dcb429895275a0a34d1889eead0b095cb4255d78bce575ac62d8c536221c9c4fc89c30e264c84428884f12da42249a25a9f9a6a27d4d4f9a4d25565472bd5d7ab2a9d3cc687d83d71e613f7687d8fdd33694f3e9e79b7b1c2651fc8b08f16a84f384ca1391612a256316da198c49e630b04b9058c592da27bc35189f1318a6a6c4a291cb21f60a3449e94a51e6227d4c0d89ef318a43ec351896d127a52944a2894d12aa472c14691a713f1606e4f682572d0a27e4d18c409014e095c3fb90ed300a5d1cd189a3d2016620c14f94ff2002606c7838f0f0879469e2ee87f70ff61da48769109300a5d1c2d199310c9a192c8d394d732a54eb64fc966513ea1024a52896d13564eb4d609109033e1c6cc02986f34925d1c4a384f90d22620c82996a7122159f64fc94f52cf94f3ecf793ff279e429481593ed2da66a3ad5cc5dd35714ab69569849328d59aec7a966b1e2d63164f786a312da27dca7a893c9e2f4f3c9f68f16b2bf42dccaf5345a68a6312921d243150a4172cadcec31d8e656aa15c55f28555c361a781a32e194f5e9eb8e0924d54f4e71a93d2b51f)))) (q (q (ReplayFast.packedGroup 6 0x3eec8ed80a704c6593418d95ed053e57740ba92e90332494c92790952d1a5c6cbb19001200a0dfcc9d970928220234d0999ff05c60ba40959384a84b6314d3789f532ca132487d82c334da5e642048fbb23b6029caf6829f2c9a5094b3c817525d20664b46971b32764bdacb2d965284a60349ca89f913de1a7c87c8f7329b165969ca9a6f13ea3cf4c625395a72a6594c06981913dd65969ca89ef2bba43eccb2828d318a12ac4fc87130d1e270cd3789f52f32102416186a324b66e04c3797f10bce1564c2c9b8522ae590c99490b1091a3c629cad0fb2f326314aee89f132c236c4d3789f5192e2e249ca95b522424b1469b8d8727aa31acade9051312a676c9f48e13314635ccd59902f13de6c3caee9a6f13ea5e64c4a8e131f3637fc87d98c513e265846d88d37314635cc64b8b892b6a30849ca95bd33b627bc9788c0f278e3b5caba939f2e6263d48908d87258a4f5482893e935664fd414684ab0ed231ac1618d212a3a66446c796fb284e5454c6e95132ade389c7148481125e24c495893b1173e17749038fdd320e3b04a15924aa05f315c7e794cb312255d49cf9731205e27bc82198e733326644d878d8f2ade5becc6e99ef27e13e6e7cd89eeb14727c4c51980d13de27e40cc98c534de27d4bcc84092bba43ec161883b1162625412b80a72dc6491ccb589bf3492620c77c81e330ea422c8298307202225b44889897123a475ca3085a935725bb4bb79028b14727e4c6297992bba43ec4f8883b32c2628cb3e55dd93ee577497d89f72bae5774b3c980d2f32098cc94819f2ec557764fb95dd2bae5e644f8825d13ee27bc99389f713f220ec45895d734de27d4bb89799014e0974c6281750812016c2649b1d21f60b0c7dd89ad0b561da4a5b936f216e5bb47ca98e11f66401cb459015349e047c06a9aaaa64f60340cc9762abaf575c4fb932727b66032993c9f913ee270c3899326abbb27e44e195dd13f2270c3899740abbb491cc0655d793ee69bc4fa9799081243ecc6282c313f2029c4f788b11076575c79e87610d3e17a4d1795dd22e24e0cc06819f24f21e0c4d48f6f2dc665acd418ef903c649c484581ed12da1304858891120a63f44ae5952b3451575e87d9a6f318a27d4161979913e2095caeb819913ee27e441d980d32d6422c4b69247137e27bcb719b79135222c44a886a323c65b54249848f1f0250d43fb87f92eda6e6ca458fb71209575e4f789f72bae16ac4fc89ad2f3227c412b883b1162029cc629319300a434427c942f2ede037c7e5567d93f226b441d88b12f32095c0539a6f13ea102487d98c505860664a7a967d23c64c749c8976f34d63eec27c98153631422e05389f50812422abccc9ed13de5e64c06956721f66314d3789f505865e64d6084c9301a59e44f892a92eae13acd36924f37065e64c069ac12cf227c492789ed34de27d487d92a90bba27bc3b498c5058652e42d58feb33da193cd0990b0b70709540cc9b832f4e0164d5f52a9b18a6b04bcc980d2cf227bc4f690fb34de27d416189f913ee26b42d595d7116220ec2ee931925523f2cc025ac1af3227bc4f6980d35823cc46d891252e5a69bc69b99791ae627bc9788b89173a27b4acb8fb527aa50f46109bd1335e325cced8ed72aea4e7cb988c6b2f3237fc8908d87362e4f84c689ab327ea27d487d92c5361e3484a8e99911b1e5becdbd98dd2ade303c9d8597993da27e44f7914134de27d487d91252e5a1774bcc828d301a1da4c6284ab058626b4a5c85ab32f23faccf697210c9e0c7418b831906360f9cd8884eb0332684c802814b0876636423d99509e6327b44f7914134de27d487d91252e5a1774bcc98c52eae0a34c06876909560d0428a8f31315e65e4d87842135c144964fc89ef13da5e6492c980cae5b27bc4f69799301a27dc2d589f9135a43b43b4972d2f3260344fb85ab13da27bca5c89f9135a45043b490fb318a12acd3789f505860ff428a91250bba5524cbc8feb116220eca1a98e12e42657c9b7936d254e64fc1da9015063a42c48ed95e12e1a027c7f09389053e06ec96c572d8bba3fac458883b216e1a8cb969134a5b356fc7ed5799af3227e44f689ef21f24b6439294d8af335e644f8981d244260644f75221b4de27d487d98c52eae13ac26482c334da493c12a81992ec66e0c02c9695062e0c6418d90b124425e9c8af98b909ea5c9abb1d8c534de27d426490fb058669b44fc883b248e5d8c7dd91deb03b27b44f7981d2f3243ecd3789f5258a34dc4f69597173a2e249ea8fb5287a303c8518c9733b627bc9788c21361a68d463593b133324bd49cf8fcf362e4f84c689a9f13e244848e98d87318a6c3c7cd8d212ade315cce68d8f208e5f9c817977727865e6487d9a6f13ea4b1469b89ed2b2e2e745c493d51f6a50f460790a3192e676c4f792f118426c34d1a8c6b2762666497a939f362e4f84c689a9f13f227c4d87956f339a411c8178f9b18ae34847e78d871b1e5f9c4b691930d46177441d96e3248e3ea4b0b8db1216a499c467965727e2458cb9953c39ae64f0cb2b93f12776384c8529753205636c49eb9920ac2f69bc4fa98c50a2a585ab99d7c522f55e664fb93db318a69bc4fa9799099227dc4f890fb058627e412a819910765cca954d8c5255227c40ba9938af3327b44f789f90bba27dc45897991076) (q (ReplayFast.packedGroup 6 0x445c36490c3331d4c5e35692db1a42593c4f995c92bb234dca8e98bf13ea4b1497a92ad345e4c5c6c3814b22922554be687fb36be37fc96a9a651ff2139c27095231ae24a94966958b08ea3d2ccc893f71c26440c9a58d8f2cd6414c3489a3922ce242cb1d9190a2df1ab44b692db13e627d4b279ae5345e4524be687fb13da449c8b79ac7024e049418d9a7524f2099ca919a65033e67f488b86c92186663a98bd64f138220dc98b9bc334c96b96d729b692c9e6b9497d9ab7368e27d441d980f13da031492a580fb01e27b40cc86ad32fa25b47f89996b2fb554c11f900535b66f0c27c9706b32f27cc4fa929f12da4d6ada3dae536416aded7286ad356e1fc4da35ab790766b943569ab70ff658a2d5bd64f2aa66b94dd686ad1f5227d40cc96290ff21fdcd5b84ef34ca17dc35693dd2c9e665ccbe9b3b305d6b96d728f3d13e96b96d7292651076593c76c85f72f0227cc89588db2eca1a7c3c0897b0aee3cf4a229b6f30be5dec98587b5330a3f544478fa126ca62cc7ec92289db30664932883b1db2593caa989ed04ae4c644f98f3d13ea56ccc1b9b6d30ba699485f906d0a2a5194a209495083e6b62836d31913e63cf44fa95b3115a20ec8365319a6323cf44fa531993da593ca229ae4a0db41b441d9319134a267c0cc964f2aa66db4d3289ed014e43644bd92e50d3e095c76c874528d23be48b390630de61c1c89f916322ae471cd009b9d1f86202c80b81293796406a972d64f29da5d94d7289f4ab6756cc9725265a4ca6c94d7252659e7a27d2d92db2513da593c16d94418a2a510493252e58e924b92d92db2505aa0b2c4fa89f32b6651ec8a19b2505aa27d416589f32b661fecb2797652f5a1a7c4bd87810aee530c41d97d536d641749d498d6b64b1fecd9285f710765ab2b27da6f2c9e6032764cec11d9167ae4f989f5258a34dc6908fcf31225474cc88c5733d658ccab792bf2e2169c635189ee9ffb3ff4d38582f8eb21ab42fb8ff325aa60bc94450d98f064362afac9ed0f0257d2de2c0ed03816b1ed639126abcf27c4af39bc52c5953a64f994e92c895dee4fa89ed2ef663caa9fd14313f1689e2fe85f1344d6b3e0cd9acea88b1454a22953e9d933b24b7952f1a5e227baabad1cb12ae55d44f95335908e27e2ce5d9cb13ed5ab6b5689f4b58f6b1c85f518387f2460ab06d77b2c196dbe4bd89ed0aee1e04db793349f7f6d0c7df54c3a9865282abac2c1253d4c864fc88510e4a4c82b5acfcf18ae325cae799db173a5ad4aba50edaede17dcc1d58f3b1e658327d1cfa323c14d263849348ad6b6f3cb5a512d87d244b44f95579833255e2c8fc1a1323d6c8e0699b22b01b6034da1db4334dd68beaa99a2f13f14a96a8e8d87254944ae45983dd20d9554eaa9912b0a2a43b4dec89eea1db554c895896d21da53d4d5e89eea1db554c4f983dd225627e44b689f713de43b4d5e97471eda023cdbf5b3ba53e6aba895d12b361e27ba895d55322566cec4fb89ef12da1a8c06989f307ba0b04d31992529ea066449e94952f416ceed9d9554a25727bc89589ef13ea1fc4ab29664a25727d44b986a30fe224f2ab2c9f52aca44ac4f6955313f21c4c9da90e913ed4ed6cb09b0f13e559960cc89f52cca4ed4a43955301a6569c8cc994311b627d2ca1c9ed32864dfcb0455a7a90e554c4fa89732b4e5fb4a43986f13ea5594aa989732b4e27bc35189072e5e669c93c990cafdb27b4ca197ed26ff13e4c37594386a25254b9f9942b0df27e441d986eab4f569c9bf89ed22ae1004b2e548793ee27bc4fc948713de6c844fa5487aaa6521c4f680d313ea236cab290ed2b4e414ca2591ed2c19512ea0683410942126ca2595bea76b554c4fa80d3276a27b420080a729a2655aa22c3dd05965112c86d55301a66432cfcc2d533f1511628a94952889554eaa99a4513f2554c38b917d34c227da8bec9ef2aa627e48be9b8d0ff665f4a5298ed371256444b6925936be0a344f696a1368668c28bed5911e7a554aac8d5912aa627e438b9a6113de5594aa986b713f227d48be895512da1fc4d4889f737120a34d8794552d0e6d347bd985f0e2e435cd1f960f22125274c4e85750f06471c50291351fd24d8ad1fc9f7347e503497583e9018a51a4a2b95e5087a022caff963701f6127425082c9365d57fe1f484ab2bfe68fc16490c529fe3c1cbcc5591aaa656444f74f7b93f243b44f7555393de554c7bd896d29ea5f327bdd8cf3711554e4f7955313da3dec20489f937120b0c25593df10766c3cbfc9a61253e61bc0cf84f93756603cae653dfb19e6e227bdc9f52cca554cae789eca54b4a947bd93deaaa727e4aa9883b29ea22c49c85553b19e6e22b06c9f511b615dcb0695a70f6a554c4fa90d52a623e72a67c7e7299d4246062925584ae49529efcd871ae227dc91593df2122667adc4c9f3361e27ba952cd71254a54746b889f724564f7cdc491d0b44f573c4f65a21b442689ad91c0c52ede6c8c4f65a19b4324d44ca45a6193f220ecd30579984ae029c0ee5a6f93f243ecc629a6f13ea0b0cbcc99652c9a1024dc095ecac9b69bc4fa90fb318a5e6420482c332ca59344f797712bda13247dd9a6d2bba50944f894ed323a098c84a948f09ea0dfc8029659342604ac27499f2a84b5094c0698c534de27d4cb284c921f60b0cd3697990812) (ReplayFast.packedGroup 6 0x69bc99a90cd263a27bc3519b8b301a69bcb4796df21f627d4c0b89f7266a433498e89f121b26034d37968f2dbe27d48e089ed318a27c44b689f713de5b543fb94f1201a5a14cf850d993de254486c9923305659b44809b42b7172404dc55817b4de605c99a980d1f3e58d47c597d6a38347048a089eea38369bc8e08fbf2e3a6034d379335309223f44809b4326d650dcd065849b4de433499a931c9f7f6034d3790cd13ea1ef44bd8fbf122a23ecc24931c9f7f63147df89f534de43ec85c96deb68743ecc6282c3368613ac14684ab033245a4c78536ba1f663141619b4309d60a34255819907ae4dacc78d8f133aa3d3c88f5849a66a69bab8ec9f734de6034b8e9737219a4c72ca8c31932a15e1645988ad31c96866d0c978513ed4a7e4f984ab253d43ae8759849033227c4a67973f13dd43aea6798c5047e27c4b9f89eeb09361242f49992b09361244b690eb13dd6126c2489f134e225b4c6294ed25ba4bc4b14935b0ff65a1c4f680a72d1a095c0629553253e424489491dd35b663f409280f509ea139c07b8f08ad0f5a1c4fa52f1a5ba53b4c2489f134e225b4c6292f12c524d6c3fd968734d94bc6c6294ed25ba61244f8955334e225b4a6792f124f21e3c3bd8a852c5225149ad89ef25aa6124b4352d58ff6255496a89f5253e636c96d8fa9140a43244679b6d13ea533cc6299c72e9d6db6d6d9b6d299e6314d6d98fd23b613bc8129459216e4dbcde59174b6db6db4ae19b411ff569b612a924f375a27d494f90b1200a00fcd369477097a13440c483e507de659a978d8492d0e53b4c6292f113e225b4c248c971bfe4b744f79243299e6dac8e896290ff64d6c69095c92aa669c462b93af2f36676caec9bad13ea34dcaba9a91258a671cc5f98db355e66d4d6d8d7109de6894ba2931d27de361c27c922b2e0e4fdc5ce9bcf1daa5474cc88d8f347259ac70997c51d8e45ea978c96d309227c464b8dff29da4b744f79243299e6dac8e896290ff64d6c69098c52b92554cd388c5718424ebcbcd99db2bb24bc46358db12d0e27d469b92c5253e62fc60790a13626532c76a951d25ea4ab49fa98db1ae26644d0c9731279e67acb7d9a212f05636e047828d31b663f296ed84925b953b6c2492dd13e5612635189eeb4e369c4c2494ed2c516126d4894cea2e745ccc2495e2b78b03c4de2577baef627ba76acc6b1da9533ec6294cf319e27caa67d4cf13dd664e4f79993323a586cce589f52e7e25b4d8789f72c4a5b54a2a87f92a7e511cc0b562593e60b0cc06962507d2669476d544793de5cfcc679b0f13e56e7e99a9b9f288e69bace5c9ef0d5a6314ce593dd319e27cace5d73f13dd605ec0b9a6eac37586cce59a6f13e6633cb9f89eeac37586c4f759cb8fe2234c99a88a5116e672c3f890652dfa27ccd1786b71ffe605c0cf933534be59d4d6d84ef2e89672e3f896fd13de234c99a88a5286e5cfcce55a5f93de27b4d2f927904ae517ad2fda2f302e1fc483296fd13e63ffc4f7819f2e7e27b406389f7288e3fe41de9a5f20093ffece38ffeadfb6034b7e89ee9fff3ffc4fa958930861fc44699335114a1834afa58438fe2610c8328ec51d863b0406392af23fa023c4fb55899ffe27d43f888d3266a2294832803f14424abcac489f709d64a5c14683c5247e3e127ffc9f5301a5bf44f74ffb9ff63ffc7fe59ebb45e67aaa2ac7f728a955e6abc89f0a8bf517c4f854eda9da525adb6db6d13f1647eaa9991ead0b5a144f65993aaa6664c4fc5badaaa66eb2a85d50b27b262da81ec9f12b7e6e42aa9d553368568bed179b42ae7f5cfc4fc5497a92e27e2a76c9c313f16a4641d89f8adbf5b7c4fc56c9ad9227e2ac4d58913f1593e42389f8aca7594c4fc51c1a38227e2c21d84313f1419683289f8b5cb21444fc52db907627e286cc9a313f15cfe41d9b0f13e617a4b9f84f91f52436496d86ad35ca593cd4894ed12da40f496d9a912c9e12ac161929f2e7e13e497d92790f0269d44f68051014e64748ee503da07a49dc3ac819f0e4a1c8cde09747129a5384362984321921beccd288a50d22233caf389ecb5233ea486c86ad35ca27d44b587f1352225244aa94850eb21dcc81e573fae7e3ea486c92db0d5a6b94b27921b340e6f0c990819f0e465d1ca5e85e93086404c4fa94850eb21dcc81e5013b4ca0b0cc7299a520263b243b0809f239a5b5c1238245207a13d427b84f131ee562cbb99476a1b3436441d87612c9e4b6c4df921b0e4a1c8ca76916d13e60b0c356896926b64a7c0cf8717378669947f989ed217e5d1cc5e91990f066b9481e9ba92cc2591c893952525c6401286cd0d913e94b8e8ab901325c54b6ed7292db0d5a4b5441d8ff30bee3ea4a2890c9265e2814467962111494cbe4d289550ec64cbaabac9f52aea6cf296dd64f25b620ec4f69b2113ea1ab4d429b612c5225b4a5287f722863d0c794946924f242143629a750d2268a296ddb2113da27d42049ae5192a593c356896d25b668bc97d8b9f2992315c9fc979b33b65f343fd9149239627d494f8fcf13da31acb2391db22de593c4b697cd0ff645248e586ad25b627d494f92fb2c8e476cd7289ed22ae5a244f6819f243613e40539bdcad13029cb449a330e4a1c8cba3516fa24e45bc0908127217e0494cda99c934ea6c4c93c82672996624498b819f33fa))) (q (ReplayFast.packedGroup 5 0x6e444f79a191b624fdcb98931d26b213e46c38d8f127624dc8bd8ec31d8e1c14709999f31e945ee8bd869124fe6d44ac59a7d218163d6c7a9886af0b43ac8e09737371e27dccc989f1375a27d43fd9553033208fcbc28f212d2a3d9c7b28f691ed607c427884e120f64b3cd679025010657dc8028edf20024bac14f90311ec60eb49ba943506d245fa7b1cf631eb210c43f389f325926392b4ad1c1332627c44fa9bad2d2a42c43f389f2ad2b4704cc989f12aa6573c4f69bad13ea6e3c4fb97850ff6066411f9695355650d487691c1332627c4dd689f5371e27dcbc289ef20164704cc989f104aa092c93c9aab0ff65a548ab89f51e426eb4dc789f72f0a066475a8eb71d72033c0be9861207a5edc802850b05324a7c79b932b2c821f8c1fc9183344e5334a9693492181402e8e0999313e227bc12a92790ff65a548ab89f52b9e27b480591c10ff6664c4f880cb04320854c329700a017402c99583fd2c82689c2fa896d0fee48ba876d0ed3076034cb208299053e40148f78edd201a05243f391e5378a5d1c2778fa325693b7e8e080cf30c157de27895f6b5571fecb4a999313e227d4d55825504963b7c4f7804d2f613b7e8e087fb332627c44fa9bad200a1f9c94f5aaba3821fecb4a999313e227d4ae789ed375a6e3c4fb9785033208fc876983b01a6033c065964105320a7c8029aab13de3b7c77097b103d64d0a790c51104b23c82bd8d1c1332627d4bd8829f13e21fecb4a91570332402c06595bf26c25a6c8e087fb0fce121c94d57b1a38227d43fd932b080e0fe4a9687e72535402e8e0999313ea0a7c4f88199047e60ec93c936120161fe43fb8937245d4d8693c999313e24bac80095bf26c21a44bd85b8fa382664c4f89bad13ea1fecaa98199047e023cdc7940d323e3fe496781eb21d65d9c9d180cf30c260ec86f900504b20a64145955b26564d342399182ae6f4704cc989f12aa60664b9b8ff92382664c4f897370fce023c4fa87fb2a255cde8e09737332627c40cc823f2aa649447618ecb31f94946b9b89f50fce1feccc989f12a2747044f98199047e554cdd6951321624942b9bc9f50fce1fec87591c113ee5cdc4f9999313e2554c0cc823f095664acd3284e709c210dca31995525366544c1d592ba38227cc2558089204a27dcbc290b132564782dc8d1c113e206640699b9107ba67e299ad1c1033208fcaa9929f31f94df68e083ef26f9544e8e0823f2aa610d421981c0b10f621ca895627ac4e47029bec4e726f9664e2f49992a38347044f885e9332547068e089ed266a631487d996134de593cc0690cd13ee5cdc98e5335a66a17a4cc95335b01a) (q (ReplayFast.packedGroup 4 0x27b44fa9b9111624e42bc3dbad2f0d554e8e0999313e2554c0cc823f281a4b3c96d94cf2ca6033cdc391c1332627c4b2980d32ede4b3c96d94cf2b9e27b44fa992730764b3c96d9b9eb07722dc4f95653a382594c96792db299e664c4f88199047e60ec93c957935ca4704cc995cf13e25034aa98199047e6e1cbbd5653a59e470496d94cf332627c4aa9808f033208fc2759b9f13de594c4f998fd1dbe6c2c4fa52cfa1d64704cc989f10332554c047823f259e647ca069bad2b9e4e8c8f789ed04b2557cbb29391116e489c4f95765b75a4704cc995cf13da27c40cc823f2eca034cb8a983b13de27d493c960ca3df4704cc989f1047e023cc8f9bad0332573cc1d89ed2ede033c06591ef25d60a1495089f5225a6c8cacc5badb32627c4dd692db299e27dc3fd87f10fce589c4fa5bada1d66eb43f389f2b75b4704cc989f1375a5cdc3f889f5098a12dc3fd9553033208fc255848f0fce124c246937d29d23f6c96780ed01d66394bec992d23dd589e8e0808f2c4e4cd2b9bc7f133265cdc6ff9b8f13ee35c4bc290eb29924704cc9978513e2554c0cc9a6509de5de2a64c7e7238234dc64b89f12aa6315cae78b9d29924fe4bcd924f2bf23b54a858c6b2d6a45cc4f689f51e420664d3284e109ce13bcdd68ec3336a07b43fd89f32a3e) (ReplayFast.packedGroup 1 0x43ac4f791c13326573c4f6955313ee6eb4b6491c12f0e255c4f999932b9e554c4fb92db375a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080000000000800020000000000400200080000000a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080000000000800020000000000400200080000000a0100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080000000000800020000000000400200080000000a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x4000884080000000000800020000000000400200080000000a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
