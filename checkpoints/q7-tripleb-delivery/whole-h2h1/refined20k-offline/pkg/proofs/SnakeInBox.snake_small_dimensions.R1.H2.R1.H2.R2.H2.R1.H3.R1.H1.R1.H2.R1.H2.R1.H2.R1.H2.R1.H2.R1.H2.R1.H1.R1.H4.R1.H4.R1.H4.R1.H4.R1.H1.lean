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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22b633b8b768a8b151454a48ab8a8a2a4a452c5451521228e2a28a8e9143151454645b58b6a2a1a44fc5b51509223e2da8a82911b16d4540488b8b6a29fa2dbc5b714d122262db8a66910b16dc53248838b6e298a440c5b714c121f60058a58905319fc50148278cfe28023fec67f13fd1fce33f89fc8f5311c44f046798cf227423c0c679139d19ee33d89c28d3f19ec4e045bb93661a7c2dd89a48eff1a7c4d044fb911e13ea272c88b09c908f6446823c826f223409b46ad8e92252c3a646ab8d361efa354c6eb0d4f1dac3a346a58b0617a2351c0e111211a765c88b930cfb1a7444d467796e600045ba40599122037402c80e28c731e843d185988b8705942e6406184ea018413e45b99126172c48d85c889c727644ed808789c6021c44c44f789ee226a2dbca5d0b46297a2daca7b0b1629f22d9ca6b11c229b22a2ca890b4e2a2a28ec51d112d033e5248a4711b22872064ca31019228ca005c00b148628c45198473001618dc33f8a43019e27cc5018a15001619fc2388a43019e29145148a2b143a284450086a313e111ce50388d71411033e5198a3113d223444f5400b8d4a033c33f8a050c6e27dc33e89e70cf2275c23985450b6a16dc2dc85b3001634cc69889668017002c4ba45b38b66260a2dcc639131916de2e1899a8b6b16e44d545458b6a26ea239c6771391033e33f863708e219e433d8a191436281c5048a0313e627d44f489eb13c627444e180cf0b7616dc4d189a5133e264c2398990819f26cc4d689af019e1512352c67f0c6e11c45168a2f143a1a8450a8a0313ea1a8e4f089d91196276a350ca1d140e2354504469f8d3e263c2cf89908d3f16dc4c945458a8a224233fc9f90b4a27ea31bc4710cfa2792238c67f0d3e18dc2dd85b7136a26dc4d789a3134a267c4c9847113211a7e33d89c48cff19e44e9467d8cfa19ec33b89c68cfb19e44ea467b937a000c4df4679939616844e646778b6a18dc4dc45b58b7216d44d445b98b8616e44cc45c38c72170c4c546398c7219dc6988d2f12c919de00589728c7316cc4c046378b6a16ec4d345b58b7216d44cb45b98b8616e44c445c38b8618dc6978d2d12c518de00589708b8716cc4bf45bb8b6a16dc4ca45b58b7216d44c345b98b7216ec6968d2b12c116ee005896e8b7316cc4be45b78b6a26142db85b91a52349c4ae45b9801625aa2dbc5b312f116d62da85b71a5634a44af45b7801625b22dac97b0b6722344bb400b911225a2004c0091232002a2d7c009122e002a2d6c009122a002a2d5c0091226002a2d4c0091212002a003c00911ea002a002c0051172001a2d3c005116e001a2d2c005116a001a001c0051166001a000c0011162000a2d1c001115e000a2d0c001115a000a2cfc0011156000a2cec88f111622922cdc88d1112228a2ccc88b111e22822cac889111a227a2c9c88500151646441800a8b1f2204005458d90fa002a2b7c829001515b63c0800a8ad71dfc00545318d5a001a284c6ab000d141e35480068a0b1a9c00345038d4a001a280c6a3000d13fe350800689b71a7c00344cf8cfe000a266c67d0005132e33d8002899319e400144c78cee002a262c595000d130e2c980068983164400344bf8b1e001a24ec58d000d126e2b78002893315b400144978a12001a24ac507000d124e28280068923140c003448f8a02001a246c4ff000d122e26780028913133400144878996000a242c4c9000d120e263800689031314003447f8986001a23ec4c1000d11ee25f800688f3126c00144778932000a23ac497000511ce24a800288e3124c001446d800e1244002446b800e123c0024469800e12340024465800e122c0024463800e12240024461800e121c002445f80061214000445b8006120c0004459800612040004451800611fc000444f800611f4000444d800611ec000444b801211e400543ef801211dc00543ed801211d400543eb801211cc00543e5801211c4005431988da002218bc46b00110c56234800886271194004431188c60022145c46100110a2622f8008850f11440044285889e0022140c44d001109b6225800884a70fbc004425187d60022127c3190011093618a800884970c4c004424986220022123c2530009091612880048487093c0024241849a001210dc24b000908661248004842f091c0024215848a0012108c2430009083e12080048383086c0004181843200020bfc217000105f610a800082af0844004414d841e00220a5c14d000905260a58004828f05240024145828e00120a1c145000905060a18004827f0504002413d827e001209dc13d0009042e09d80048213042c00041078212000205bc1070001029605280048147028c00240a18142001204fc09f0009027604e80048137026c00240998132001204bc0970009025604a80048127024c002407180e20002037c06f000101b6036800080d701ac000406780ce0012032c0650009018e031800480c30184002405f80be001202ec05d0009016e02d800480b30164002405780ae0012015c02b000100a60148000804f009c0004025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x142cd49e196b216d45ab49df96562cb458e8b1f162223cc584461f8c3e22524edc75d0eae096413a49af8cda18ea46dc5250c7522ee326863c90fb1b343a3482784fa22ec13c47a9845a0b7a391c1330cd22252371c7530e991b7e116843d06851a86393872311510dbe114836f068d19fe116842f068519c641f86d9113118de44a81cd039116de1ec8155075d16d633888968a9713d42a545b38b12178a2a2c123139d150e178872b113114ae19283b70685127e2cf849e88e31b8c36f859885632f8c1588be481931d2c4a78746801716cc46d85450b6a19e453c85b7104e1ea400584710c6e19fc52c8a4714b6281c35080c91412292429589da819327844fa80c91412281c5248a4713d227ac06285431121032650189f11402285c51480c9147d1ea63d48a1110fa033c512482790fa033c4138a291482002c52d48db95322a8a2d9cab7156a236c55285b3154d236e33c8a75113e22ac444ca99154119e644488db0ffa290433c88271455236e52b87fd147628c45198a551492236c52347fd8cf2289c51286a10cf716ec50646798b761ea450945bb8ffa26bc4ef86790cf626b42dd49df89c6277a4d7ca7f13dd26b654a8891135e12f44d64a95935a01544d74a9396ca001c5b34a91973e00145d04a8f975a1b345d74a8d98d61dc4634485599920f24665443390aa33d42198cf290ab215444e49f39a2a16bc68b48299a3a002468f48278f52285c4148a7f0c6e27ca3d4c827151a138c3d44a8d94fe27c2545c1d103622a260418a878eb62262542c1c311292a0e37c85990d7e1d1a540c31d126929fe4f4809113d529f65238a490aca157c2ce4965912a1624334896494f7129429c4a698b4a166a533c4ab0b9929962c185e692a332b41bb8cae92331434252849e8dcf1b9c26c84d08e0324642cc42bd8e02226215bc2bd056e166a420c89d1076254442041cb83962252531c093012e06ba530c0a5013e06ba20dc41b1139297e448852514bb19b42a54a45916e166c02589608f1f2274435879510751e363c6878f0b31171e2e388928a9b22442a689d70aaf155c2ce49fb839a073c0e9859b056627ec4534a2f84fa01841a58343048a28ba521c84f0f0a210a517c1450b3528b632b81f31125286e108859a94330ecc1dd88a6942b23340d94a0591260554449811b030a05c24ffc1cf023606d24fec8d90b3600e406144398872074c0d849fb87660ad413e49f9832e01ca360c6c10d8e16624fbc3b9064e0d0a4f3c36f06e2166a4f2c33b067216524f1c2950532230c3bc889093b3226438389430e11275e448854d091a152a4eac8b704ed1c0e381889892db226c390896d0e2d274e0e781c893a3070c0e3813d0ac707442cd456183ee18f22aec5610ac622a22adc7d30f9e1f343e8859d0ab61574454473d995a1f54657473b8f361fd22fcc73d0e761d0c2ce85f91151273e0d788c70365159e2b385691151273626c853892c704ec2cd46f98df2258a4e5c8970c2618f24e4c653112d271e44b851b0ca619c431f49c58c1a182c4e1c6b50b3121a643487c892ff1bdc35a874890ab33cc67a897f10aa22623b8c77111352706329863c937f1bac44d47318e6e1cc42ce47d78fae1f74454471b8e36226a4dec7990f2e16624ddcad115cd26e658e81d5163d1bc644d886b0de21a644dbc72112461c6a072c0e5112126d618488a68c8b225c322470b8e1622624d9c32512d526ae21b81b2935315d42b849a799ba16ac66f496d892225b24d2ccad195e1f843f1859c81cf224410380e69347039c44844f791361dbc38f40e19122233c0704091812213dc44849a1980e306a4cdcc750b5231da4c9ccff1325106621884189333241c20e46278c4e22524cbc325082d26561ec829292f725ec684499392f6341a4c8c7cf0f9a22a23bcc779113521a643488631151263e18f8984931b1f044ad87c492fb21ac4be498b87a60a524b8c971112926261ec8294930f18142b84985913a111c4b5413987d204e24c1c51b0e9926062f785f311510dce6568373195d25fe679843f19e925f634d87168e671ccc454497b9a0616b468249798c2a184c2cc497190da162430f46f38de625c24bbc89712eb194c33689738a1e18fa4b8c6f10b3108f633e823c92df0f4c11d82948b8b224c2e248fb868e23ec1a4496b913a06644b5496d8a6216724a5c65312951416282889892d710c420e49698dd61dac3a749678cda18fa4b2c8950c1e21b430f49638dee16624b0c29711fa0a4a27cc60f1139114e2d684528123024444a84f91135257e44986531271257620c889c92971d7c28d85389273224c256880f0b8924de12d82570b2924d61a1834b028a0dbc2cd48f584be23d2499c8950252072a48cc5850bc515ce2d185730ae1245e44d86990e2d1c7e38f89450e39245644d886b0db21c5a489c79d0f3e166243bc7690eda22a2224c44910ee2252484c72512111d4e3ac875311511416282870712131ca42ce48f584ba1652473c895088e023c0e148e18b0a1e7c2b845eb8bd624c42f248d981d203ac2cd48d78dae1b6c2cc48d5912a072c47381c690df023c44a886f1135141644c87030a0a1c1a468c2c1057e1652353c6d50d4d232e18688b98daa1d3245bc29d0546166a45acd251a6919de33b8b7e916719dc5be48b18cee2dea457c67716f1) (ReplayFast.packedGroup 6 0x1dea2bcc5f7031a27aa27ec7890b4616142bc898688bb168c3c9861313510fa643d877c861f21ec27e42f9861e0be21f3c3e907cd08fe22e823e8b7716ec505469f8b7628dc34f899f149d21562dd888b133a28e2219c855086529c642a8a7094cf299c5384ab3995632ea558cca919752abe6558cb8955332a465c4aa39916326a550cc8b19312a7e62c88b0953b30cc6244a9b9862312254ccc33188d2a5e6188c46952b301c60e4a9397be2fd2548cbe117e92a3e5f08bf6951b228c5e54677968619da53fcb450ced29e658d8b2e94ef2c645974a7596362cc2511caef1605002e0058ade941f002c56e4a0b946e222a2ddca0b0b76283a505ca0b144520a668688289157342c414489f9a1a3442444cd0b1a2102b60568ac68ef302b4562400b815a002c56446798ef22aba056ca75111222ac44f80ad0cf229da53ac779156529ce3bc8ab09053343c414497b9a0225ea219ccf1086529c66778432945733b45154a6f99d628aa42accc710a9299e6628854935b330c4d64a65998226b2459ccbf116522c663388b0915f3194457499b98c6266c5468c6e9337266c63d4a5b9872294e6118a51981a29365fe8a4b97ce290e5e88a358d3a2ef2451cb8f1145223e5c6888e911b2e2c4464a1f970e220a34ec8ad143e28d45c2869d172928d65488ba2943f2a3c5d8467796aa19da3f9cb530fe51e065a8878093c32d343bf48ad943622b450f8b4b13c22d6a50fca9316d1286e59a89fb964227e658589f395ea27b657289d1959e269e55d88a191022aa2445ca4d0d3d22064cf89a71142222c5378a4b1101269e54c8a9a933f28d44ceca0b143d138e4cf84e2916b26742714829916a20a44f98d1a905320a469148b5916a269c4f98d18934f20a46904855934e336c42a8cd0934f269c67249ad935a336442a8cce935b269c67148b39166335c42a8ccc9167269c67048b191622a3463948b1933631fa457c8af151a31c2457c99b18f922964528a8d18d922964cd8c789147228c452869d173922965488baa91472a3c5dc488f911e228c34e8b9a91472a445d4488f951e2eda446c88d111e1a745cc488f95222e9a446ca8f1769220e441888d0d3a2e5a446ca911749220e5478bb28cef19dc44189e116c5220e5498b708fe722cc3f989e116c11fce5498b6e8f0322c43c089e116bd1e065498b6c8eff22bc3bf89e116b91dfe5498b6a8ef31de445280ad14e6223a3bcca99153d1a7e34f88a3111a220c538469f95322a72271c7f313da138c3c0869f0efe26b23a0cc5f18ba1d0462e830318bd1d063ae8898861b1de41868890843b07444fd4163800209f40308a1b043905860b08163028e27522fcc7410bf119c62188441087a19c234bc9d111291a062d0808f13f104362d1815d025e043226bc0010d7e1a5c34044d18b42135c2684a218bda299250ac8970cda236a2e5c8930be2299a039c5a10152023c039457f9126202c2bf85ca9413236c44b46e78b421b9a4ffc1cf023628544ff49198b3e24624e9c5a313512736521889c8abb225409489d28ab71f343e7855d0ab50d8e28989cc838722541b08363038523862d188e0925b14ec490854082df1d24496874e82db224c0b688dd02dd038607080e4814f1694053441d883a227220ac4151139107e20f889c8c4b189444a46238c462252310c621112917362e6889285bf0b7c44c487980021a02357c5ad10f116be00286ae88cf16bc23346418c82225a285c5a50a151c2638488988e331c6444d47218e42226a382c705113113ee04884fa826f162c09b4a0780020872383c707113127762d1810c85bb0b7444c42e185c22262171c2e311310b9e1738898863716a418d42e585ca22622cbc5a70b2d22f62d08072910f167c0164255800a09520a7c5a7029d0fc62d583f082e705cc449488582da224a034c00300d105a60b4889282e305c444945718b4615c20e2c1c51129071e0e388948427001c10941c9839222522e4c5c9112521fe2e58892908716bc43f471d8e3a226a38bc717113500260048886907720ec44e46438c86225a41fc843113920f641f889c8ffb20f444e40df81be224206ec0dd1121105e20b889c8a9f153c448471f8e3e226a33dc5a109a115462a888908c7f18fc44b463b8c76225a237c00908dd02b644280ad14a2033c5238a4914a615645198a37144219ec239ca070a3a2822056c9dd0ffa28cc51884730ffa28c44ee80ad0cf6288c50587f313da138c3c0869f135a1dfc4ce88bd133d11ce50e8a2108e619ea056ca07015a282252ccc350e6230da31ec8970c79295e44b8653139505ae0b5889294ab1d6c28d86ac948309841318594922b08e448a49478e8e251c3a64a3f959617d45664a3d876e28ee1e489b1903a1fea39fc3290b29038e07188908d4b17b435247398e721cfc4544949903a1fec4a487f4935b26b44d847fd8ffa28ea219c43319f128ae2198cf693bb1ff451e44e389c627724f6ca7f13d9205640a87fa945300ec0338276944f07440e7859b045227ec13e4a258362238c0da481f99a6207c66a4a17823e052c0d94a1397c60a945f2462b963a18ac58f4a11986a1cac61b47718b6a1dc42a4c54901bd28360478a0391361dbc4484a018ebe25fc3a486bb0b3127d63a484c90e0527c613a821904ed27be366874893d717ec0c9859d13d3))) (q (q (ReplayFast.packedGroup 6 0x9f2076c0ed01de229a5dec2470b352ee6449857d1016171254fc6c3153d265e44e842f132d2ede1db86de976b08a41a04bb38142026c0d545778aea15dc5d8c4310a552b0e44e8bb106762b0c4f24bb1913a10d420e841f033a2342561c8d115852d9e2188b66975f16d433481c8920309cc480827a961b10d416f4a9f8ee614943a349678a4a259a344c7910d11248644c89210e0929ae44b851b0c79207e40f8b0c8e831d0454f48a594d61d0445248b3903e22ca4cdc741133529ce45a8a7293c32c944f0488d964a2232447cb25111d2a365928a8c8ef322d43bc4679916a19e23bec4e3116a1df2056c8b5015922862718b25116a2284612477f916a2c94271877e8d3b138c45a8b250d39222e45a84e3111522b62718b25116a22b2441c4e3116a2c944418bfe934f138c45a89a6910322d4271888090f722d4271887a90ab22d42718854819f22d427180ce9447002c5114a67903e299a219c81f086529c640f8a70935b207c4d64a65903e2992551ca6b15452a865358aa0915f1d0445748b18e82316c4584bad94d6321a5d5ca6b19112ea628985170b312e9e09989dc974b05ac02f8170935f26bc44b4ba38b36279c1148344974304d40e4450d8a1a127a5cfc9b9165524be4008807115115364488465096a15322d9c8930b9612ac2f8892e875b0eb465e44cf8c1618343348589099e166423c85b2973b2e1c18d88a692831c144a087069737086c2cd4b9991261734497c92f0b8d2dc63ad8b70972f00cc5694b95963a079c58f423b84761c825c9c2a3007209ea5c8c60f1129189644a886d0b1218923f3ca490ab2291a3f2c7e50fce21da5c7c4e3116a21ec51f89ba971b1d6c28c874897171e2c41f4b89970e09da254c277052612a402a849e970f0a7c15088a6970b1dac3a84b8383a2073c5228b81916e08cc14c42db845e0b6c043870296ff1aec5bec7570e912dee03f81d103692de60908b788d3f10f434f4b79807e0f1c0ba4b7794262fb25bac81f194e2d8c5598a7114ca283e4bd8a6f13262dda2b7c56f0bf1002e45a8a0f16f22ae45368b7500152de63bc800a94db06245524a6b99021e6c64148b594d6048c53644e396f2138c25788b496f3224c45a804309c52dde689882896eb19e40564b7387a60eba443ca3f154d0126024802f110d03c652480f1148d2dae5b587c680630144018888696e31384381492192421c2a023c02f008e221a5abc80916ad2dbe40787fe96db1a6c3e54767846e281a181c3030ece22625b5c5030f7d2da60a4859a85570aac2cd4b67888e10821d8c3b1114d2d962f6859c96c732d465b8373193a328234fc085169916ee58e862d163d033e2dd80cf0d3d2d865f68b5f97862f5a2ffcacb0bfe2b320c4cacb03122b325aecb210b8d2d6e2c187c7098617a24dbc9b711352d666488ca096af203c1e48b4511252d5644488aa88ff16cc2c4847e96a72b2c2fd8acc96a32bcc57d4627912a16042f484c10c4d2d3e44a85810c4a13042f44b4d824206b25a5cb1d0c5e2c7a5a2c12106912d0e38584950e052cf604680a69673302c6094b37959617dc566436b86da0daa248c72109221c5a59ac589103a16cc23fc47f0bd12cc62b88598965f30b4621407580ea22f2592cb81045e2e0a11cc239140d2c8e2e2848310fd2c86402880d11512c6e40e85b296333254589cca519692c3e2a1859a961b299c532897b14de22244c988aa86d70dac45344c595f62c4224ec4c5093a18922a7c8910aaa13b42a74b0b886a105a581c3b90b6d1976270865d0a712be644a858909ea21cc30f4af78ca6191a57ac58b0f7d1a363aa87611321135e34684d695e30efc01f827491cb071447281c6887f10bc21f4ae991260efc0908ae902b605aa574c893077e04841118ae502d5129e253849e95cf28b43204ae582b2165256fc55b0fa212ac496432186460c842ca4131822a04c44ee4add90421fd2569c27711f209ea409c81311251e1e3c387890b311a2634488788fa31f443e9859c95a30554567c89313812b264498187007605b221fc43f0ff92b1e40587fe8e7f0c9c39f4ac584020824453490b82420f1c11686df12160d02561c89d086a067c20d4abf913210d403e82de957b068c0d08594957700d452d4ab78b6a18ea097c12f13b92ad644983c7024223a60b488e902d52ab60c281870b352aae04282de94b708b41e3827494a700cc0af88868f27021444c47918f221e4c2cc4a518d961d1a527c75d06062262267c4cb099e1efa526c8990eae1c0a525c8970c9a190a521c8970a5218ea51ccc8f194528de6478c9e914b321463088a4946b30ec6264a1f981e30aa50dcc0f1849282e5f48bfe8d3b1a745e949fb977e2f4a4fccbbf17b127864f08a1e93e72c8c59b49ed96462cf2445c88b161927ae57b8b0c93a32bdc589488191022b9a3bec77d158526a65558ac2934f1df455e499f95562af24cec98714b6313a4c3c8ad14a630f2456c8a114a2309a450c8a1149a3042450c88314963002441c77f14862faa3bfc69d146a2f5234ec69d0efe220c4568b888d3b1a745e0477f91421dfc50d8b4e914322844fd8b38914322844fc8b249143222c4f98b0e9117222c4f68af8911722044e88ae8910321ec4d38ad290f71df44508abe8efb21544408aac805b003c006859f00a224dc016477b861a) (ReplayFast.packedGroup 6 0xefc1ed83d9010e2e6c0b885e713b217dc2fe85f8959f225c0ac8ace988f225c449810f077e22dc4f182150c7a166c32d8ba4931b0f6c1e9898d0e26226a607c89713ba19a461e866d112a273c44881bb01d6303a60ec04b01c1250662388948f4b22dc13c46578ca631922b7c14d184a15bc41b840d080e0fd4416811911321b8444b8c1d18d60e2c1d3863d187a195c0d6808711361cac38387051282293c3d2822f145d31ae44c86e113ba25541db889906860d2410d822f027e1f8c3f0859b000616743a18920983b225c449815913ba318c44c8c1d0eb6224c1df8c5b02d6010c3ba4c1d91321b840d681b3010e04f45cd87a50eb61c0a3bac64f09c214e22b7cc25029a0fd4203840d183a09640a688990eb610342038897184a15bc05b81090e46162c0a688990dc20fd43a686ad061a30443078833112a049c45b86370eea31a6329863e98cf225c4e04c1d983a319608a8892983b2264370875b0d5a1d3418687490d9a224c0ac89dd0b16225c63286090c1e20cc60e889503e6049c099863f116e1dd431b4c6591321b843ad889302b2277462e8c1d18c707cc31e4c1d913206b40d9813d1736213c60e80870e0d2e6e44983b9174a2e6c1a14c5d912e193c31e4c5b91260efc62d4bf58006166a513cbf5112d1eae5698039144d1dd641888970c6619b433388910096166c10d852b11361f343e78c5d0f56210c43b463785260a5c1ed85a98cfa1efa2b7cc25029a2264370889708aa115c1fa840707fa103408c89dd071631842b7814d150d15be2d4814d11321b8461288970d5a1d341868749080e10344ee815d07320e2c62c860f106225e46318b7f08f222dc6328293042a166c02b804b04f22244117866d12ce1dd438585eb0caa17b42b745a9908a18ec427884d0b6a19a45d7834918ce18dc14383770b52229a633c897108a18ec42788490cde199c1a487db115131963a686ad13c5214e30488531089318e44a83fd081a073c4e381c898c321ac44d4c5d9132213c3708c5c98bf183c436884498bb22644908c1d8e56226a391c9dd112e2e9c3918c1c98b700fc0b54c598d9230940a68899189f1b84624c75b0e91275612c89d4988f04440e789ce9867012c0724c258a36225a60dc709045e093a5f3c11903590b3e001859c83ff086c1218826829b225c28d81ff07320edc5f3845508ae0fd420383fd081a05340ff839707320f6c1db8be7112e0fd4203840d11361bac167803b00ba015c4498653182220dc304860f106622541e989770c7e224433786670232277433f81af0b1606ec3e387710d1a1d32608c8970f43194c53542cf9136168c44b87a1059e185453542cf8dd6280415182ce829b225c0a687a114d512a61168a2e829b182430784a9112a166c17782eb079a229c0a681cd016e06ba3d0c8970ca61e82541c6a90ed61b1454141ff876e2f9c22a845707ea101c1fe840d081609640ff48cf912e2ebc321860f038b22540e488cf0389303e025877097ff014c44844a98222277409e81ae8897045417bc1ef035907fe44b889b0dd607fc35c88ba83ff07fc449815911361bac44b844b05ee226c0ff844b112605642d1889709521b2c2cc89790a4e2ffa254c1ff1126056447b889b0896225c607889b0dd618244bc851b14a21aa4186876f022a22444ee81af095204f445b4c0f8f4229aa17bc2f70d96146c4bc8bff8f4218f245dc51b0ebe1d223d0c893112e045451689dd181e06b2225c6eb112e1e8436482f7045e0be634c887885ef146c3a48a4f0eb60b7a176c30115e107fe44b851b03fd093e08c8342849b0c045e941ff912e22ec4e481ff02b2045461989dc83ff311c44b863d0c1e225431f85b51066226c3758109020e05345d78a85035a0a1c0e78091189218f4419889b0dd6093400d8003112e226c22581ff055e2ffa0ffcc25049e19fc0fd84af03fe2e6417c85ed0e620bda127c2bb059d093660d88a7049e092c12682ed04ee1c7402b8c109893166c10a824305e21c743b589e2988f30cc08c89dc94a31d1c5288c2a859f09dc1678278987b225c45dc609117530e640e8b6e986702dc44b863d106e207433f8ac718631b2c615c6c912f12dbe35c8b6e981f042405b8ba502e204ec6074c2783ee06b2612c2bb060200e413b414d8c12183c44a8637039a05340d84c23912e16d41038c1d972218ea603c8390c79259e44b896697ff1bac4a3830d0ed61dbc1498bff1122012c6034c1b914e226c127824b05d61bac2cd89470ed61dbc149804b112130463b582929497292c44b4c0f816e166c44d821b048e0d1442888970c1230363758bea97cf0e345f34c07842a166a600c68d0a7a210c2ad4bff852a0a644f188c3128e14944484be797ce2ff644b851b0ebe226c3758bf78d721d224a5c4ad12952fd63348a4297d71e14435884497d3224c5168be8949719a45254be9822a2e925f3c3f5080e0ff4206825905a20b5413e80610486166c5f0c8970a362f9c304860f112a04440e7812703662ebc5f04be7912e043c5674be1945a18fa087c89702b2043c4ee813d0c7a193c32d81b297bf1a8c04a80dc97b314a437c4bd590d61bcc422419390da20ea0c6cacb159a06340c9859a8aaf15542ab4bd3845a0edc13a414182d605044424813877e204a5e8c6b117971d7c3a54bc1835a050c0d84bbf844e)) (q (ReplayFast.packedGroup 6 0x63c0c888a680af02a40558594807b102c206840707ea115c22a814d021e00f402b8c25020904261bf859b0fc20b3a082c109076e225c1cb86090c1e250411a8895023214ac1a489cf04520ddc1be81cd0b36229c01c82fd0572041418d827708f30c3443e439782120edc44b81190a560d2433f8229070222642cd80030fc21f6c3f187df0b3a18f423c8c27010e231c1d3863b0caa192433787390ea6306a084c5a3112e20e45ec839680af102c1fa814d021e00f40848056826727c424b410992aa042463285a3112e207456386cb0d9225e409944979452166a24aca4f0e9912365d58c9480af225c28d803d021e053420583f5080e10342468833107212541d58056892b224c0f783a6891b225c31e8479184e28b4042808711321b841d3863b0c92195433787cd0f9e264437187530ad62762099cbd51135015e44b894102121f343e7848d0c7e199c337805716e220444218c0f0eb204ca02bc74d0dc6015a246c6090c66309c3248655010a22645b886e31046002223cc64d0ca20e9e449815918b50e5e44b86e11132289c47d8653180d08d641c82350a3604f211ac7570f261c8a09ec97f0e921aec4bc413391322324113859a8213213c6234057949e22645cd403d8232101c1fa810f081610341fe8897029a04f441888390c12146c2d186151402196c419882d17c208d4205840d07fa101c44b814d07ea043c416813d106620c441c851b0b461854417860f112a196c2cd80030fa211a401e8087045e125426f8825124100f601e8ba7026605641d383991126194c4b389c71122072444d8a830bce25b445b804b12dd00f644b851b0b4620bc2cd80030fa21f343e78479007a056444986530c7e19bc333868d1802226c4c1881110ed00f644b851b0b4618545008259116e27742c585a90212162c45b8469112e20bc2cd8003045e146c1cb8383007a1d6c3868909113500f644c88f7007a194c5f4403d93aa00f402b85410c6e123424b830d0e3908d66378259116e135c45b808705c206b426f8a2d0fa2000c2cd87d504aa08d4119883502b216ca41ac9dd0b16204e40e87be89af135c0ac838b112609f413c86531025135e44b851b0b46185450088b704b2183c44a89dd174e162c3ea84d704fa09e45278983061a18dc02b859b04aa0a342d44813895e293c29c45a994a220742d489e289af225c28d8813077e224c329863f0cde199c600447989ae11e44bc482f845e146c1078227043222644908a550eb6260c4f789e311360f6c1cc83d30e1e2bd44ee482591ee0b8a32dc119076e14ac5db8349045e08a444c89210702166c3ad853100061c0c3f1865789be167209ec8970a36195c41288970a362b3c31e89dd0c9e196c32981b3112604f41dc834917d20dfc2cd4825912e146c416882f104a293c3ad82e711322f844e08c62904b29ac4178897105a192c32c8825106a26fa412c5a314861be441249c18ca631b46038844905f225c28d882f109630ac4278899112e146c52782e717c2318c4e04c2b94d6192c41a863a96e321dc44d4835912e260c2c989910ed2226a416c8971059043e44b83f5081a043c416c8370a3620b432bc6570c7920b641b8835105a1e1444b851b0a5608bc116889916e21d6c16d81ad145a18f2526c5290a4e1662513c899045623224c6c085010e2932415c0dd11a6037a391ca4f0eae0b8a10ec0910e35043e44b851b021d049e1ed83d310d61f22087c5a3024e1be40a683f5080e1034205821d0b46049c37c889707ea101c1fe840d0232043c329896711221c8c08483a707322b3c467860f106625e44e38895150a226c048869918b21c5a391c8970ca61c8c63689dd0b16225c513410f912e224c0ac898d11260564418810f1056213c631889890570ee41a4824110552636412860f106631aa10ec21d18e61d6c3a4898d112e30aa639c8970b461be41738a4f0e922634615c6570c7a30aa4c6c98d18c131be3568a55149e0b9a4c6c5a30df2225c4c689dd0b16225c3298723144f1f0c44d869912f218f24c6c893144e211431e81f30c9e06b4043898d112a31bc2cc852b109e0b9c5278c718d921d22637c67b09e6226a513c60f18d508762d181270df2225c22a8457080e0ff4206810902b2041c1d38399159e224c30a860f106620c44bc89c7140222540e4821d149e226c3a686ad0d32289a636c8330c7931ae4c6889498c7224c0ac8897077e089c2cd8be90c79316634c876b144f179c2b748c991320b9c46482e0843b27741c5827d00c2087462f889492831824307894091f7224c0ac83b9022e23ec4ee813f1057166c5d28c62824f101c2068127106220ac44b89c1112604540ac898d144e2252623c89906022e6e04282e2824f2e6c203840d106620e42d18479112e04640934b9b904a26fa5c1c66b0c3d26364ee858b174e24c640e87c6904b211463045fd80a626522fcca4f0e91179e186876f17062242093c60f112a09641d5812714a115be3e489310f8511e62268a831135053644b814d11321b8462c847912f21b2c5c6412793ba2e9c2c581270f8e1f0c45b88250cfa278a23cc56f18b230940a688990dc2168c44b83f5080e103408c8a550eb61d243a689ef159e277423c889713ba162c4c68c47138111e62c586e70b3211e431e863b0ca6193c32d86590b26224c62381ad021e) (ReplayFast.packedGroup 6 0x704000875b112e146c4c18c4f0eda1da43658979108a213c424884d1692224c51e8af70686199c0918877164217cc2dc45238d96148a665c58b039133263658978825b22540e7812d0389230e14c88c30529331e1ef8053051d15c62c3857089af1ae426b4b4982fe070409083c70685148e2918baa968f20741c387fa95b71b0c3534ad9969207cc5a340ad95b602b44768ac0815b02b456c48ed95962b344768ab8998b32b40848cae894f145c2534cc38f222cc2660c7d311321f4426f8504976304845d84157835a055c0d74333832a0ccc5d348ef91de06aa1edc3db07a61f1a65fc89718352ee6449864d177132ee35c8783103a20243ff4b0b913a2344585403182b600c24d9c9b31139147e28f85210b3132e63c589791089325e26c867a929b226c38b894d0e3131662cd85630106315e04d80a118b2029a629caa71352224c56a8ad703122ae44cf4c3b88e23122399c66b0a1e191a396c72d0e6512f644985ed0af621fa02ac4bd00aa2242409c58910252f36021849e979302140d646f58dea226a5e3c68f12412eb644d89090b3a1a4c39048cd836623340da4bab8dd61dbc3a34b89963a078c58f42e591320b9446682e695471dbc44d4a79901629d640e87fe90b319ac31d46af90b21aba479ca7914ea2c7458f8b15161223cc58344938a76124c29c4aa194322e222f3c76b0bcd1d063a08aa2916322c4551488d91622a823c0c78111191de63bc8ad895b702b456d4aa397562a8a4cecbab192d1a463488c3b18a5228e4528b2509c622d44ce488f911e2c944518bcc9337223c5e448af911e2f1a348c99b1759199662b88ae8b8712bc2e141f383e61994449463792c218da342c6910d091e3622d878c99571b2c49447a9803e1ea2344c45b0d1132a637088528daf116c36b4aab913210f45554b8b971622722a6c4630a992de60f78b78806302ac0184a53845e1ecc090871d88820d0a098c15102610cc612f8a5284c309841984335866a1c72084c3810211328e302857289cb021c27249a994e626a264fc75b0a221d3264dc6cb0d92166264cc86b107d31e612c8a1908ce31e264ac89d13ca105a647c1ab191704844494c898a36321e334860f15ed0cc6198876698ab31544574c858f361e5420b4c8391361b6c278871e99030f2c2334c7f895a12bc13a4c7d8f2a2272286c4b70a1931ee5b5859c8daf114436b86990f1931e65c3827c98ef21844214c75868a0d2c09183c90b892306195832d0b2922e63ad88b881cb224407188c101c92cb63a08aa0812b02544498121165931ce2b181c487e7225c33486cb07e5220643d88811376062455c4c6f877e31b65c3823485eb0bd444d8a11113131ae3ad874c9347224407188c31345316604980970361314635f86c515112a1e3c1881b158d28b661f88e5975a31444cd4559912e007c00b863f0c7a16d449f8697011a2252204c65315e90fce544863a8353007c00b88950ac602344724095945a2cb462c81a916e22a1c3a683fb07e6102404a8bd91406225207bc0f70ab22242516cc59165a06a41fd83f3081228b2632c8e5112931661f98409014210241f9809b165a0fec2048c59034e024c44b8c648143027c05281b08137026c05081b098cb194c540491b8a7a246c29f4b658be22d92631c6531512191a62ccb71150e1d2436486cb0e9a280c44a8c47912e30ae5448c1b8cd218ea607ca4f0eb6226411682dc9407007c00b8563014e02345014a898c1a182c2cc4a8795122a1a516c897014a02645164095912e028404a8a2d836228b454044c389861672603c01f003a005c2b187a88ea7024427a875285eb30d417a8c3697d3292452380f70fce2242544c40907f60fcc1168a89149e1d6c16e80a50362199404c8a80944f026c5134b2d984a2cb444983f30812298c00f801707f62fa42b181b30cca2a025f4c895184a10241f98be9013a30065ec81b297d3102444a8c2507e62f640d64be190ba210a5ecc897145a2bd2567cacf16792f56361882c8d0b1e1c34288788f1b1e343458878920b2f8c4828be4946b28d44524b9b912e19a43214b2d965a30925bec74716e31bbc44d4b3d912e1b2436585990c1618f2596c40907e6298c1fd8b2d013a06cc0f98a80965b10241f981ad035e074444a81f31633225c57ac63d127e18fa567c8970c1a18f2540c8970c7e18f42da893f038d290e45d89c38d76270a514cc8d1921289e05081ae93bf14a429389bc93831e643fa497f8eb61d420b9c89302e622fc0b8496f912e18ec493864292db20743cc87fa92831ce42cc86c90e8d1aae40d86aa925320743fa49018486166a47dc1ad013a06ca464c895160e18ac43ecb11164d20e65328bab163120d665a8a64905f1aa44948968905b1d3c49487468f5718e436488788f53236459e4563839e158a3c9c45708aa2e1a3a9c0a703a222522c0c5ed0b0217a239cc6e90dda1662391c6c90dd21d2238ec2bf0442095c3b346e3806609d232dc43d04562a021dac5250b750ec61da83b08cab2cb44ef8b07162119463ab86e116fe25fc2cc45bb8dd61dbc4a345a990d627322b5c30d137e251a26bc6e116f9125e25d8397894a127a1bec5bb169616721bbc75f095a14ea18dca4f0ebe24020fbc1f712cd08d613c88f704ed063e1db89d4829b0edc3d5410f949e1d6c3d48898820b)))) (q (q (q (ReplayFast.packedGroup 6 0x282a5bac47d0a6d1f7e3ed87df11512d563f0859c80bb291c5f4805d0b3529be4d68a7114de2c964bd899316a92c1664e8ca11989228e451889695b329bc4c9498787ae2e1a478c4230852229a471c6d50ede327a451c51b114522d6220884f068522960f9863c914723c45d888818db2226a239c8e308e6220232ac65508e6238c45144e38caa11cc4718ad9114a2c9427188b5130e3132570cae116e92bbe4718473171d207e570881e941719545054a958caa2a524d0c65513411df6239877c9143195423988e315b2228234ec47311c61a72445c47311c6222a456c65511c611cc56c88ac934f11cc4d3487b88e621ea067c473019d26ee47189ba9447238c511400b91c6002c5778b0492f72b844bd499395c2264a601c65518052bb64718aec95d7238c5754c058caa30125d8c8f102420e541c38c4f0d921b2c3f88979139a25e41a18cdb1135273622084310ff91d8e13e8061048a158a38ec79510d620fc4e6871c896312c4687827c89631d8c2588538970b1b0c5c24911824210c41a648f199e6347444e8395070e0e741cf839b103a226c689875b0a361b2c3f886b90e9a23c45b9889d13660484218819919fa2ec4224841f069a1c3c48883db0b1616144ee859909b2276446882cb157523c644a8395070e04842188cfd069a24441ca8387073a0e7c1cd881d16e616243c187c4883f227420f88f1082d343e1818d0e8fa7160c3e987c49a3f066c31e4d1d8d92344e3ad851b0e91341e04680de976322744d9812108622ec443a834d0faa1f2267ec12108620d0a5c2c75b0a362e12441c51b0c8d1dfe471865508e61dfc5058ae31105283e5708a71141d33ee449811b02e633be0a381b299db202c3fb4ce58ee62fee361874a93db27b43c04bf987921fda492c3c702d5240608c89248147091c0a5859a80cb028c0328900973f0f1c1394b1582422492571c905179d2b8644d8cfb10ea33f232acbf916e22fea21fcb170ca9079e217889d088210fc4ad883c83c7079c0f1859a825f045c09749d591321b543ad870691c72b840cd8ae28c2322545848b15173d066e44b861103362252362c34b11c60d1a30cccb11852328461f8ce48c2f0f341fb450980760a8c11a448b80762752187c5cf0ba62daa15ec50109160c3c15e4503891a329224dc6bf0d8a1662187c49b19d90af628484db0a06227428082bd0a12140c44e846b08ca0edc192861719de140c40e8b6b0b121404270830e8c2f226444d86930ade1f443f08d10857b0af4689846b08ca1f443f083b71a0d13ee0218274861f066c30b8619061e11ac44d86930daa13ea284c5011252122c28446e386021b8a68dc937157534261808d089a3308b42954ae582b62b920dac9ff0369140e2818a3c8917226c349848a8e1b1d6c3864d1793e627823ebc50111361a4c2b787210ed21f5a68aca8b031d140e2818d138ade1a4c44d418f8b3600e40c74503937e20fc280846b08ca1f4428187e11a263444192881d0fea122c2844d13937e140426d8920805f00bc11a4d11845a3442021c4af0086224a688c42f0695343e02185389a1b09645c388a7079a0a62685c22d04f9342601c827e892f146436284968a13207464d849b16d506d62b1859b010606d227fc4ff0a1215ba683c42f045a0c941a54d0595e626e457d887c9a0710c40d94d0182423402298c32508621af2280c5010a6215ba680c1ef16f51c6644d871b12a61c62634c51b18d133fe2cc873910f113ee4db84fb0e3533e61ec8259051d33de08c810c99eb11cc4488a310fce21ea42ac5630395141e42a847289b7136c283856e82df1d5c238816e99e71b5444d4b45915e2f6a4a7c42f064a265c478841e9073315441c46bd87722d12245c48b09121c6a35bc6b70d7a1662382c6050c0e16620efc8b703be2e1a15ec899057a253c3824cf1823e06ba42ac855019e1f9c5194cef912a1624676c81d16d525163648ac68f8b1f144a287c695f3225433a8af880bb0174032827897cb08a41b788e306952f8e44b86090c790ade5f182b717c933ae3c08b27167533964728c9099c716243e54ce1822e0d0a04fc2df013e0b9a3c0cad90f01228e56c88a293c32b644f047f395b21fca53fcad914fd19de56c86768eff2b643bf469d95b21a72441cad91105337e220883e938b19b42f246ab8e7e0edc1d7446791361124355442b8856119a35dc6bb1389337609a836896a32274375883a969f047c1b8834896572844610462b965619543158b50924b10f40d647a787921e9c3cd83428c4f22543138925169d180656586011599130e59184c310fd10b6216846692ab1efc4aa87c08d631d5c358874e9497180c52546298cea16243144cc5996232cc39e8c8d146d0ac66568caf0fc63312155cbe317ca0ac41554cdb909e2faa09ec13d0c26293248ec5cd123a21fa66cc1f30a712bc6527875715e117ce227844d0a522a0a282c505113117be2f785f310ed128e002859c8177224c394872512122d942518b98817302e405d827489df226c4848bad09de1c7a66bc52b076e334266ac1cf0365334e0d981af03e6021c29c4cd1828a0d2a32bc97917d5141632b8504980f01fc6034bc791321c945e34ccf8fa21a4c3e44ccd916e26225a4c58b03890fde0e981cd114d070604689a282ff226c435879507ee1bbc15f889902fe) (ReplayFast.packedGroup 6 0x3726d5c07900e536a61188aac8fbf1f7c6574b83912a13d45c14a0b93f6282c60a4da78862105a6d2cc43183e30b26d1c231140d36861988cb480ef022403b47658eca2f820a8c15302a216526cfcbdb17e136761bd83790b35341e32c864b13210cc61988cac8fb71f6c65740f7912203dc6834a0f996a33a45074d998e2636626cdc6c30fe907263478ba8812f2a1404b81c8801321c400444b1896209e24f6cb2713d924863db87b51241366638a87c885670acc2b14d97983e30a26cac667125d16be48487d10b5e16726c9c9791989153644884650a99364600285628d071a0c3844d8f8ede1d326c6c42f11a2107a694c9ff086a31625eac8b70b3608c414b48618ed62f52285c76f10c113b6276850a990b10bc4688c84969b10c45a646b78d6e34a42cc4d8b918233f26c4c89d085e107c6c4834293e71ca438449bb9376274227bc46909ed222e44589b913e5362608b88d09b0f213441f4b2594ca22cc5924bb18eb614445d84c5394ca264a36bc6c90dad1a3e43986990f2e204a2d7c6930d1e16ba601cc5315d52fbe5f78c029b0b149c64d4b6198062c446758b609abf22dc6a14a2b949203f45234993886622cc4bd8a2b113e264c41448df88b2357a42cc34b11be0d1228fc51f10b1061e0c380688203291c07f8100992f325c2cc44778b3211dc2f1490d921a2782534ccad195e26941c0837f14d1360e01d8b9e825f05440974d81806a09e26bfc37f06953526472899d194a2b845598c91191a1cf46a44d7d8d86255a46dc66b11b535ee4ce8ca49af3010c29c490d9ab227ca1a3c347121a0d02697cbbb179e284c6974d219a4214e2084c7e3021135de5eb8bec9aeb10341fa81ac97ef1d5c5fb4925912600fc4924d7387921b1259fcb3f0fe51906301864f0c81244618f89e71221340e0908d0295ab2b5457549578ff2255c3fa4d7189b227626b7c29d177d35b61fb81b08af315e45664d6b878e24426b4c095116d2fb65f68c0289d301fc45b44d189d213426b3c5f904e90ace15983f69acb267c4dd4d63833a067c2ca4d61861a1d3a6afc5151875095614e825486630cc46574d5d835e23740d84d5b93762bf23d3c7a70ff135664dd89ea9aaf28ac4c94d5593d6345a6a9cbed1806304a5bbcb7718052d6e23f8b5a86fb1544002837c8bef2b2c566818d0b4a17da6a8c19b033222546a7c8971a9719a44b74b3b891a33a46a5478196761e0245ec59b116e095203bc077117906de2b181b69a9b00ec15182789a9732946a4ccb5141f299450741018202229a20cc79b0f2a10626a3c1f1085935165b08c029a8709f445f827a98f710c409083c711820d0a5adcb5b18f535063cd878316270f1c67e481f95521234589881e86630dfc1c0859a809f013c05583308d47147c2cc84b9093d068610286a2825f06840974d3f8002293269ec033005934ee3f889df0e9134e63b586c30e9d34de0fa83070859328e2c28ca2849f10c412748618eae1ae43a8485b90c2216c4544d358cda26bc49d863e90a71e5443588529a5f27ec5054d298d0e0be227bc4611136242427684f6905720ac44845738b0a15ca5c5c6931a5d15de2bb8c24801319bc0044537890a14da5aec8970c1e2e6a2bbc75b0aed29be27188ad1842284451a4981993a324c5828ca114dd2516046859a90c7218c41f4923912626045ae48b59936313a451c30f16c91cce307873290bb000c2b145778aee228c38ec893139115de451885d0aee226c36c8395070e0f4c43588b50d8a135c38e8c4f0246047c2e58d28916b21ac36c884f1715217645188931392226c451857709ae313c39187ed10ba225c365839f07360e541ce838716e621ac3ca86d9112620744a28979108a10c445a834b19ae248a699c8a90cce220a4a2c7951a56213c4a28d318d9632e2537ccb714dd34be3f087c09a5b1a4c4db4c5d912e1c1462e44f38c1a13ca433c867115134962c187e30f8924e633486468aef225c44d85771146224c49c89438daa344a49cc6cb0d9219a463145778aee225a491c1231a51217644985f10956171a2bbc89519e624e44518893103a34ac44e88950332228c449880b0ca61d6c1ca8387073a0e6c2d984bd1246110442b894310ba105c44d89090e9a17bc5cc887f18fe15dc1658d250e11248e45188930ca6202c25e85b3073e0e6c1ca839d070e1ae436486cb0fe2225440e863d16e6224c3298705113622740cc875b1126248c21a841d082e112416582bd18fe09f4030859d0b8a0a742b18545092534ae3c18ac69273228c4498653113a0e541c3839b130a25ac21883430696226c091811f089224e42e58d131a53224c1c3839d0fe21fb42e2887f095e17b413c8909054a22dc2d2859d09b61a4c693c7e10b5d349626c8c9a993f2ae464f4d238b162a12690c4810a7934761fb81c496c32f3c5dd8a1316c113ce2798c96993f269c64f4d0f9212137c4ec4cfb8976127a66dc9ad141d2c962198a2b1649331636c8cda993f26ec443847296ef2f3c5e28bd716ed1dde3bb8008970b1b545c24c4d93221f225e3c1cd0395248e3e985fb978e14122fbc5f70bf61672199c1150665155e0f9865319f5154658e81e3163d15362ab854d096a248c2a84bb199361dbc3a8453f822a277223ec47d0a7e11ec24185e488fb11f424285e4971f048445a469d8d3a)) (q (ReplayFast.packedGroup 6 0x1da35bc5a30d6d2b46149821184220a3a1b4c23306d1256e28d8ad0884f22dc0ee895a83432244027845508ae0c941ec889b0eae224402986d51ba22fdc6b08a4b0a3a37d4150829f084e06826fac1991ac622540008587149913a641381dd139e289408f84e89be70a3c6f8818100ad1126224889a9be30374147806f030207926f7cab7076e209c151829d18ad1ff64bc87fc98bf1b8462f4ded93422a5a6f5c8110ec924ce44a8891040e06640d4808d0886037c07988a68b5f136448d421d912a06642b1889b121216bc2d2859b0aba24cc224821c9bd31b5452a43b38766379e1508826877711541dd4dcd912a081c0cc8dcc9bc722540cc84431bc5373615082a3053a22dc2b1855d088611145c380ed1b99379618680c89bc7074c0e341dd853a0a8c0ee4de19ac62c2a081c66b0205147e22d84590c1a147a562c563055a0fda11fc30907ed08060aa8aad03050786018859482ef1b5411f41038c1a18ea045c8950332022c63284450886229c56281eb0402040c0bb821283bb07840ee4ddf888a0c2c2374c2783e6309a696c89b121234b42ce4b83912a2a245c14ddd8b161f126edcc9b1a55315e2b18c570b353766435884099ef065467b40a780fe029a6ebc213114d370e3298dc280e301c444e8dd5913637543098615113a146c45a4dd5913a1b643c74dc3975218f2495c5b51255039e04780e6978f073c5e34dad809a0a4a5e3c1d1031d08061008bc69b3b0c344c14c2791de309a4b9c08f03c916a644e86d90b5124fe45383f703d606c2495c65312e51aae40287fe8d4f0dcc65841d783ae2e1a089c60919890436448820700a60f6428e8057021a044c64d8adb01920c3452582b9051d0b1624d86a6847f1dbc2928946847b1dbc292892b0192181464d41e582be3672038c259113610c41928dcf1122014c68a83d900e2115c22a86d50ca61d6c28d8a550e92232c429828f132a19f40be822d05420a7c151863f0c7a16d40cd893f112a0fdc5d0823d047e0b1435586d508920792355c95d1b860b0a0f2cd3b0fde176c3df41e183ca07842cd4071913610c41928dcf1122014c68a83d911f20ebc0af86ab033e105c038806f0ca61d6c28d88cb1b5a18fa6e8c7571ba1374e44880ed114e08144d14dd18d721d3a56fc895040e3722098c19d0261109e2138dd112b90ae64488283057222da095c12b03051216255892d090a2e62311cadf0ab6137c48d46218c42188c49f88949ba3110c44a868b8daa161c3454dcf91c6226a3a8cc9b0ea1315e03f8c569b9b07ac0c54a8b89e21c5a543c6c3150d26de5278a8b156e063a3a9c95b0b351a6e33e869b05291cae44d8717136e1cac3a94dcb8cfa33326e4c895088e04d45424cdd888e33725d0c895088e2e826e3c64d0e0a18f269bc11f0b3521f657d887d0f0105be305852516fe1aec0b745b7877e16da1ddc3bb1a6d37164d48a3f15a9062e0c582129b872574037869685f3244c17c4dc18eae270c6b04d158a3634526dfc11f139e052c1a441c1912203a40e04d158ca6295c31e861511692ade0e7895a90a7083c10c88c28fb71f6c65645619136225429286e117ee2eac429852305661b244bc8a4f156e15842ae8d148d57088c3558d9d82ba16524adc11f139d119e3cc8466907b20f44ad87fc925718f44958642964f2c9c3f941e38c5a128c0f14c5b9492291c07e8be91b3a04024b8c50f0c8121b6050859a8f4f2fc454a4173830a05ca312c7a70fe9127644981ef18b5123e44a886d0b1225c4312847f091e12726decb4b172a15e26c0c25b1b0135de5e78a131aed1536334854c893b1f1c5b5849d0b39227e1dc8121087a0d32414c89f1051153632788828a17149428544bb8336182420a410182022922253c4bb094d118e231854c8ccb30fc3324dbb93362f6a6dcc03702d91a26620866488570bf41fb41a38eae1a22039c1a300e507e60fc842a93e7137c4f94c5f909e317a2b3ca490ace291a199c159066522ae45281ac8f0f05042cd468b8a52149c52687870d160be2444c889115536de44b86091b6b193c5354db38b061f02464c8c90f0136c6067899e9b5f2fc45754d87983e286a69ec8e3146534d621a808503611a26662813d0d6a1a643444c5f8f0a317a358c76b0d6131d60258068983330bc62149939962264a473c1a311cd0ae6046882a85671dbc292874c83bf0fdc15c82b283bb077c0ee8b86982f007c602c08d0d2d239e44a820711cd144e28d86cb0d923172279c51309e52d0645b896094ff0c7c58945798af22b2a399c6530e651eae228845b0f55237e22688de8d0b114422d8684911f29fc44746778cee223a546ca7f151925ee33b8a8c913f25ec44f488992f6222254acc0515292bb66028c1895d7301460b47798ef22bb2056c0ad15d91fce5a087f295af2b5c57546578dd6195a42cc85918e9147e28f889697ff361c44e48db91b6225a320c641112d2d1e69a8896929f253c44e4467888e119a525c76b061a1dbc5ff829287e71b241f9478d88a21e323d4c01d0f51196e00f801b0cb51a26228868883f707cc0fd412f865a04ba4f0c0ab1a79274e1e48b468f13292c44b45c38246170a2c3c60b0f12161c4e940a3814a028a445c88b13c11ade4de86b6963719a458d4d8d918236320d0c89101da06844534c1d912203ac60e4dad8b6a) (ReplayFast.packedGroup 6 0x2e6a0b7c19b0c75052657283bf075d01be12c806e821b111c4ae406f913601bc28d889d189e1b8444e86c919921e3a073c11f06e20d1205dc43708a502e655b8c56814f047c0a483408117048417b4071913a244c6ec406f8f4201bc03886050eb6146c32e84a50e0a1b2461d40719b9e224402986530f42066c19283d90eb6146c1db80a707b20c941db806f0a361d6c2188dcf1122014c32987a1033601c40aa8af50c7e22542da8cf30d5a1d3418685fd04220a3c151829f054a0a8433e808b0b4e335c242821c8117166c04681a901ee037c222853b0136022c49940a7875e115c22a863f15ea16d42ed8cf30d5a1d243a687ef0fe20c342fe828f053e0a840ee867d12662e843df88b708921572045c31318fd01be3d0806f0c0a181c44d86d51936344a037c0bb1122022c3d0819b064a01c41ec843100de22541038cf7156e029c1db804f104e0ebc05c829d054622dc1fd8c04814f226c36a880f0eae1ae469d8a7480df02ec448843101161e840cd832500e20f64305860d00de1e84306860b014e1b9452140a781ce226a037c3b7009e0eec41383af19360a8c22b84e903ba07ac5ec89cf170e293408f8119000222dc2ca8077113601bc053868b0695039e3d0819b0c1e10c419284170d760f643ab860d0c1602ec448805300e21b5435887491b820a4c2948a4d0002013c0d086b7064a10c403b820481cb04644e740bb8f42039429280bb01161e840cd832500e20f6421880e708620f6405d85250dca022c3d0819b064a01c40b783b707760ebc22b8bd909d1039e44a8ab719a20edc4138d69075d02ee3d080bb01cb1934303823d113502ee04587a103360c9403883d9086214946688177076e0eec0f58827075e2f6414e8457112a2e1c221856112b9022e3d0808b0176039c30186050c0e043405d88910f42039c3018895040e181404580e500e20edc413829d0546066c28e8a4d038200042cd81e5025201bc0e781ca821b226c4488895040e014c1ec82c5021a326c6f2410d912205746f940e78176224403880e5076e209c3d0819b0862039c1038def156e22dc0e080b1016609d2073c8950756022c3d0860b00e2039444d80bb08620eec0738af5149a00040f2806f0a3a18343078891076e209c14e82a3053e0ecc0cd8325083a326c34586c51b7e09b41bc820d1ba5039e306860b1122014c1db815d03360f640f9863509d20b14106830b1be502ee045889b0dca039403883b702aa1e84292876f16fa1d344ed84af017618143038c9a81770edc413829d0546066c21880bb0c16147c64d40bb912a26dc2b181f30a8a1fb42e2408b81ca01c41db8827053e0ecc3d0832507b202ec44d80e500e21e8404586070c9a08f205dc8910302193405d84230852084c28d88f101da18fc1d586070c06225444d8605058a1b54448820700a6209c25d8c9b1ace03246f28771051e03840de82b90162062a05dc1810c06225444d86070c0a18244488053076e209c1d9815d02aa066c192895d082e111422184550a3603b416280bb0506281c0f2810d01cd02ee2248603112a226c448820700a60f6414780e1105619f415c80570122169c66b80010e3202ec38242138c06225422b8445097502e64488895040e014c1dd8dcd003a02e20c0c89100a60edc413815d02be066c192817708620eec0f98181077610c414e82a303360c94307860b15ea105c5268457000207746b08752830322546e68207156e02e603b82b9140d022e29283b7104e0a74151829f0766066c1928431077605dc0f988c717b202e431f88950b6a158c55b88b71136022c36a876f03ca08e4140872b0122112434b4177877610c41db819b064a13a46f78457112a183c20b40e581ca084c0ae889b02ee224402982850dca1d5c3d0819b07b207cc326863511961d242188211051e1aec0c0889500ae2452072c21302ba226c0bb889100a60a1437287a1064a01c41ec8431084e0844147867d0302015c0f28df100de16d4103820d01ca18fc44a85290d761e345444427861a3742109c7570f42334444880530426180c3028607112a270c103889b0daa1d243a7851d149a0c3406e800112e5084e3d088d319a22244029875703360c9403883d90862226c36a828504260c94218889111361b543ab819b061a232c3a7851d0d7622541038dab156e07946d1894d0501084e10885fd04260c940ae815f19a22244218819b0c1e182c57a8417149a115c22a800100ee109a109c895040e36ac55b882b03ca236404680010b3604f41568067055e257420b8445088606f422a893f114e231c109494d91b202444d148d38eae05743d0819b064a01c40f9864d0c6a10c44a68cd11122014c4698057113600046d186d511960a1409e87490bfa257420b86bb08ae115444a8ab70886081c62b882b055a019c15781bd1bad253632684310f4218d40f9875703360f644a68cd182ee226a4a6c89100a6226c36a88cb050a1d2410886bb112a245655b8c1d18ad0d1e09f810b068d0de644888d90b3602244d1420599ae22da077ccd1068501de03b859481cb224441580e5040a03bc07588d9023e0d0c1a280a707610a1636a86b0842308442fe4149829204fc0c142819136281c11c8915129a1124439895d03322252053c37b050a0a041bc88d9014e166a6b0c15d02be079403bcd6300ae))) (q (q (ReplayFast.packedGroup 6 0x3143078613106626fc1fe840d12f229342cf82590ca61d6c4bb84a50c7e1d3444885cd061a034c2ac849316ca00141878113825a2912069c8970c1e225420583fd081a36ac2ca803d016e07440e240c5912e03144bc85f31135031e0168c111125031606289bf0d7e21e437f89691135031634a889a80b300b44498221002a0004009840b112e243c02c851b14d618fc4198979094a173447a83350472174c2e787be80b31c74016c90f005a0ee467e8059045a226202cc059112e146c6278a6b0c2a225c04eca6b0ac101666db802d0a62243c1dc8cfd048204841fa840d112e07cc47d8a170b36027444b81131b6e00b41dc812103e635d4298890f19fa090420683f511f6285c2cd806711321b84043822f15ca01ac036851b0eb61c0c3a68831061a18ec50a8058813b194c5d240598b6a0162033c1f30ca601f45728ba4805b096444b851b17fa0efc6db83f5081a115422b802d00ce3574062809d189e077441384b109b2031a04ec0c5081a0fd46db80671aba00b444b851b17fa0efc089840b08aa115c16f809d149e00f44df874903ba36042ca85a1018f18f42b040c5881a0fd46db80671aba00b41d588970a36156c5fe811308160ff422a845703e6196432585571aea048c08a80c5112e146c1df86e1109e313c0ee86cb0d9236044bc8cb90b2a18ec43785a11a9616d46918cc2818b22641f882df013a0bec52789bf050e0efc356874d061a35340ee859b113608543b687691186343440e83d3039a1e144b289911b31019e44b851b010e019c44c86e1109e313c3ad87070e9a27d444d87111a61019e01683ab0ab62ff41df8db702260ff4206845508ae243c03e8083007a165401a823504ea293c14e80350b3e020c0428087112e146c1df84bb112a077c0e2806702da194c52b891b0c7a14e437c863f098e20c441b89790b8216fc3a687490992226c42187bb0fca227a033c06712c500b61d5855b17fa0efc6db811307ea0ff4206845508ae031c34b889900fa23dc04182d5007a165401a8277005a0efc01a8083112e146c3078c870cd205b4573818b026500b644a81df038a034c01a88970a36194c54088b7005a0a8408d813f01a20314130845281a705b409d8132818f36dc1fa840d08aa115c6ae81dd081a0fd46db8d5d112e146c2ad81130816115422b80d3007600d413780c7056b225c15a40c7912a07440e681d30ac600f4107821b0b2a0fc444d868109d21d6c42988cb079a08f40638b9c88a7114c5ce44bb912e183c15184ba8d2f1b84427875b05b5077e0e781de81a7225c15d8bfd077e08d444c86e1045e09dc527884f0e06136444b8983061a13a45a1870b081a0fd46db8d5d0ab6044c20583fd03a2073c01e80d3141a226c2ca870f0b3e01443c88293047a049c1078bf51981034e0e781d1061a034c001804b052608f433e87850fa2049c44d40d38b36226c429820f0e1e1c4440e83d3047a255402883710b2a034c34042bb912a0ad63078d4a83bf07440ef82b50576166a345c12d0c6b166c45b82331185029604180a51ab9156e44888970a4a156c315c897142a30c22b0c6131935156e5d5889a89170efc00b801909150a9e15383f68a8f021422581e08a7b048c455453b9b72166a28fc1ef179113a63708a5480d3041403441e194820782044c129040101d6044807488eb0ee467042f3813e28ba089cdb70225076e4288c0c827b1ea40ec81db114d044e08988990442225c089889909d2146c04180150002004c20583f507fa103422a8457121e121452087670472368c44d886b027a293c3af82e51a8622dc0ee811b036609840f98b8705e61c640488a80827b1e143758897010a146c043874913061db43b48475027a2fac425851f0ab6341c29e451f90d615ba23ac897010a146c0418087077e14242cd84bb0c1e25e444a847519b227fa25dc8970a3618f40f98d29097513a6089889908160fd4206890f09d2088444c44e985be293c2428d5d002a004c5208da311361bac1df8897140e19f400089830ece226c3b687690f0a21ac2b78d0714d6183c09e88950a12158a089c223022512ee65f8894895f199c33786a084c307a40d9411384ba243c2058a070cfa225c1fa889b04c221ac370800107fa10341df8b8f09d21e1462f8cc50226195c25788950a322e3423a8d4d1b461d6c4c188e30ac61da43b68891041a0714043858b097614e2274c90f162512ee68387c283471614598411398be225437080150026068c08983bf11ea368c6a681ef0ac6315c08d89ce895f1b840d14485824227da0c0c99110220602224cc9d192632845828cb718a50436086889c886f1d3437d8720885323fc148442792b21fda211caeb185a310c54b8c551162304c6148c3f1a910fc644c882505c1029644c80a5104a02721d9cafb0c222c5c31543798d722f2a1b8c58b0b122a12049c09301320b82189c4e10eb614f204ec0a5013a0b8217bc5111b1d0b1611682e885731b0435142a58c0e19ea142c7df1959022e03c808a85070c744f386bc850313ac33d423d8522240c14b421d855e0fc20c6c18d147e224a109c0910a8e0372108c64f087a020c0f98653191d064e44e860f032505ae44981f3024205aa106c19b0c123572102c89d0dd61e3a0d0c89d10d62d420c5c11b19de05d20c0c75917c105de0cc88950336) (ReplayFast.packedGroup 6 0x6c00b818c8ba7008400e818c8b8300fc2c8442987920b920b8c349085205c22dfc7d10b3a15be349856e89a704842df428189a60a022dfc3c70dbd164647488928af7194c25e42df85be22622b0c7851931156e3298d208a83371c44b45398b4e2962290c57b0b71058e64f81628a171ff444e44cb852e231414c4115824604542e244c9907a227225dc8970cda25e44b74485887a089424241a38b0a068c3d787c6896332c46738cda832f00041928b02830b01f40cb81ac829f073c0c2814e8937048421e88ef1629119661b82f5161d114e2358465103a333a224c891096e148452e443782aa224a214cba516d1109e449865318fe17121fac899045a2aaa16fc22105bd0f3604181ae87330efc11a438b8daa142a1c1c971112d0d46292877301910c3e31f893b0c750b9621387f885ab0f7c0298429198d09be3c58cec8497224c32985b280f7215444a407380f601ca11dc3b71a1508e6673899d0b5228a4570421d916e07740ffc0831ab907f6376886083f7365c62241a7861a278c462829683170c344df882c830316d41038897172225ba0b1cab911262a9451f8d6482af1cbc39a88a882871e0c4d840c78546360a000c897018e184c30a88370a36000445a88988273214c14e8826826f20743ca8b6e821f228451a84e31422302a085c61311c1023e2cd8229126901666ab844914721a9c45940498ed625f201ec087010a252a016cc4111c900060248123137e00b4449840b07ea0ff42068897121e34642ba857d0ca6050c448851b0316225c28d816304b2050c448840d07ea00b4449804902463464329857b137e0ff422a845703ba00040438085010601f44a5803d14d620c4419860f112a074c0e781cd00b2146c1868a5080b3043c09d8383079a08d41fb85b3057a010c17d859d0a8209f42af8180800300b444988970a36194c31e8143112201241fa81231a32225c419860f0216225c307889508aa00b4449804907ea048c68c857d1aea10340ab805907ea0124091802d112634642be840d02ae35d422b845502c6077412c81431122225c3298575137e102c4878301017e2d7444a8dab03a607440e7803d14d620cc30a800114860fc4550827704960e0c09d405983f607f409c845702c6077412c81431122102c1f881a7005a224c02483f50246346444b860f112a074401e81cf1066115c22a816303ba146c12c814311221034329857b0aea26fc20583fd121e000c0258059138e18fc0478a85026e226c1e985e713161cc411d41a78ac6085417586171185062e0d78083007a18f444b851b0c7e023c540418185aa2e720b1c897018e00b4449804907ea048c68c85750c2a126c417889a80b3073c12c8ccd132a19f410a889b061a1c8402c8562809301241374143805a25dc449400184b2213c6548845139e073c0ef81430c2609641808399070627842ca82210002058c4bc8a4d16fd050e461813b0cfa0c3428d84368277230c149804b00a2166c1188594821f09640a14049912e146c01688930ca618fc1fa8049137e225c28d802d1126031c68c865308160ff4206845508ae243c2ac803d1136225c28d889314ae194c2ac808f1502146c30a8a831402096430785b5011e2a142c5889503be073c0e68de30316293c08783d311861a2c1198351148a0c241fb8aa11432017c10e410f8ec21d54419813b03fe01f4087413b8f8625543e787cd0b22199c454410b937e225c3ad89830a3610341fe802d1126194c2748d9d189e1b3444d87690c7e199c2c985590302042c20688970a360ff401688930ca613a42ac8c4f0d9a26fc3ad8d9d0002132c09d856f00a204b45a0410b9b2612945cc85cf0ba60f6c3e3812d0215023e28d86150c1e22544198091011e23d444d8a83031608e447a8335025a0f4c2ca88b71186014433e81a7052508e60ff87170b26199c346856e83ff1a644bc859f0b2a088411c41a7861a1c5a0c5c51b19361d220a1c3d30217291400d868a818b08b466b4049805a224c1fe840d04de01240858143038a225c3298b5c80b3000c3984049809200b444988970ca609bc0628059034e062c4198a6a834f012444b851b018a26fc205874d149e08b4172418b805a224c44b86530a36226c20583f507fa1034186876b0ab200f412c83f1034e01f4467859500a2062a024c02d1126225c329851b04de016422988970a3600b44498a570ca6226c4df83fd081a07fc44d8017007a225c28d802d1126295c32989bf07fa10344e38a6b190e0a1c41986151506096445b804b061e00b444989bf050e005c01e840b07ea0ff420688971b3a12c404780d10b2a00bc1c580488963225c329851b1502069c087430f83160a4c5428383011e00ba0ffca6b050e156430a859b150609640028243042a230c1c181ff177e08d45278043061e170a229c8950c1e18f2187c49316c900be47a802f0b290a1e44b851b14ae1e8430a8a0084df00b444989771121034e3b78916818b034c44b802d1126016406380c500de183c44a8833137e0ff4206845508ae146c329875b138e313c4bb85cb04b218fc3a684cb11220c342ac889b027601440c581c5150a077c04886370e3617642eb8a211211062e2c5810b116e18da09dc8970a3600b4449840d07fa25dc44886530ab200f42ca85a10a36295c45a40d3912e00b44498059018e)) (q (ReplayFast.packedGroup 6 0x226c44e8199124e07cc19588e30ede226421a89ff12e2203c15584471216268c0348b71021a03343cd889507960f0c42a89d30d9a230c119835d148a071418c823e819b033440e88c6819b22542238199086a27fc40789711236142417d828b0d160f741ab83cf1a3901a644a8199086a27fc40789710e8e12543668d431236089c1e588bf148a34a406c831901ae033406d83091bc601a2155c6170a5a28742838a73015a2c043088b09112a225c3278d050fe6002c479888f109e226c0f9892718960cac4718c0b134222740cc8899086a27fc4b88c1f055622543278b090c2e341459987808557266c1558895113a0664471889913fe33a42118259077e06644718899086a27fc40789710ede268c1cd8767118a08d44618d290606125401a8231042a240c5b883f10b4601f42ca4423993a238c6058899197a268c6a28423186a119424d82d10e9d0cae44a889d112e193c0cc81f31136238c44c89ff086a203c3b7892713460cac3778b7d092a1b341e3891a8657225444b864f1136238c44e81f31132249c4d1899f033227fc21a880f02420f1c116832b065a06146c0859493471dbc1bc486f865e21ba427cbcf14262a4a29ac67d189914b644a88970c9e22740cc852d0a6a07cc44d88e30ede240c412889906f2168c366843513fe147c4b8884e933f22740cc8417086a21c6438889a9333046c39042df86020b7a30bc617154e2722154c2a9054d030e01b80c28c2f185c44d498b80ae030a427c301010a213c113822100ae27f230bc9c90c2e141c50e853511c62264296876f11261d2c1bc86cd0f5125fe55c8a3f0b5d25f61d98b3e92e71b543778899086a106e20d890f12b901c644e807105f225e24b8c017003e31620b1c16313d525a63b38a3b118e142232cc64b0cb222a2434c99110d1259634c8cfe8a7314e42324963912612945cc415782ae30d219bc89905822afa098c33702611b7644e84170f360c9436e495b88620c7c20e4959951e2a445718bda929b141c4cf46418a36190249ec51b0ed62f4249dc6d512fd16be5608ad48a2b1d6c28a85ae9263326c4de8928836302140d88d3519bd249612f86e2923708d45df803b1a510fb643586d9108902ee1f683f70175191644b866d0c89245e5f285628e17226436a870a8f871f0c4ac87c08f9b09643e649158ec22092489c937092a2aea2a9c8211af914be2978552920720943a686ed193523c635c882491df058c6aa454b912219d42a548eb8f0624c2474c3011132293c370874c91c31b8463548d3903a338a467c7550e99231e366825912ad1b6e36d889c85030a042ce48c593fe0efc2458d6f0b351d9632c87649107194c44148b3903a376a455c75b09e6227e64d882490f3326c3a348758dda2a2a438c8e3113121be44e8447082910ee21d8c80843f087c6d1446f87ae11ba2bdc57b112521563cd838917f1214e45b83df1b5a1c12276c8b704660a5226fc4df09d911be222846e90a311141f0846e909f046c6af4141853a050216fc899010a10d416f483d900e19643b0884b10851fee40b88010ff50aae5e782ab1b3d20ee3618adc9067227430981a09057227430a8204904b1d2c4a987488e6b1d7c39a48238d72202417248198cda118a408c73910c11dde1138d428ce721c433988190eed055e0ab8c36901f0a741518c588ffb20743e947ef823e33523f2c81b1b351f7e449812112491cae407872a8f9f1be445d47cd876e2dca3e3cb7110c2226a3ddcb210ff51ebe116827d047610a23d5c3c9076e1fea3d4c301007e296a3ccc3b707b20eba2bbc6eb05ed15c64de85708aab0edc2bb83ae89db155439484ec8ae718143cc85728f4322743ca85f28f2323ec0b8478d88622f9a1a8c6c306a11de6217867f045a1f541a6449f8d96127a3b9c119174d1c5e19787168ee3256c44b4767877e09642844753845635fa3a7c22d018d0506113827a8267224c01a81410266221239ac9c30e951cc600f802104b222dc11983d3118517ae09181210b891326220843d0862226437084c8896b12d42f885ea8e5f1f8c6d9472b8d720b92390c199139d034e44d84f510e6034a38ec71d0d960b9238ec9bd0ff51c6e52c800308c91276449815509391c5e1df825916e50a0e47d82828e1f2274217831f02191c165c0859a8e070f241db82e48dff01bc18288928df708bc31746dd90361fd2208c19b08211b6e43585f3127a20ea360cd8718811046208883a816b02d450e46bf8cd2191235dc6a310e626cc44a46b78436091c1a046b184be2aea34fc1ef0d3d011e023859482c7141c0b143cd887a0f32239caef08e6224a356cb4f11f2039a353cda711391a8e43a889a8283224c01a81408d2f26e45a588948ce310c4338889c89f7096427d40498122012444d41a3889e068a29ec779159602b433c8aa7154a23ac56642c39132226c36e82c28933126429e46958daa2ec2340c19916cd155e32785568cc7370c44b42f988b60be20b5c65302d5040e08188968b6f36d444b430584b216da0fcc30503f118be4f988988a9b180c2a64009904600221f1c81d07c5105644e899908290c3e187889680e70b040394075815201d2109c5b504250ca61948cf684c7198c6f541e38c5e078a018c263006113ce36d84f28c6f1bdc3d5446588ca30d230bcdc5180517ce64c889c8bb3) (ReplayFast.packedGroup 6 0x2f4c527803d064a0edc44a889b112e093428d8825191a312c0ad889302be2a9433c897f157228744a68049166622fc1098b3f17762f0c48c8c0b147e15844fc895b001623cc44788af1342307c6168a9d165a14b460981fb18aa12344dc8431018a08b411a8d11048a0174584877f095a23946488ca7156633a41d586c3130a2f3c4c08a1309c5158644a8b09137224321c9c89b112e0e1635c877485f310c405c42138c220ecc3c48af2824f284c6d740fd937221f2024ca3f1ab628fc59980490f1223245848b1100e326e4675404995e627a2022c4ad11c900f60ad88931822227444b859f12f21b2401e889d0b3e225c4bc86f714f6056c449868511360be434c856110d6211c42587b30f7212f443f8b230b3a17bc248403d82b6224c53d859f00520094011802b007a225c44e8979008a1bdc0248897113a25e40228613112e259c634889d0f3a2244109889b10d61bcc34c87190dfa18da024c75b1b39011644e86f711322f4c527851b18e100f644b851b14f6227431f85b502b6224c44b8b5d0c12259c44a859f12f21bdc30a819b00520094015856b113603845ef80dd00e200f421e81cf008a1e7434c804915a20e4c1c28753024d01c635a889d0dee22643438070808b2244022859b01fa0dda53dc89702b6194c4494a778f360682539cbc5179e2ddc5eb8c1312b230bc54e888d188631145088c211851297644b8525168d29660428b0c8157224405580448bf31b342fc48cf9786233a4dbc055136d191e19286468b7714442dd4a43978a27e2517c3b919f925163cc8d5917d215e203dc895128a01ea514c89302aa0efc5644a238f4e283449346df87ca25fc55343218b2a0c8408c86de839f073c67841ff83a207fa4b9cab912e528666d7895b141b2b8c5eb4a0b8a4a2eaa39fc3b7047608d45278d7888eb165439f8474940f1b2c5e64a0197da27b45af4905853a24124fdcb8704f11c2628084db0e1115f604a849a8ae31b2c2b88c9a86bb048c2be842f1a310d6e119835d06b631ca48bc45908b61854331414d83be0532476c1d113ce245a3e0c31d0d891cbe3e0872f16a90f961f28ad515ae23b44a649f7941630a24f9c6a3088e1f224f5c443088a2e1a4f4c9bb13b733ac3c088f9937223e2379c6f30be527466ac8a6d0f3126de02985e29357028c0e249a993861dd24d1c365051d267e5d4865314f50abe4688438854f0a9c1578562854f0a9c56241c78406076404681c68873111c0cc8438933725346ac48f9960e356230fc8950cd2187a1eac8a707ee26aa100c3d5040109561148254868b0d2447c834492fb34440778bbc92eb225458489b916222c9a067c0cf15aa2b5c4768db092e719ac5608ad712fe2a9c6d849718a0e356c4434677944619da0d1c45f03451df6335877c92b72fcc575495997e62bb2493cbf3152924765f88aec9237266c4ac491993362f72457c8af12b1233e4578bdc8fe72ca43f9478196521e0229ec53d15fd002e29e800a815b02b457f48bf815a2c0243ac0ad001511ce23989d08f3311cc4f5450788e62bf21f2c507135109ae2838a72819f033c4d440bb87ca02ea133c26704d519264b9889c8c8f09643cc43198cce1924323411182ba04420acc159063115862b0889c8c83190444b477392b62272363c1950ee51a0618f86808a27144c44b41938326227217cc45105f1106e20d889c86af00441ab46b391361dbc43a44118f361042253c6b3094d19de479897d0ced12e636384b88cd7033c53944b9897224621c1cb3312f6246c00588bf119e23cc57f8af3123a225c3358382923b28cc06787891805246e44b80ad0cf229cc55380cf146625d2482c229104d233e5848895001626e453b48bf80162c0447941938f2a064a437c3d10525205628d88aa901f182c3068930900b1104218883e8fff1e5465547a599361ffa27bc4f71a591e1e22283f6886f01bc21b47758ebe146c412474f923a224a23dc47b16e909ae45b826b01dd1ade1db8cd70f490b8611586b705c106a60d4885288bb161422e46ef8b4a0cc2371c199156d079612c81e50f311b06042843508970674225424f865a093a28fc22d0dc50b3e1678562811711a423084ee8027004c0068d630115030e28f81ef0236166c46c80c28c5b201440a45bd97d228ac19dc9e914f908fe0a589ce80b332346488b6314ca10cc02c8828808b22442cd88d9008a0382092c1f3024616f411f41118222049419d89dc85f3117c37982f88b8b224c11383bf0f0d1706020803f0b8914fe437889c895b287c3604493895a124a296cd77120a2fb224dc89d08620c7c0cc810c887310d421c44678daa34e221cc41b00020cbc210442397da2fbc57189fa882b02145e042df85be22621fac89906020fd21eec45b089a116444b8a4d18550f3e448876f0a950d5e00983568797067c6b18357844631ea1a8c769119d0cae091834486330cec29f42b9912e146c20442ab8a361dd2145c085087108fe2e0889281b71a8c435841481b318b40ea8894819b224c40585b880d3225c03480cd06a22262066c8971136249c4d18895112e01a4410889b019a03643668d7d0e76134a06cc3c7112e249c03488950c9e035c44e819903e610d44ff880f1235035e1818ce4819b22740cc892719ca2a7c0fe853312e61ba415c858508cd01a644a88970c9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163447d8c1f10ce159c44c8c09142221244bc87951292284c5dd8bcf193a2ae450e894d112a26e45848cbd191a2bcc59984bb12de28cc3378a0f1a5e30546148875111a19942818ab100b11bee44c875b06620ac437d81b88acf06643f7812111f622dc11681851b0231ea02ccc9d191a287450d8691192201645b18ca1164a32c43ed83310ace176432a4a678ac234ba4a2c893045a350444b851b12170fcc494477f887a242a1afca7d0efd0d561aa835f069123e650987a690431b5443047598d86208424b8758910f343c2ce44d19ab2221c4a2447188e213423f9cb2711f21fca500ca3313d21a145248a4717d2157c2bc499b91262a9451f899a8e9728046094239943e21d462a889b14222a645168b2d04710cf665682b1067a0f360e883cc8a6719a44b7876b0a363144305874b105a1ce467d85331631251650e89451ab11cde50e889114662324087469d983e226c55c8a1d145a00b461a8c3705ea232450d87370af21a72507c89513722c245798a1d0ac2345c4a2cb370f3225142358a7c919328ac2b2853890fb232443e4685941e01c4342888708e5296653e8798932f226411683b7049e0c9421e882516fa0c0c179833711e924f64cb87c68f9f24f444d44a7894e1f3a51bca3511c912c654c8c19143e12c2038c071141d1b763e386dc9433023446a44b1965a31542584a0f960e2c4444a8ceb1b7a27a236fc26b0dbd283601f8c6e8963140c5168cb519223284246c48d0961281e1518d089377146449d46db913a1bac3ca86da92b32ddc6978c131832287c62a8503153228b45968c911562328465b89589327140c65a8a65153228b45968c91119232844c9495b991a1ac45978a6918aa176426a895b1ab22fb44dd49fd9016050a30cccb5182618644cf46e9997a2992069c89b0dd2034a1bcc51106f127de3758b710e1d267e4d6899e93e31a44648499f8f72267a3acc9bd0fe9197e3ac865f18ed26ee68b89f71459256e646895a88673234219499d8662283a162c42f0589249621784a891ff304c1c0c99d195a32bc1c088e790ce2cb4614887518aa140c558899d0f9a32bc41487e30cf61c6c47f412b955a04ac2cd487d9096239a219c87d16c6299433d8433105120d66468c2910ea3154492850319222ac451687cd186e222439b867b056220d24acc7cd12b1267e33d8888933b219c6148b2d10ea25924c0c039054609ca38cc0cf14da1c6241ccaa91b5e20e24b2caa918aa2cea4adcc9112491ac654b8b2f165a1ac24acc88914ca19ea41cc7cd165e20a441c867a924b323443e8b6314ca19ec44484338866245e558848d121b0dcc64e48ff945a29946488b6291e7324443e48e7905232d4532881e8d2330fc34848e5946e32ca464c99d155d22fe4ce8ca6891b1234557487d891a329a43acc2f1889219e6168a9a90a321d4479400b801623ca425cce714cd20be6738a70903f339c56c47cd99d2299a3dccce914e119ee6748ad88a930c342da854888b3021c33d41a388b2068a3d9c9650b310d6e1ad88948efb378444e43eb8a32281a05dc3eb01751afe35f8896813f027c44c4209841221423bac32514ed0aa652c8898854f0aa415346c7922e225a324c6eb0c91145e18e87cc8a0f145c1cb41f988aa07e2275c4eb112d071e0e388948223067408844738a0e11ca0acc19d02b10c8e19186c68a0f0f9428345c78bea171a03cc07913f906de0cc8431036d1d4e06c871a8e331df456a46fd85b2043237cc895026a239a155c75b05551bde11689248de71e5435541f9877a07e22ffc45708aa316a0ebc1d7116d128e2ff860109451ad648e8a0d12b115965248565148d13ae30285b6804b13843ad80251875023e218808f08622d3a06ccb1f01b22c7215bc021003e0ada26ac01700320ada251c4a303190a9627584d505491ac662a8ce9103d1abe01f8301045a1ea447f8b9e8c6318c435746878df21d22342c9bb00e1108e2118c1283c301cc0f04437886e191a0edc60903b50226044859a8b1f163c43342e7818e0b9a31bcbed12b112b6361882e813f08b4217809e818f0f1c44c842f045a031c04f897c824f36ec09344759786113a228cd5b13750bc6178818c889f246450c439f845a1ac423a432d865a3382170c899045a10bc173421385c222620dec8c1069506e66a685f9018d056e44a8017182d018e0de81b901bd017602d806301c100f61db8bf8805702f405f8a24804b113c228899e8047056c449815f154a19e44bf88bf04262ae400588f316662cfc4478393177622bc44b86370cda28cc6d880491786246451184ad112a017401e83b7064a00a4012802300560e7c5e98ad304ea27c46048a1918221d6c44b851b0cda16d46798199086232346258a5518d6351418682a318262f7c44d8c1f0662166c6178a11152e30a45a78c43165a30fc64e8c55155223942468c91194a2d8c6508cb119b633a46db883105b6073a1cfc8970c6e19b42da803d064a0174679843100520094015839f0a362954635830d05262f7c133463782b6224c271cc69112d12b644b815b112619a4634405d82b6224c15c802b0726008c44c88970a362f4c527889b00ba2bcc289882480bb056c44988970ca6259c51988991136225c01583930046146c5e98a4f02b6224c412805d03f7295c48b8c9a80bb008c1c9802b1132) (ReplayFast.packedGroup 6 0x225433786c714ae0ddc1d1832704b2226c0c28a4f113d0616090843d073e2f4c0b3818486ef194c39a865112960ddc3af89c3092626a42b684e5094e1dec1f484e68747225c02c81bf0a36083419ec259112e194c535819b14ae1b1c31f88910f2a207464d889b104a0c0c5e983b7087a2edc25485c30b4a15642e78b650d462daa106c059037e225c28d8893089e1e6c19e8895090a0ee4090843d074608b41a0889b0dd61dd4419882b070a326c3a48303073e1d8c03e820c889f01640df889302422eda19ec8970c1e306a16dc6ef067906fe44c81bf1b9d0a6e44981210f2106fe16d829b131e22540df82b8883f194c28d89390c1622aa16dc1bf07da06fc15c82da87db0ae444a42db8536016460f8899113628446048a1d04d62bcc05686df07662ccc59f867713722bec5848b1119d6246c4d08a9713661a8c44e832519e610c420f83b7112e146c64e81bf147e28cc4488c8d157220743e38c4b17ee344c5e78b2d1a8a1fc40938c1305b62cbc61489a718aa28b42b08503192234bc5588ca116c6286c51b899e86bf327464689f907da32746468a1d13f22fb46098c29145a32446508b63133e32c44728caf146a1f8c3f0835f14350fb65f68cad0c3106fe14d8899112e06fc4c788950eb633cc28d83f30e9106fe14d889d00b20c944498a2f045e226c44c875b0daa18bc44b851b0a6220741f686690b1221cc23f85e917162d6c397859d099a13042278121113a10c40cc89b3037e3002227c6270c422a24267871313750fb6449829b113a016450983251136226436a8a111812287457986df16662bec55c8aa7129a280444b8a33086222545848a0f1372107c64e8c8d143a09ac05686df07662cfc33b891b1342307c54b8bc5089e2cbc4468c4b18aa140c558851b146622445fb87c71a8a34bc5e78c13143e286c34e8a3519222c145b1899e86ff1b843f888df171a18e214dc89905360d5644b8d1485b729245238be91456157c08486c5068a08a469b410997d23494084856f14f90a6e14d88911132226c3ad8576859f1a4c27f8d2685370ad402c82cf1132225c44d87ef1132224c44d875b0a3622046ce89ef112a220418e83d3077204843ca886b0f1e1e84402819b171e1af45a7835504820d3c1a981c50ac6074402588b705350b3e15a889311360dfc02c88970f2a20742988d25064a28bc1178241112a354428d843111321b643ad862f05b625bc3378667059d0b6e43588990db220c415e82db0a0a217410642cf90d61b641f688a5109a340c3eb82ce86ff0ad444988970f2a226444d886b1082184c30a86d910c628741358af3015a1b7c1d9885115f625d44478b0916222ffc508881d15722a9c4a68c09191a2ccc038891b13421d6c28d8b850d2a1e943a88bcf146636ec5078a73091a200c60f837e891b1da43b6851b10ee1964333863e86ff32746468af3143a1b7c57d826b015a0ecc4ba889316122c4455c8aa7129a01c45dd8475165e35146098c290cca140c5588bcf142622544dc8a0f1a5e286c3488c9119422d8c417848d111232b4657881f0fc20dfc3f189ad14fa17dc32a88e490c72124431405980b2225a41acc9d186a0bd45088b3910691b763cd834480b31b7402c889d134619a46a8822d103a2514441860d101e1c742cf8cab0792093c64249a38dba226c4acc8990a361d6c1f9882486c30d844d146dd912e1b74477c38511351b7602c889d086222540cc88ef183e28741358af3015a1b7c1d9885115f625d44478bbb115e302c4d0898f142632745848b111372226c65e8c8d18961b745e78b451b5e0e046098d4513351b7636186dc91df016444a8c1f113628444c78959143a09ac57980ad0dbe0ecc4288afb12ea223c5dd88af193a2c2458889b9197a323444b8b330ca62e146758967179e35145e18a33168a1ad45118c4b0d620e046568caf182a1f8c3f08d2f14fa23ba4c7c98f1139256655c8a1d154e2534449826b15e602b436f83b310a22bec4ba888f177622bc5848b1100b2226c65e8c8d193a2a1464e8ab9143a2a9c4a68893078e016444e826b15e602b436f83b310a22bec4ba888f177622bc5848b11112a10c444d8cbd191a25642b384d3183e07cc3cd8b33107601c45e78d4512ce2f0c5a286b51466288c5078d2f182a2a024acc89b15e6287436f8afb197a016413580ad076625d45dd8851111e22bc4498ab9154e253464e8b09162222544dc8c8d1812268462588e3146613444f684751422225c5998b85141e2562542c8991816134c4d08c1f0f362ccc41d80711a8a11d46098a8198960e0253bc5b5136d016615a8af3143a1b7c57d8b09162222544dc805913372ccc67547db9572266a268cab9143a224c553894d09a117e62fc827280b31f6c53b805894f71cdc51a4a77912e3044363861314e320dc536cc9b1251252644b87ff92f2304202cc89700b2224c3ff80590fb61fbc44d47ff8efe22623f7c8950d020c7c218889302420f1c356836f0fde1d6c3e3851b112a06643758d9d1a261c8c36686cb148a25e445288fa8fdf238c44847db912e226c25dc795105624a44198c9a80b3225c3ff889b10d61e54375889302422a9c5798a1d0dbe2bec13580ad076625d4428888f1236225428d883b129224a451d89b1100a2f3c6a286c91b76284c48e897911f2081442288a50332)) (q (ReplayFast.packedGroup 6 0x2ae46468a11153230644468c550a062ac41068c8d07262ccc5798a1d0dbe2bec0e48b09162222544dc8ceb1a8a08e444e843104ce048468c8c091826284c13580ad07662cfc5dd8bcf168a24740d28a1118320b3c54688af0f4e2a644468c9d189631542818ab10eb614ac1178cf30c5e225c28d874d078e066460f8c29145a32446508b630f7220a433d89ad19621bec4d28a61144e156c0438a02841b2a9c4a68a0f1a5e287c5168c9107561fc4109829b031a08340f986a30ab1099e1c98a13143a09ac57980ad0dbe0ecc5998b3f17762f3c5a28afb03922c245888895137233ac6a2891d0fb6345c6978c15067a0e4c5998af3143a1b7c57d81c916122c4444a89b919d635143ed8d171a5e305444b8893147e2a940d28a1304d602b41d98b3f17762f3c5a2891d146622441678a8d115e1e9c64e80590472227455c8c8d121e312c679851b0eb6138c3a48343076e09644498653113a0664218822d1a32048c3f687f1084e16e42f582cb0086106c11a86a304ce16944514343981229cc50f887518aa140c55882131922226c5088a2c867b32f444d83278726284c5dd8a1d04d62bcc16780ad0dbe0ecc5468b33167e22bc5a287a7047232746468c4b063b307c1c04213913a312c6468ca116c61ee4414867b135a32c44728cad12a217fc53741a5847222740e488950332224402c843107262264116831d02420f1c26985671a320f343cd840307f224a43668509034a35740e2807d068e084c63d431d87262ccc5798a1d0dbe2bec0e48b09162222544dc8ceb1a8a2f3c4498aa50fb6345c697889b0726284c50e826b15e602b436f83b316662cfc5dd8b45123a302c6098a1f10ea28fc5848895181626e451988910726284c5dd8a1d04d62bcc16780ad0dbe0ecc5468b33167e22bc5a287a7193a08e455c8c8d1896307c62a886702ae286c3a0850319222ac46508b630f7220a433d89ad14f62392109c8b71b0106962b181a50425072644d8239113a225c43981c911260c7444c84f30cd216246a7881d0d1e182c23b88aa863b048444b843109a634643cd89291a9e207426741c9912e19a4329896f0c7e182c0e441fd8eb207f444d42bd9456267211cc2391b9e016411c8511113225dc44984d30f36101c44d889705031dbc37581a194a2068211cc23911350276329809c847312b41c98bbb143a09ac57982cf015a1b7c1d98a8d14262f3c5498281063a224c3bf8c091342226436c8a3315722a9c6d883c702420af444b8059197a224457d8c8d1896344c28d875b0d9a1b2c36488cb12f22ccc15a863b167e283c50085b51a5e2ddc23a8c1504720ff4203840d02b60dbc089431991721b644e6867106321c54373431d912e146c32982bd09761b1c60889cb14e10c663d186390a3222d2140c2bd0726016444b879512521b3440e87ab136221ac375851b097632ac364880506a2101c206840b12f221142c68281109222e43ad876d063a0c9c18c87ba864f224c0908cfd09a622946818a53069208a40d6862f1a4a158c0438003064d0a064bc886b0f2a1bac402851b103a1eac44c822d0cfe134c68882f30246224c69284950216194c44183190b2616642e587d705010c9e384859c863b2254334848e859f02b442842bd9136016444b82bd0726225c16788990efe224c363865311220edc18e822d0f820f4c12c851b1822295c541819b087a0d3c1a985591186099c25442cf859e226a13ec3b704b208a414e827c859f0b3c02c8897057b000415e42cf8726016444b88990a360e84269833d11250af628d882b06fe20cc45a4285993a323409388fe85070484141420d96a62cdc2fb8909059d06fe646812717862cbc5eb8c550866140c6488ab1145a1f346148829182619ec5f68a6509aa36820abca1d145a00b446488a080cf140426d82ce80b306fc02c806702ae225c02c8067037e083415d4157931e22540ab822b8572224a106c897063a0f4c28d843d04b2134c1db86ad056a224c32d89770d8e30442718a571122326c0cd85b50316226c4df87470d52179c50c8a4480cf01640df806702ae224c1f6889711360e14033889d037e01644a782c1183e226c0cc89b9143a09ac57980ad0dbe0ecc5998b3f0cee2bec55c889702ae2a944a68893147e27a448d865318960c9464e843d191a2eec50982591a3208b449e8bc302322f3c6a289191446363435a802310ce15545968c0b0572259c6098b090ac228cc6148d2f10ea286c62a802d0a063244558835f16c6328439b88e5133d061664e8c8d0d6a219c3588b2d1069055e44e818480cf01640df88970a3610f40338325113621ac3758157030b0c9426941579126194c0ab86c714ae30441438831057a096468c83b70246172c688881d19363494412859d0606169449241578f3e1e7441b866280cf01640df88970a36055c4bb889300ce226c37587750ede2942033c4850772048444b866d087a0d0c31f8a09045607cc1dc81210336183c58a88cd112a019c2b14157943a09ac57980ad0dbe0ecc5998b3f0cee225c28d8c8d15f60834329863f0cd219bc3338895161226e45888ceb12361b1c52b83771776284c5e18919144606143ed8d1713f22fb435a889b150634bc60a86eb1896327440e8c9b116a1bcc1a889151816055c14284b0830b225c02c81bf0a360834329863f0cd2) (ReplayFast.packedGroup 6 0xf1c03881b91132302436a8a111b5e1bec60f86b08007284c5e78a1d04d62bcc1678bbb12f62a4c0568611167e2d143d3889513722c2403280591122014c5198c9d191a033c57d8b1119d62f0c6a28bd70d6a06845088a99165a000c0fe8be901ee21ec4968c1f0956256a0fec3310393307c0ab41b9878e0484218822d0a12159c1a080a703e207a40b3837b18d9000e6468a99165a2f3c0678afb162233ac5e18bd7193a000c515887b183e256a0d0cc0b183e0a120afc89d064a10dc32383291132057c5854197866e093c49b418595e6033c57d8a1d0b4e174c5c4811f13d233ac43d8b1114fa2c242c4881d10e62e2c36e8b6a82af2eec5e78dbb11f235145e1818481b3033c57d8a1d162233ac3c080d914b1029e2cd80a7176903760cd81990f1d01b60cd8c6680cb019444b8cbd1426016415a8895137228741358af3015a18445848a33179e3234167851b16662cfc447884f01ba01943ca806d020b1b3449440dd91323024370875b189e2fdc4d08d9d0d961b245dd8979168a319c6d78893154e033c57d8b1119d63514609889b078e048426488990dc2312c4488895040e014c64e8a11040a30640cc8c5500e21bec4c98d9680db226c21e822d112e146c032879500b20ad444a886b070a1bac0cb812103120f1c26981b9068210441e682db00da1e54082406d954e01b41868157034101b6032889710d61bac20883851666146c3ca8cbd00b2224415a8895040e32746468c1f014e15741ff883310560374036419780ca225c3ca8893020b1b1c04e892881bb22d460540a7916e166c10b84ca80db28741358af3015a18441678b3f111e213c5e7889513722c2451980cf15f62c446758dbb11f22eec5e18d450d6a219c4488c13185221d44468aa9109620a440f8a65196a140c33286891192286c43d8a6680cb0ad402c80650f2a225c082851b00da0c340c5889b0d9620cc415894080cb224c3ca805907b20edc12c8891056a2254103805300ca0e941d58771112e1b1c4e486ff0336027444c818b045a10f45db8cf9132a2b4407786c5024619f415188b718c201ec2d2858b0f7e1f0c3f487e1098501964498059056a225c032818b0d961b244a440659122014c44a8207076e0f640378899087a08b4053851b04b2265445b86c7011a020c04e80df00ca303c1f886f50e9101b644b851b020a04841ec8259112222541038053132a2b441518089011a037c06e851b00d9037644c86e11a261b2c364850b12f211044528bb280db04842b1808904220f3468f406b80d601b406e415786ae10c41e3830d11c2226c375889908f208b424a832d15760cdc2ca410584b2065a038ca63144e037a02dc8a707a2292a02cc239113a10c4038831f00b622540cc810d0f8e08e4038805b112a2274218831f0332043402c81050efe22646e7877f11321d6c090831f078e0dbc5b88895088e066444888970a3602546358749061a055a082c89312ee226c448839314262bcc50e86df15f609ac05683b300b625d45dd8bcf168a22544dc8b0916221f6c4f68d45123a224c51f8aa5059e2a3445787a7047201c444e8431063e06640868b711896111c35680591572225c28d8095116e2ccc68b8d2f182a041412c873102260c34635874d11320c0c11d4105997a307c08241578d9a044a02dc05b00e2055c3bf8899034b208444d41579126016c44b8669092e146c57b860b1022226a02dc89b00e2016c44b877f12b1016e44d83931126225c02c8239113a01c402d8157113a0cd444e822d0cd2146c441841f0c16183464d88250606203c38183370b3e0c820abc41f113104165198891191a219c6148b2d10ea31542198c91145a1d4c0ab405b886209641db845708aa225c28d82b90cd22f64449896f024214c40cd836d0506122c151803b02d2041402d824912c101c644d8239113a225c03881a5039207f45c2889883fb08b46a0883a839301c40d281fd112506960388393112e08e444e851b11361dac6f486c3132d01c61c98bbb143a09ac57982cf015a1b7c1d98a8d16662cfc4578897047222742188a1315f62ae46468bcf168a1e9c0d2866d0a1e25dc4498aa702420f1c4a681c9112a2c244dc8199162201c46a2891d041a22744bb8893024210c468c8870841b32f431f81f300d2340c47d85671462075444c8c09141e304c6978a73143e21d444d87e7191a287450884df0cca15e421988ad13e1069644d820d0726099c5098a1d04d62bcc05686df07662ccc59f8bbb179e2d1457d81c916122c4444a89b919d6351448e8a3315720b2c1c98a13177628741358af3059e02b436f83b3151a2ccc59f88af179e2d143d38afb03922c245888895137233ac6a2891d034a284454c8897041a207465e8267078e28cc64e8239113a2ae46468a3f053630246098c19111a307c61486650a0610cc28d86d5156232443e686911052286c33d8d2f14ca158465a89a717d21bea165caa7129a283c6978c15197a0c9a14dc3c702420664218822d0ace0f3431281670d9a08d452d88b704270b5c0e7420d91360e4c5998af3143a1b7c57d81c916122c4444a89b919d6351411c889d0862099c0908d191812304c02c88970a3606943ad890f19e61d242958229045e312c29883c7142609ac05683b3167e2eec5e78b45123a06645198891059e2a3445787a7193a))) (q (q (ReplayFast.packedGroup 6 0x20c39988951256074403688d511360264607857681bf143c3bf8893087a1ccc44a80df063e03ce44d876f0dd6294410240df93ce0f7c356859b113608cc12a852319ba150c06f820481cf13b42cd40939132000c02c8093112e1dfc4498653045a2274448843d0a36308c073801d003e18f415c819b112a04d403d40e79122227428d889b0dd6194c31e82b90336294418682d504660d6c073859a8127016400180f3112e226409f88990efe224c329851b1a3e224444d831f087a1ab411683df01260ae444a8adf088e27dc04684790d15024e44882d50466166c04a809305722b7a09fc77f1126146c18f89850213102444a40ff863e226421e86ad045a023c45b859b04660a5449b8265066d03d64f383690b3503ce44c80031122016444b877f112606043638653063e146c15c8c11013a347c44a8ba1106e00f447640df8de225e2001c0031b9e225c06f80f300062264269889b0f362274288828081972bcc55283e515f6224c239887b0195037e0018dcf00b203cc0c481210862284c0018c9d179e323450e826b15e602b444c8c0b1a3232f459980f51136307c06f8aa707ca2bec1d98677167e2a4c4d08c4b01362eec5a28daf0702304c6a289e919ea251407bc06912cd03d600180f31132225c28783c7045a093c44d85bb0dd61dbc24a83371a36362a079c89301bf000c44b80d98ca6259a035cc1f11363234232806a819733ac5ca8af313d233ac062c6970945029e0e6826081371dbc1bc40038006226a032caf31466033c57d8b111122287406c8ceb0f0200142a88a2b0f31000e032889d086228cc4488c9d179e01646468a1d04d62bcc0568c4b00060c3460f8a13112e146c45c8899181608b459980c500ca227444b8003061a146c45c8899045a029c36682590135029e44b8b3300b2019444e8003061a146c45c8899045a302c5098891183e0c2c6258431146632745e78c8d143a09ac57982cf015a0e1415c8bbb09c62254584861112f616d44dc8b3f15262d144d08daf014e32f41c08c131a8a33ac5888afb019e1c645528a49148e0f1c2b380cb01fe07c40b38de313f503164498aa7024206241e38d41019e14ac1a0838515f60ecc33b8cbd17762cfc5498b45134236bc1c08c131a8a06144f4887b17d228ac40e8d250675029e1c2889d0a3622e444c822d08620c9468c89971626048c3f685d50b71026e41282e506060f240cb406b965e0cc44b2400380ca227444b851b00061b3412c88250eb60c0c44c822d066e24dc127842880072ccc02c8065113a225c509851b189610c4448805314662f3c50e826b15e60b3c0568003070a2eec4bd8a9300d60164032889d112e000c28d84311122014c32982b91a3e138c44a85b5014e1564046831501be03d4079809b062227ac4378932814f284c5e78a1d04d62bcc1678b33112e0164032889d070a2eec4bd8a93015a0ae43088b3f168a1e9c44a89b909c62c2428d8c4b1466224464e8c8d018a01bc36a8a11197a307c54b8b2d02122a941e380a7103a0a6a053cc090df620e2035c893154e04840c480cf15f60ecc59f8b450f4e029c5f4887b13d22f0c6a286b501ee1b540358d13112a066403840a795e628cc55380cf15f6224c1e3889d070a2ccc509851b189622440298c9d191a029c44c8c090daa28446d786fb15322cb4554806b112a2c244dc8207162233ac6a28c13183231542818cb50f7220a433d8a65197a0f645148ad1011101ae36a8d130d96146c3ad872311260d5c21884f311562a2459e85710b4607cc31d8ab50b6a00d41e5859500d61262053c893078e0484218822d0a12134c1a080a707f210140a5813f142e07145ec4109979e09ac1678bbb12f62a4c3d380cf02122bec5b0891c8213323454c8b2d019e2bec5888ceb1a8a32741c08b2f182a315469785031a2e2ac415e8798818b284c5e78a1d04d62bcc1678bbb12f62a4c0568611167e2d143d3889513722c24032889d086228cc4488c9d00b2323444c8c0b045a36bc0848325018a17f2084ccbd183e0e046098d4519d62c4457d80cf0e322a945248a4702420f1c6a0881d1362199c2af8569068218b4406858f0211031606288b680072ccc02c8065113a225c509851b189610c45198bcf143a09ac57982cf015a0e145dd897b1526000c4498aa7024206241e380cf15f60ecc59f8b450f4e055c5f4887b13d22f0c6a286b501ee1b54689807103320f2c44a8153006a13cc0b58b3c82af000c4498aa7112e0164032889d070a2ccc625815f142210dc65e8c1f14262f3c50e826b15e60b3c5dd897b152602b451980cf07662cfc5a287a715f60f1c02c8189024201944488c9d191a2a5c59681571456142443d8c0913d206fa0abca1d04d62bcc0568a33019e0ecc59f8a13179e0b3c5dd897b15260164032889d0862029c198818502ad057e5098bcf143a09ac57982cf1666225c02c8065113a0e145dd897b152602b45198003154e033c1d98b3f11260f1c0908c4b086222642848d19014e0cc465e8185039101c6448805300e223ec10381f3159e225207bc89d086232746468899181634646098cbd0639000e5098bcf143a09ac57982cf1666225c02c8065113a0e145dd897b1526146c62584311122014c64e8c8d015a194c15c84e31a3e225430885b504122cfc5a287a702be32f40018aa50242) (ReplayFast.packedGroup 6 0x248439384af0cb218fa0c3c89711361b6c0c388930b6e181430383290a36326c217822d0c9e24c40cb84e28653225c44c82ab094a24c2173cca31261061e44b85b70c0a181c0c383c711361b6c44b851b193620943ad8899085e08b4196881d12621cec2cf88d105cd0c9e44c8abb11a222641168d43013e22da0c3c783112e16dc302860714d900ee151803b030d0c8e44c87250d05052e0a5847b0bc90b9e41281670eb6293c173432191620ad2071c51901c5026e3b7851105822dc4468809b122503d607a889086371b3438142f18f0620742c2896d0f5a1f12080c10110f5016e17f82fb092a27ac02d40679a4a019c2ce42cb949e2aea0afca4f1205035e5848895143a354c0388c2918aa22c415a82cb145a34bc61a8c3705ea232417840c791c6302c62580c702be0ad2063c8e30a22035c3e387e505c21e6c3c180c685e30bc444542b5856a0c6a18eca4308450c6e646826086333154130420d841a2cac11942b199622434472426191e6245c11c826110510a6e158829a84d31f642cb42618cf609841348373193a2d62188ca21123e1a92157c333055d04ae375878b0ff604aa181cc0b1aa5061642f818483fb312c62a82b5145a30a40fe82bd1a5d0b964498b650a42167216dccb104cd0b5628888cf08ea18dc6058b5f0eb633945e742cb98aa011415a42bd90121ae43fb42b59af62ac411c88290cf61cf413041a195e60684065429b84c219ea142c533112d0a0e17f81f108750a0665b882e84fb32dc3dc4269996e1ba2133ccb71359099665a87b884c332d4374425599263282124cc91147108e665e87cc846f1e9c4334233924e219a108c9a110cd08364938a988413356c21f41fd97da30520d0c1a10d09072613e8bc68133006404c41c5939e334a0c7c27d031d06fe2048896837321ac35d41b3897622720b1c9d102c502ee1f780ba8353203432f41a181be25c20cbc893072e12942ee85d10b9a048c312412b8f16146c41e897906a204ac0c5c84710ca21120c2c761100e210a0c1cae50e2d05463b786750a2213d44128941096e14bc28640d1838e0daa023c895088e1be456f83df024e04c40a8868b01a2011a0c0c22d078e3534488416b8d921b2c334851b18c5059e3af88f081f303e41e188a682cb077410e811b0365057e697804482af1284259849e82a7224c32985b3097a17ea0a7c8871131052e2418536827f2ea464b412b8cb234ca094c89d108e219441f4127825a06a207fc80101fd04260b38165036903fe40b87a481eb12dc2a540e3894a197206fc7190dbd01ae094806a813b2264350809c818b16d4071409d90b61c1a049c4250886106a047c8970cd21902038cd9710e901ae08d814e80bf2a2430f405991221dbc2a7404d972a0312001c003009a227402c88971126226c0908431070a1dac28d86c3170a22644cb822d1036189202cc003009a016415c88951136126c5b8886080b3000c0d282b91896013444e843100062264605822d0d86206c44b87031666016428d889d0f9e226c3b5899680b332f439589c10fea1cec5dd8d4101de3444552889b102212e450e826b15e602b430882cf167e223c45789a1183e226c5848c9d009a3234032847510ce239c5968c13112a26e45848af307ca2bec5888ceb17862244519852d13f2345c3cc8be9145601aa026c003005b12b444d4003805a373c001805f113a10c418f86ad005a0164448808f14fe0f1c090889711360f7c038875b0daa146c689874d11961b34525809304d201342c884f303e62cf2047c00300be227418f8059005a224421886ad112601c644b865311361d6c36a851b1a260ae468f88cb0d9a225456f808d10a5017e02c805f000600b46e788970a36313c36686cb0d9225e4370875b13060c3404983c70242226c18c8205063e023c6a8807081330074010812a8127005c00c885280bf224c0168354809b225409a83df08620c7c0cc844701ea07445318c64805b000c02f8a1d04d62bcc05688990efe2a941f283b315f6224c04984d50bb2302c5e78c8d1896013444b8b330cee2cfc15c84e31526225458489a11136307c4dc898f16220e141d58ceb1a8a32f40938c1310ce30a4596887518aa10cc648802d143634bc68b856119ea28ac3368a330f31013602f889d000601641ef8093009a0a8c04c88990efe224c00c8017112e194c28d8d1f0572138c44a85b509360c8c6e482c10cda24dc023889101a2214a023c937008d017e00188990efe224c44b86c7013a017c505889a80bf2f3c6058a1d04d62bcc056800311321dfc55283e507662ccc59f8afb00b2024c449805f05722c245888895137233ac09384d50cee2a4c4d086c7112e027460884e31896176400c801706e632344488a331456062c4df887b183e214c45d856110ce09641d68d451a5e2cb46098a1f143621d4344802d192222fc2f0887d106e1fd202fc059000622643bf889301260a8c116804d07be225c15c86530a36225431f86c714ae04d42da809d0306017c2f085df0a0e1a1c31c831b0fe9026611b82570529024e04c889d0006024c28880df112e03fc2be898e81ff22643bf88930a22042206fc0930a22000c44c843d0132227418f86ad00b20f7c4f38ba30b36046411980ff19ba226c02a8053079e225204cc093112e143c00188990efe224c21e805901be)) (q (ReplayFast.packedGroup 6 0x71c3c941db84ca072e16d81ca820f0c941db86f70cfe041c46840938126225c44a86030b6d0346030893501a20d2a0a4c89b02910766326857303b103766148a2d11e6245c50d8a35049209f406e88288047008c4f041d99a3e34fc55e41cb8cf620a2049c0930367226c44b81498daa016a09ec8f505d9024e44c86af1b6e2274049889711320c04449864d103a04bc0b185730c7a08b421782e1013e181c095871d19360f2439d897c8127024c44d412f912e13f40ed409381262974448409391320964097889305da088401f8399112e0c040d9889d03f2122c039803103c22b9455e8093027a115c506820303da17141d3808d03b202dc04781ca827b088444e889300622af4049807313ca2b94150829f03f200fc12c8149192a0f5c4c382d305b204f2097c8990d5e225c326896711320c0412c81b3113a2244039822d076e027c27d8bb9025d076e459844d08b6149c2a041b3913218240ed86eb045a0edc3ba81e705e504f609e81ed0b89061e1e08de6830b19b425a831109ed031e5168d59018d024e049889c82d71b5415941638a52149c4ef82e682bf00fc1e38905045217e20a5cc3913be2fda098c2cd0df904be21784a90a3e2302095cb9306362602093cc29191a084443a8b2d063104160758104821b30a460488991896084443a8b2d18aa0c842818a2d156230d461b82f504721d0c14d8828820b00e41518c7482031cc452240fb9a7a36c207cc00704b2169426e88b70e7d03ce330818481c71b5c44d40dd8cf60ac413340d78eb6038a04dc78302d629e2035ca8908e2166202dc5131a25011e39e8c8c801714f4005403b88a2276a003c8970a36001c0c380030f06242a016c2b709aa1542003c187000627f444d889501ae026c1038127030e000c3c18893000e22740cc8435005a014c01d804700d6046c4ff855d103a09b405381f1088a03ca023c18701ae049c04d8893000e227444a8199086a07fc01680471136225c1c2851b0006016c36a8953025e0c9c178815e80b7307c0c380d7024e026c4498007113a22540cc843503fe00b40238c9d116e26e450e826b15e602b43088b09154e0f942628b27179e226c44b838517762d146258a13059e223c427851b0312000c3c18b3319d62d7c31b8233046e31543a0822d02420f1c6a182791a9a0bfc52784950086119417b81c5149607f451981d307a20f840808560808f22540cc8335008d00b60c380030f061f92003c89b112e06cc0c38003112e20f428d809b01ae224c0168053112a226c37580dd10d6081c0938783086a059c1a880070077061c00187830209001e07c8443088a0ff4141803b000e046c40e80a701e5001e0c3889511360374093843503fe22dc2cd8777112a111422184471136049c06b818700061e0c24a805b0eda069c003881d0a6903e6449802d030e225444d86eb01ba049c21a81ff01ae026c103855d116e225c28d816700061e0c07c889501ae026c103818711361bac06e855d116e146c435812700061e0c17f82fb149e12546ce8a4b034e214c40e83d107c219f43df83f7169103e66a182270b3628ec28440f3821a27ac33e869b052e0f444da403b80a600ec07d80f90a11031e3a58c288137224404d889d0a22225c079409b830e000c4fe818700061e0c448889b057a2eec44a89b9143a09ac57980ad0c222c2451887e701be1314593814b02c627b446782cf111e22bc5098c4b11c60b5460582b500e2315404d88b1183e08da04dc89b1122224c09588950332049c06b80c7193a04c404d870e818f2ccc095889b1122238c6058893030e2bcc5848a1d14621f9c06f84c5112a26e40a5816313da000c3c182bd1776345c18e80c6856b354c5af883b179d04ae0c380031122225c44d876f0dd619cc41685230d9204aa119cb2f00e22844181410f821e286c2ec86010a7228d2086c895033204320c0c37b170d049e09381870006208a093c899030e000c09385a91135049e44c88970466284c6048187112a26e450e826b15e602b43088b09030213145938bbb179e2d146d78c1f1136284459782cf151a22bc108851b0eb60cb446580d70006312c391882518aa1b3436588b11b26049c64e82b5145a30a46a98b5f1335049e44a8199088e049a190cc5506410cb644c83299122373a119cb851135052e0c38003143a052c67a4181830e000c50e83e5029727f4553410d8aba01ac3ea89f281af061c0018cbb112e035c07bc1b31135035e1948187112a26e450e826b15e602b43088b090dbe131459382cf111e2eec45788971426207455c80030f06146c4fe855312521b2c36481430ff62a9c5e78807168a043444d8009189604ac07b8a3309a227b45af863701ae061c001889513fa0ca4449881d118e066421a81ff0301035e64e87fd183e08cc3db87b505e2326c39c83510296302c59980d681ef225c0c380030f0624a436486cb13fa224c086889b001204ac07b410d830e225444b80030aa60664194843513fa224c0ff881d118e1e0c51d850912521b24365851b112219b41968021000a0a745df8a4f11360acc2bb805908c62dc4376859d0e021ff402a810d06b2039a196c50903320cb20a5c75b09b21c3439384af121219640a540098eda0022196c96703e634a2194c8991136061c44b80030f06146c36a81430ff6201c45c83510eda) (ReplayFast.packedGroup 6 0x58c3b788e908621b8c0c7408d811a0c940508a2f03b1028644d8897011a0ed40b180010dd6044c28d8947061a041c2188003033221ac0ac821901423074156817d023203940e681d3054e0ec40fa8183085905f63758057044a2fdc44c41598006058c44d81e1045e058c44d8897011a0ed4375851b128e1dac186843100061b8c00b801b009603ac60e80ab047a02a40be8595023207e404680030862058c07281bb02b207620fcc5490c7618fc418898d184d0786046811310d60c9405080d103b304dc4494183815e06b2050c4310dc6066444b851b03b202e42cd8563112607cc45285a50a8a18fc41b88a30e9d0236218800302c61b8c44b81991136146c12c83b7120a23640fc830d0ede028404688b70b36209c60e8223015e02cc5f380568143225c0018023076e146c12c83bb0862058c3718199031e07246808c070142039444981eb03c210044f5818300ed07e644b80030a36226c21881630dc61bac0cc88e9031e301c05080c594a22292046c08d180e02840f980b3018a18fa0c1c223104d044e089889908721bd444d889703061dbc2928a511429060e0c1889083c3225c32985588307058c089889908720b040bf88970332060c21a85471126078408e86f5088e309432982870ab222dc12c83010475060e0898899087205fc00082c10006060c04e41e18226226421c817f00020b040c1822a8227225c28d81e11126111c0cc825902250406186825903320474080876b1135044e44b84e912ee194c64388e11122156418687310225078644b81f902c60ccc0f08891006207f40bf80130b2907f6000868083f3226c00181ed8a36313c36b86cb1b25078644b88810a4a26bc5518a5082c7058c012414d885605320cac1e11121028e44c830104b20c941db822d1a22281c05182dc81cb065407241e78be217b427741e181d630ca0ecc56303de266462b41d783fe23120e5c78314f1071e1de8d46835704840d541bf83de0554502853a8367005c00e801f18ad016628d8003039601620d4c89911a20b7a0b3c6a30c91055e39d8b56829f086c15441498dd622720a3c5a51b96124205bc19b033202da016c4751b5e00b44f641459426354a097c891112a13d42248b82825b092c449857b10fe24242ba88d71ae21662026c4510099035e06b811f0689047644a84470259045e44989c90b6503e600387ed103a000c44d800701f211b43e9871705c903e600187d1113616740e38693088e234c44a40f3828e273a077cbbb14260e0c549404d95e62c9c02687f2802710c400940d7828a08fa001c025000503462988241145d02de35f8894813f0094001809d912e224c22e80978d8e22ca047c46908d6053a02cc059038d020601288950332000c44d87d10b3a36443e289f319950096012889680cf140c04040258a36193c04b80251136023c28d864f004a18fc333851309d6207444d800900ce1e0c07980ff0f4a1cb441287550d1a24bc2c78630811f059c0d98007064a023a04bc02509ba16940d9800704b2226c44c87290eb61b5415589d50c5e27640218441045e1b4c19286b6811f06cc00383b7045a10bc07780f880cf1bb41524025804a22640a44025800e00941df851b0366096444d809d121e16dc30286071352144c4128a4f0eb6027c28d80070366027444d8513104a2454004864f0c7e199c3aa85b70c0e18144d48025149e2074047889508ae11543c1868d01fe019c454858f088e16b404b859f055d025e2da85b70c0e18140cd88950a36001c12c889b18ba1ecc34c822f0f96350c2c58baf012e075a04fc67f023a045c193409d804a001c1df851b0c9e06cc12c889b0a9a22545f18513013a146c327863f0cce001c5f1854d112a06cc6a8853f0b6e181c28984eb113600243c180ff00ce209204ec325045a36241c282cb1049019e40e878311361f4c07987550d1a163c3e481c70d32055c62e40258a36193c44d8893013a001c0d98067121e115c22a88930a36193c12c889b06ba0e3463381bf09c613ac1c2819b112a16d405b8025104a24545278755103a00244bb812f0cce224433f8925045a10bc5e987af013e023427d84270b860a7c1fd837112461fac5b280d10fba1f1204ec89909c21d6c36a831301ae31ac690876d0ed216dc62e863f064627d42638b650b3a187442d861b0b0609a2033c8930a36226c04e81b30a36193c2a688951a3e224c003835d0b96207412c889b17c604bc289853f0e060c9411688251a22036c52780670fd6109a04ec89909c21d6c36a80d70352207400484e30a261504333893b0f2e1da4355809c80b3226c448866d00b1072e44d88910a1e20620e3c5bf113506ce36d889a832f224c0f7803f15d1058e44d8897070a016a083c20b08dd024e22b83d71bbd02061328b590395016e44b80930102016c04788948103227430486f50f1e226a02dc05b0d5e020205bc8970d961b246c2854080b7226c449889700b619342b9809302c60c3c31e86071262326c0408907045a065a040c1b31131016e44b809301021b9402d4081876e0c9412c8893112e1e24326881d012622641808907045a0d741268a070dee13ec2e081d911a2297409785cd10b21fac4488d19020e24942f880b70b4a020403382dd0d4626aa083c3b704b20c7c2238301057e241c11d81071a2212a455e851706da)))) (q (q (q (ReplayFast.packedGroup 6 0xfc6a182730d9a096c1e1885511a2018c17440bb804e00ac1808085086a066440e80bb004e00ac1808163010a10d436686b9028235bc019827104a2274c3cd806305d223440428199017e1e3205dc0bb005610d4123824105d2031a05dc0bb018f2dc468940bb818e02ec1ca839b01fd031e40e80c7044e0382075c79b0f0603b2031c085086a066417582ef059203fc0758315051224fa013c02b0602058c04284350332018c5b882bf0582226c11382dd0486150c013830d08f21d1c4a3827b006616542d18c9b0e3e12244528900804f00ac1808163010a10d411382dd042a091c121806305820afc013802b0602021421a822705ba091c121806305820afc08386cd0d7209ec6b780c700660f242ca812993621e6c0a180ec820f20740158301010a10d411382dd042a091c121806311360b0415f8b7d0ede041c448881d0056058c21a81990176151c11e8387112601440e581bc820f031c070402785220a6436680270b2a112c449881d1a5603841c781bc81db04641a240e18ff2255c39d8d72818f0e1c1ce8d6e8177055c3fc40a980561b0c3b58adb17f62df444c8a4f086a021403140a18862007c0108891061a069c5ea8217042a0d1408c805701c203b422180ba810700ac0b1856311220664218806d156e03940f981f503d6166c31f85590b6a070405980a90162015c01589eb126e0054569807f99e62fda03cca1b146a0002036c19905f100ae02d889303c206c444a806d01ee31f4050881d026e22640158ac7036e326c415889a80570964001824d06020724015405b81ee016c35c88bb00f1016e02d80798292226a02dc05b018e020c02d807903de031c03f8c7d032622540e881ab088217cc44d40839132020c44d8c7d032608142f98895033611040e88d5c818f031c0508898818f226c102889b0292066c0b180c7020e13e40ac8c9b112a1db43b48825149e31f42f98a7508820e1412c8203012e07cc001863f02523652016caf30cf202b4308889b1422307c625889513722c2407d805d0b5e01346ac81d9098a2d140168b2e83af149431f419f8eba05aa0cbc1f30c89030e01f81ef1132005404283010d82262a03ec893032e28ba03ac19f00ea02a403e843500c6030a023ca111135000612a81db0002011c4728266825b22644b1812c82bf0a740af41a98c46000a00ac011002a06a2000c00103ae0a0203bc05700ed080e02d88c483fb1cfc00341bf837e224a035ca4d00d50296052889881af035c001408f88c2023a011c0230005026e04d800283f7106463e41f99a8231f20e3c455038d024e105809280cb201c3b24025804a01920f6c259000d038e071800283c330f444e404d95e601320d0cab9134e0682000c0011051016e02d80248003207c000867a8143028444e40678002019a06ec00101b9076e00081da824f0004093410d80020432098c00102610766000832083af000413e41d3800209820e6c001131d06ee000877c836f117444e41b1991222720d1c0010a7d01a600080688317000420d4137826e22720bfc0010ee505f600086a682c30004585415994a222720a7c0011585044e000896a8217000420e41078c2a227207fc001082d03ae000895c818f184c44e40c592e628cc057c61712cd02ae5728b78814300046ea409f920a28f203cc89b0b52000a03bc59500ee01e2046c8910ede13c452f889680bb19e42d784c51896226c60f8a1101f6031a01ecbc110d9000644b803d011a0004003805d07ea1bd445d403d811a058c000800700ba226421883f5060205fc207841308020b0444d869f1416224c448826f01ae00f42ca8653126e2e5c45b851b0ab100f6000816300ba226400383f5082608b4046869f112609bc127803d106e3042046c05d1132000400386b90d9a1ea444986c90d961ffa02ec8970a36017404681fa813b0c343a6408d80021e54494405d811a225c28d80010f2a373c0b18431000e224c0f78121007e0f1c3ef8169121624a444a86cd03321b8c5bd8721120a05845a6859b015e23a4186805c811b225c28d84d680c7053c1714001912e0aec44b808d11360284031809f0226225c031889b10d602343c287fd00b220f428d86eb06a2207465d800902c610d412c819900020a0c0ff809d0002058c03182830226225c44d886b011a1e143fe80590a361bac1a8881d001210d40cc8a4f092a0bec4128d9d0e461b2c08389790cae062c31e88a50346341c32c8c9b1b3216ac22c8d6c813b23140f981e9114a272c31f861501fe16d4333886901262644454869911d616b44bc85d7170e0fac1cc409786020272031c8971136018c3158a0a80c7226c375886b02c6225c28d8199011a1e14000889102b210d4031830d06160c242b584790e9a293c1dd80ab0189018e448815900e6058c21a819900c6025c36081ef0a8e34a40188a4111a20ce410f40ab83620a2c0e68aa118f200e41138562813b07bc0eb4097811a0272031c001112e058c0ac889100e6021421a8199011a005c00c801b009603ac05589e500c6005c00d8019015622440b1815900e610d40cc808d02fe23442a385a3012d018e21080630a8a357408580979126025a0acc08d112e226c050c89903d902360468891112e19b4050801f002e000c28d807f0c7e07cc3298c8b036d028604688911136000c44b851b076a) (ReplayFast.packedGroup 6 0x225c003832502fa2dc4218810b03de00cc449814b014100a644c8015176e08b4688811904fe09b40dd898700520eba050c003000e096405880b30a3a0edc0f581f504ee27ac5ec88948067000c01980a1002900ce0018897000e0c941db81ef014222641fa8301176e08b41608123023200cc2ca40a18006001c1db832503e602fc0608967014208a4362824504b209fa050c163000e0c9421880d70006225c28d875b03de224c27182b9112a33cc04e8c1d0b6a07042cd403384be00cc4af8274804f009c44d40019562000203ccab100f1027e111825d013e01bc44b409f912612740aa83bf03de00fc08d8885112e2bc40b584671122014c02d8da91999024621a8414811722dc525889a8073224c0f7811b01e605a2013ca111b49001e02083291136309444b804100722254003801b004d017e3c187b10f89015e1b0817e809719a42f44039912e19a41ee8589103a0104003871d0792226c43986d500721b2c020889b0daa2e3201cc9bd1262203c3fa890b08be2cc43218745024a022c2f48b35097e2eb200dc01b0d9a250a00dc02b08622b6c5e786d517ee03bc5dd804b020a0a8c0b180390036006400b8ad3149e0bf4183819f104a1d3439188cb14661b2c14b8a45052619f4129805f01220edc1eb8279188e088c44a80c900ad024640e8c9d149e209418080910f0626c43db87b50f5a1c2c38887c8812313541808c09179e2ccc0b18af30cd602b407880b501be0ecc59f8b451b5e10c464680910242032c5af8c1f015102460b180a10332027a02fcc1d032a225404888730b12017a054cd5302190286059818281071b3401c86b905462b4a002c0050105016e00f80170a3603a402d81630186238c0418943013f0fcc44a408d9126046c0b9406184762f4c0308245021100de0f7819901a2048421880b919e6340c6808171006e052c0ba8191029901d66058c1f042101ae44a8b0901f9018e262899a8083225c1c9800711360fd45b88899060208b4020876f0a4a2df403186cd112a2e4c013404180822ccc046806b072601d46258163000e307c44d8bbb07060fd45098899045a0c04552867915e602b46058a33019e0ecc59f88af013e0104115409f912a2c244dc84c519d611d43e38bcf16be354c6148127145a04ac232408d80ea001c44c80411126058c21e86e307d901d607b889680d701044fe889280c7236c3b781030c1621e2020c897008223ba023c8990d82234403a8594808322643578006804f009c0028083005b226c3b788b8804f0014041802b02c6158c0cc88991a6a07da002c0050152226a002c0271132226c36a80bb0d720384063806301761ae4482881d07921c74013889911361b540af8229005a0a74002802b02c602342a1872900d6067c0fb827b0082027c10b8046813f08a400f84310042066445e833f017a06b2046c30d1136320c035c8910eb6232a016c0c701761ae414e86c90d96018c0138c0911322f3c00f8021005602343518447193a027c01684cb0cfa083c10b8231104e0f2440e8a3b0e3a10c42d086b301d6224409d859502f62782023c9fd14762d943cd85c908620caa016c04701de307c6f6889b0daa2eec15b80050056058c55c8a3f103a24140af83c9154a25b401686690b0211fc035859c813f009c44c80bb01c9023606380bb0d720a743658063004e302444c8bcf003e008404680271132226c36a80c701761ae414e80630056066440e809f11fa083c14682170462209c1e4825113621c743cd878303f6168421883c5022603ac18b82c30b2a0b1c5cb83e7149e067c1f180a10e99027e40e8c1f1136031c05d86b9053a2eec03180271132011c6048bcf056e0014015816313722bcc14b84cb00aa2ae429e80ed01fe041c06a8a3312e60ecc04f8669161213145938b451b5e2cbc5848a3f008e03bc60f8ded1896315445889fd11361b545dd82b702c62bcc646815f03a62a9402e409f8d720a7414b889b0996015451f8ab91132011c6048bcf01de307c6f686d517760adc01581630bc62c6c0af809f154a1ef464e802c820f02ec35c829d00c6132c5e78027018e0a5c0768a3f1572015440e8899008e30240778c1f1bda226c36a8bbb056e00ac0b181991636057c04f8aa5005a32743de8a770385023614c870515a2083c64e8827020e0a744138055008e03bc60f8ded17760adc015816302520a74413805300aa226c51d808d137904a655c8b1b147628fc0fc8aa50059041e44981f9147503fe448866d138a1dbc4eb8b6481db2264072c6b911361b54070c15f112503261fb80e4818f009c44c8cf301761ae414e8063018e03240138899061a31aa064c299041e0edc41340c78d720e1c48240bb804e22646248cf280c7009c44c86cd1a2633ca013c02b02c610d40428301004e02ec0318217048e090412282e916e20b045fb80c7112603243668259126e27f407040c980562dc45fb889b0282278c461829500660324448805511a2168c64d84f114bd018e01380210602007c03f818f0056058c0108301004e01fc113889b018e224c00f8063005610d4366825b04ae03243b7889100e616540758ced0fee0f240de4063828235bc01983c900c600ac1808435010a089c10a82e911a204a2031c8bd00c61e6c51d4063844e058c0c3806281c31c0c12740c7844e0a7404284350d82)) (q (ReplayFast.packedGroup 6 0x10d400383bf1aa209641928911069a1de400a87c503fa16142438c9a80730c94116823b002a0d32018c163113210d40ff839300061e0c40e8969000e09646948203044e0bec17f8325024235ac0538030806f224c44b851b1aa2226c00480030f062074003825902c618ec31f81f30c9600dc43985890c1620541f989b71132209421a8a4f0d1a071c1ed88d316da19f434d828f0616059201bc8970a3618fc0f988931aa2000c3c1881d000e0e4c12c8163112a024c218832502422d3405388fb006e021c44b80050a3618fc0f98d5100061e0c40e80070726096444d86d50eb600a423e87fd1212276416b8202806f22644b481b5045a080c6b582fb05fe00c61ba83d4805b226c28888970cda01540eb84e300d2224a00dc393000e1d9c0b18435077e096444d8121045a029c1a680150732350c0218a4f05f612540e286490ac60dd43c3401583020872002c89700360054449800501b1005600380310029009e44d819b03322be200dc0050a4a00b2002c01b112e146c449800300460ae41808895000a020c0e54025841a01d2011c8930ca6146c44c875b11361b5400188b9006e01943918153008204b200dc007006200540118027000e225c01f81ef077e146c6a883931136000c0b18431120a006c036859b112a00e42c38814802b058c44c8015004900a644d86d50a3622e468983f30079009e12c8006804b0c0402340239136016c44b40139136000c0b18af300ae2244519802711262a9c6a880cf0052226436a80131666008c0b18af300ae28cc0138aa7019e004c599806b113600a444c86d511262244003800303120554514820700761d6c0478025000e015c01388970026146c5148004804b28740d2887b10e616245f4856504b2014c3e8804911d5008e55c8db10076174c5a98b37004607bc3ad808f0bf615e422081b2804728742de81a0802700a444c80571466009c55380cf02c6001c4488893112e0e4c1df889b15e6225458384c51666008c67580251b622e5401f8ab9002605540b68179170a096409c402980ae28cc0138aa7019e058c0148ab91b62012c02680571466009c5538029157236c4449889102c60e4c21a80cf1aa2001c57981ff166600ec2e98b37031a16f411381a1143a1b04039813c809b2c1c599802280972bcc44a8b091372018a014c0571466009c55380cf02c62bcc599806b004e224c0c4805714662a9c067816315e62ccc01d80071122225c6a8889b009600a40f783010d82013c048804d11a21b5404f8a550e6201da026c0271126015c448800702c60c040278015008d012e50e80271126062402b8a33154e033c448800702c62bcc01d8029004a21ec5838be9040e0134157813500a21cc41004029800e009c449815500ae224444b851b154e28cc44d800310e609641ec80530f06204c3fe845317b21a6c53e808d10f622dc02d8a1c804f015c0148007004e225c025806f1131012e0b18435112e146c32980b7004e2ccc02b8a331122001c1c9889b00062bcc12c876707b2014c15c84e3112a01ac2da85e103fe012c0448a1d0042037c3c18a870b7a18d43e9402782c62bcc02b8a33166625cc01340578a22015c02a889a80af058c5798b33015e01aa02ac89707ba26bc1f9860b02a10136142889a8097001c1c9825902c610d404b404987be0264073404190ae17ba01ec0070202225201bc0070fda344a019c1d51a6900a65998aa51466033c449816315e6009e15c806a80472bcc262899b00762c7458f85d916a6078a009c893155a06fa001c1630006008c4498013000e0c9403e40239136009c01188211131009e0038897007a32740b18af3004622640378ab90a7a28fc5098bcf11361b545088c1f1812000c6468c4b029620745dd80ef1bda2cb40148c8d1896008c44c889b1422307c6048003179e01bc36a814b01de37b45968bbb02c62bcc55c853d147e09641db83bb064a284c22b83ab166603141d98b3f168a36bc0138c5505722254035803716be2a946a980fb14ce0372014c1b9006622445198973076600a444a8b070b1219a4262804b166a17d4082837d14d22c9c5548b451b5e009c62a806700ba2a941ab8013015500a61db82590006008c44c889b0daa052c482802902c601b428d801a807b008c44c806f04b20edc0b1800307760c9440e804108ae0eac01e803716f222542fa8589009500f65998c8d1896008c44c889b1422307c6048bcf00de1b540a580ef1bda2cb45dd816315e62ae429e8a3f14262a9433c80fb12fe08240268b451b5e009c62a804916be00f406e8d2f05721582020c023113201bc40e825911361b540e681b9112a16243348b1b009601540f3830d00ae146c0b7403d804630240a2403391361b540c24023912e001c19280330006058c042802908620edc5db8301045a1b1408c8259140e00f40018007076e226c37b80230716224201ec8d1058a091c01e806d0a362254334816e8067225c28d86531a3e000c0b18085005228940208431014500a601481f302ed00a6001800704b200cc05880b30a3a058c192843101ae0edc0f7889303e600a40548029000600cc28e83fb07ea028403f40a983162dc404a88b7031e09fc11682291132166c4b3875711221d2408286d10d9e171a014c003000e096401980b101660edc19281eb03ea10c408580290006) (ReplayFast.packedGroup 5 0x2c0ff86c301120124010829d1ade022c34d849502ce2552007c8990daa0694471875b1a2622e403788cb07e6292c5148ad1112a0a8414f820712660222006c003103a000400383931136224c006845508ae0e3415c83a9138e354444b84e30046194c2ea85db019a2e64021823503ba2e8402f400d9126004c00187830002001c44d800d0b46003c0ce811102ba045c44b8023150e072c45980db029e1b3407c86ed07b2014c2d2808b028d00360068011112e008c6a88160801b00040038897004606ec00681e4802b02540c54013864a001a005c89b0006146c1c98d51103a001c0b18d2b104a28a4527875b113210d46b7800a8013226c004851b000621cc2c483f3163223ac412864b0d19002e0ff80888003001400383930006058c44b851b1aa20054405809b0ca62a1c44a801711320004005832f066a068c21c83ab071a0b0404a83d304b222dc461863506ce00bc11a89dd00860452005c00100260e4c5dd8003112e001400a8a87179e2d7c0b18af31572002c29e8a1d0dbe0ecc5468b33167e22bc4678a130c6e009462580171816354c0388c551162026c60f8c29147e1e0c0168a33113632743fe85bd0e36269c51685611af634bc03c400180260e4c5dd8003112e001400a8a87179e2d7c0b18af31572002c29e8a1d0dbe0ecc5468b33167e22bc4678a130c6e009462580171816354c0388c551162226427185b5013635443c1881d005a28cc00382591136169c00c811d193a00045248a470aca0072000c895000e058c60f801307262eec5e78b5f1aa610d44dc8b09147e226c5798c4b134e15846978045143635ec0008325076e08b408f81cf021e28d41a68aa5186a0b44030401d94fa157c3498080802f0e4c0018897000a0054543816309c616d404d88951822194c28d8d51113600243c1881d000e096436a875b04c602740d4801d002e225200ec0290ffa1f142c585850b9e22cc2d0851506c6121c24080431212276421a803104b222dc1cc82350afe0e441c4838713ba04ea00ac8970a36354444d800900061e0c40e80370b6a19a43338895002a1b5403283511322005c1c98163112e00dc33488951126001400a800300ca199c44d80090a361b541a88991000e344c36580e30eb622e46a88783103a096401487fd0f8a36642c2813f193618cc1b184870086348448489d9086a0e6401888b6802f005c00e801f02b601ec2238ddc8063084c5e940158726058c44b80370cd22254449800701260efc28d8d5104b2226421a803103e623740f881e9114a00e444a800702c610d40028d5103fe024c28d889b149e20941c988f700061e0c40e896902c6))) (q (q (ReplayFast.packedGroup 3 0xafc160845508ae02544bb81ed092a224c1df82af15ca00d4099823504ea23740ef8131035d0016000889111361dbc44a80d30b1221cc09788968003001400080071136004c00688970a3609641ec8053060a115422b800f000e0e4c000889b0006058c44b851b1aa2014c1ec825902aa0efc40e84350ece002c44d8393000e00040aa8163112e146c6a883d9060a10d422b845504b207cc2ab8165149622e400487c7050a2fec0528895149e080a004c89b02c6001c44b851b0726354412c800107b2292c02983050ece10d422b8455131200241b280150c69002628d8d510012006c44a400b8c7e2c642da85db112a) (ReplayFast.packedGroup 2 0x22640018301000e058c44a80050002224433681f303ad00160e48d348007001c192800b1132001400480011122009c44d80db0002226c00187830ffa016444b400b913200140008891004e226c3b7800708aa243c22b89770036224a004c0011122009c0b1843511361dbc0038393065e111c21c81a30c92)) (q (ReplayFast.packedGroup 1 0x226c000889111c600044488511112e000444880270006226444d876f02c6001427a80f501a616244398a89025e18a40cb8032800b0e4c0008891004e) (ReplayFast.packedGroup 0 0x1c8970b61000644b851b0056))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x4000880080000000000840020000000000000200440a0000420000000000000, 0x80000000000000088000000000000000000000000000400000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000880080000000000840020000000000000200440a0000420000000000000, 0x80000000000000088000000000000000000000000000400000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080000000000840020000000000000200440a0000420000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880080000000000840020000000000000200440a0000420000000000000 (by simp)
  refine peel_all [53, 58, 77, 79, 86, 90, 101, 157, 170, 175, 219, 231, 235, 250] 0x4000880080000000000840020000000000000200440a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000000000000088000000000000000000000000000400000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80000000000000088000000000000000000000000000400000000000000 (by simp)
  refine peel_all [58, 171, 175, 235] 0x80000000000000088000000000000000000000000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
