import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11d88a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf75e725a)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcdd94242)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc838e)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc658523e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x73066)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12f8ae)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16a2944a835) (leaf 0x15787e))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd5da4246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457831) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12b826)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12263d272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 6 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc59893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x105e04406)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12a824)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x11e635270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1005f93f0)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x1458da))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1288a0)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x116e2626c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c456831) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c8a8)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x125e44274)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc0d7a2f2)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf95eb25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x110619268)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122814)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe9dcc252)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc7d8830e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xff5f725e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf37c)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11562326a)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x124898)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1822c4568a9) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf15db256)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb7d68236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13a8c4)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2d459835) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1358ba)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x123896)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x110a1f) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11862926c)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10d613424)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf55e3258)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbcd722e2)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13b8c6)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbfd782ee)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf85e925a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b324a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1348b8)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xced96242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1298a2)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc758723e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf625e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe37a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x114e2226a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd65a5348)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf05d9256)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6d66234)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12363f272)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x11718f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x111195) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd2d9e33a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x106e06262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xecdd2254)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb2d5e2ba)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11f637270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1308b0)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe65c5250)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c668cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbbd702de)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11e80c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x10c15f) (leaf 0x12e8ac)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd0d9a244)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x105603262)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xeadce252)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0d5a2b2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1388c0)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x120810)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xffdf825e)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe45c124e)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13683c)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x133836)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf25dd256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8d6a236)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x125643274)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f80e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6a054)) (.fork (leaf 0x1da2c45688d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12781e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d452895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd4da2246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee5d53a8)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12163b272)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629451883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c738c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13783e)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12d82a)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x128e4a276)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbf57723a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf7de825a)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x134838)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xce595242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129822)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc6d8623e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfe5f525e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe2dbe24e)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x114621440)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd5da4346)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b8a6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x122e3e272)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f23c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd259d338)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x106605262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xb255d2b8)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11ee36270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc5388f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x130830)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe5dc4250)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11762726c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba56d236)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x126645274)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc157b2f4)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x85)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10415f) (leaf 0x12e82c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdedb624c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x110619430)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x122894)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1318b2)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xea5cd252)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc758e3)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc8589310)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xff5f73ec)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe3dc037e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x115623444)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd7da8248)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb8569236)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc4d82302)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6704e)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe0dba372)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x16a2cc52835) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd45a1246)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d5254)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb4561234)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45788f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14e29451883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc638a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10de14266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110a1f)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf5de4258)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11718d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc05792f0)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf8dea25a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12681c)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcf597242)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe95cb252)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x11be3026e)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc758730c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe35bf24e)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x114e22442)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x124818)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d22a453889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf0dda256)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11b806)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13a844)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a2544681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe05b9370)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x114195) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x123816)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc56831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xed5d3254)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11fe38270)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x101dfc260)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe65c5388)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x117e2826c)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf4de2258)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19a2344580d) (leaf 0x13b846)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfadee25c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2844e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc568a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x105e04262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeb5cf252)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120890)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x128820)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1368bc)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c456891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12c828)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x125643484)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11f88e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x72064)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12789e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2d44a835) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd55a3246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb5563234)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x121e3c272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e440879)) (.fork (leaf 0x1762d4598a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x1121d1))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11d80a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12964b276)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8414e8ef49f3301fc0524f9789be24627cac23b1ea53e4e15382a51de93e4613d82811df13e3e6d48db89e933d245f24f8d9e922f8a7c5cf4917c13e267a48bde9f0f3d245ee4f319e622bea7c2cf3115f13e0e7988af69f033cc457a4f7f9e622bca794cf2915d93df67948aea9ef73ca45744f799e522b9a7bbcf2915c93c6e78d8ace9eeb3c6c5664f739e362b2a7b8cf1b15913dbe78d8ac69edb3cdc55f4f279e4e29c27b5cf2714dd3da67938a6c9ecf3c9c5354f339e662942796cf2d14813d967968a3e9e5f3cbc5194f239e5e28c278fca231e3e3c8c50a4f639e3e28427b0c90f0c993d7e48584509ebb243c2094f5b921610127acc909008d3d5e322891e9eab22f422585a29ea70ba416c4f51922e15344c5854a9e9f153c267852a9e9b381c77a4f4b818a244a7a4cbd91e062f6a7a3c5b70b7216ec2de8efb1e8b1bcc37b892e9e87055c48b4f4180fe01d279fc7dd0fbe3bda79ec9150a5626142944f3b9492292c78cc44d011a247278dcac31e022b12794cae115c63c9679284e112313c9648b810112413c86568895515a53c7657e8aff1e57049c099891509fe245a798caef1e122bc279ccab1155e2a1c4a88a889e6f3cdc54f8aac9e6f3cdc79c8f2714e63cd45328f3114aa3cb45238f2b1e3a3c847928f291e363c646db8db513ad3c6678c89e49e373c6c4f94f299e5227f2792cf2514153c867908a1a9e3b3c745154f2b9e5628e279cca7515093cde7938f351e662a6454d8a87151229d45408a7114c62944524894d14953c7e78f89ff1dfa280278fcf1f14053c9e5338f0714d13cd67998f3114a53cce7998f351e4e3c8c78f8a25144e287c5098a15141e280c7358a009e6b3cbc51a4f339e5a290a798cf311e5e3cac51b4f319e5a2912797ca2d1e0a28ba796ca3b1dfe28f2795cf1d1e4e28a278ecf211e3a2862790cf251e422822792cf291e4a27ea794cf291e5636d46d989d49e573c644f14f299e3627c2793cf1d1e46285a78ecf211e3a281a790cf251e4227e2792cf251e4e36cc6d889d29e4f3c644f04f259e3627ba791cf1d1e3e281278ecf211e3a27da790cf211e4636c46d789d09e473c644ef4f219e3627b278fcf1d13ea3c7c7908dad1b562732790cf1913b53c7e78d89e89e3b3c7478f8daf1b5a273a78fcf1913b93c764f58f1b921a279a78cc90913b13c5e004898300153c56004898100153c4e004897f00153c46004897d00153c3e004897900153c36004896700153c2e002893f000d3c26002893d000d3c1e002893b000d3c160028939000d3c0e000893700053c06000893500053bfe000893300053bf6000893100053bee487890b12553be6486890912513bde485890f124d3bd6484890d12493bce005890700113bc6481800a9ddf23fc0054eed91fa002a775c8df00153ba646e800a9dcf236c0054ee591b2002a771c87300153b86438800a9dbf21bc0054edd8f9a002a76dc7cb00153b6633280069daf198c0034ed58cc2001a769c65f000d3b4632e80069d9f196c0034ecd8cb2001a765c657000d3b2632a80069d8f18bc0014ec58c5a000a761c62b00053b0631480029d7f18940054ebd8c46002a75dc4f3000d3ae627880069d6f13bc0034eb589da001a759c4eb000d3ac627480069d5f139c0034ead89ca001a755c4e3000d3aa626080029d4f12fc0014ea5897a000a751c4bb00053a8623a80069d3f11cc0034e9d88e2001a74dc46f000d3a6623680069d2f11ac0034e9588d2001a749c467000d3a4623280069d1f118c0034e8d886e000a745c43500053a2621980029d0f10c40014e85885e000a741c42d00053a0621580029cff109c0034e7d884a001a73dc423000d39e621080069cef107c0034e75883a001a739c41b000d39c620c80069cdf105c0034e6d87d2000a735c3e7000539a600383e50009399e00383e30009399600383e10009398e00383df0009398600383dd0009397e00383db0009397600183d70001396e00183d50001396600183d30001395e00183d10001395600183cf0001394e00183cd000139461e480089c9f0f1c0044e4d878a0022725c3bf001139261de80089c8f0eec0044e4587720022721c385001139061c180089c7f0c440044e3d861e002271dc22f000938e611680049c6f08ac0024e3584520012719c227000938c611280049c5f088c0024e2d84420012715c20f000138a610680009c4f082c0004e2584120002711c2070001388610180089c3f08040044e1d83fe002270dc1130009386608880049c2f043c0024e15821a0012709c10b0009384608480049c1f041c0024e0d820a0012705c1030009382607580009c0f03a40004e0581ce0002701c0e50001380607180009bff02840024dfd813e00126fdc09d000937e604d80049bef02640024df5812e00126f9c095000937c604980049bdf02440024ded80e600026f5c071000137a603680049bcf01ac0024de580d200126f1c0670009378603280049bbf018c0024ddd80c200126edc02d0001376601580009baf00a40004dd5804e00026e9c025000137460028023000d373e0028021000d3736002801f000d372e002801d000d3726002801b000d371e0028019000d371600080170005370e0008015000537060008013000536fe0008011000536f6000800f000536ee000800d0005) (ReplayFast.packedGroup 6 0x24642da8e851fea247a83ac8c9119e404a7ecd041122a111c2208fd90c76410c77d8ef70a9e13dc2944ff99d323fe2821d041088e410a831c8a11356229a821c4411fb218ec77b84c51df54196488900b122a17e427c90651bc22474821907385b625d416b4ffba01e00cc48a884f006637546ef8dd30062244477e8f051bae413c8338ffb122a3d2c48c861f1bc63f8c839860d20320724491818b20c541ce6eb8031006e00d4019904f1222402c8338efd20e641d4488900b208241a448e8641123d403e8278de31bae374c807507798de320a806c4fd10ce19b48255063a0c6403283ac9151da22444252847b1fea247a80acce31e1e3392839c9231ba6375c01880371bbe00d40198915209e3d2c48989111dfa3c148338fe3123207e480590411b76128c76890730cd63fcc34c86db202a406c26f8ef71d8a13f4479901190ce20fa82ecd8320b941ce488900b094a24647f182db05ae25d448e907320223a2446885b09ff7374c6eb8031006e377c01a8033209e3d2c8338de31e0a3bf47f1900f122a3fec16b82db12ea2474488900b0bf2129423c861b109e41ce48c8ed120223f6477b84df1d4a16d2838c91303e60312833d04f122e377c6e99066a0df410477d8fbd0c761a6448e866b20d141b64bb839ca0d716d448c5069853e0b5a832c9150bf241047ec863b088e110483250679e9607cc48950659dee3bec2808de0a0c724647e588d10f7e26cc2d882d705b63ab439289750eb23eb448e506192360dd4138500da01a417e38d872505ad40be8178d8ca0bb40bc6c5505b8cee1a5a82cc39f12ca0e5a82bced31dae1a5282ac4cb123d414e0e58963038d3f7648a85f91fb93ffe35e86b30d313f762838de0a00b190c48f4de1922a149c7588524a06f3a6c81b50038a0e23d441d5037a06e3bea814c9192052163c7e550518f721e8c16c504f806600d401880371baa375c7828efd12263f8c05f904f20a2400c48980bf1bc237546e98917203a3f0c4ab8920a007248c4889007200606240e35003922a213c48885f909f23b442938eb1200624443e29041200a3a1c7fa891ea0070bfc48d5037a00a3b5434a5043890219ac25386991d2e3ef2743c43b1d0e3bec323875ca0930eac1cd50519226414417f891aa0a3413c48980bf20a200dc01a8dd7006224444918033122a401c6ea884f1dfa412448a89110bf2129476884791fea247a824c189038d414648980bf1bc237546e98917203a3f0c4ab8920a09f37840198dd50062374c01b89131fc602fc01a8dd71dfa413c82889152092410c48a89111e0a213c81b9003038e258c0e5505185fe246a827c913209e244c05f8033122a37846ea8dd32092244c7f180bf1bc237546e9904320a200cc48a803112223bf46dd8fdd09f2213c7ff5051838e258c0e5504f85fe246a801c9150f8a213c82089111e0a17e427c8ed10a4e3ac480290030c8e3bec21d8ffea00b3a6c80250378f8a12641809037038e258c0e550378f46245427c90370a4d413648b83751f854126427866d209213f4433904b9072272c41b5049922e40747e189571241411e2a88555125d411636c898b0dad40de2aa85510f5a1ec43dc87b7123a0b6480482a3206e1d6c3b9892f11da18644348904a087245c7e183731241410634b89b50d2940fe3b9892ea05f361c7898d88a01b2464468900d0eb63b3481750299232407c4689028a07b137c80f503b8b2a164c77b501f8e46407a81cc8eb120940de2aa854f20123b3477d50358dbe214c34c503392321c6c7e588d11d9a16c47568efa9dcf246480d85ab1dce40c6467892ea05f40ac7e585b11d5a40b67508efaa05716442c78ef6a05316ac3aa85910b1e192477b50279e4a3f7a812cea51d4616d2811c7bf0eb9401e3d19006a04313f441f501f8e423bda80ec161122d3fe634c8ff91da1406e48c85b5135216b280cc60d202f06240e450159d3a3acc77d50119222128c7688e9d1d663ef480850138dba1b7c49750119df618ec34a500f9fd62482806c755124219247f5500b8f721e8c16d4ed1922a14944cd85229fbf3f7c48c4e9f9d3e3ef477d8ed10d29402646388cd125d401e3d887b9123a0a7c16c50059da23bea801c75d13861d5a800ced91df53ffe433866d11ea3cfc41f4ffd92361b444da86ce9ff724442fc8fd49ff33acc7de4ff78c8222dc3fe4faf9f5e24727fac4cb1dee19a431b86969fe71ca42c8847b08713fc63938ef69fdf219c7f6c66d106d3fae48d8feb12d609c27f5c27512353fa62c689229fcf0bfc48d4fe589ae247a7f1c46112313f860f981ce9fbf16347e54fdd8e4611e42ca84389fb724542fc85071fa53f663348fd78c6a1a5a7eac9110f4612042524fd3922a0ffc42785249fa308dc1188ef49f9f246c77d8fbd0c8e1b5a7e6c08b089e2472766c7551d9a1d6a7e5c91911a216aa7e4c91103b201f40544fc783b206240e64fc59e02132428184c29f87056c48b4fc1924622944e288a09f7f244404381d901513ef637086db1df53eee1fe86e10d353ee625489109f6f1eec3e0892e9f6b235448c4fad8eca3eb27d9c2f105b23ec615482ab1de93ebe7ce87431f5b1da477d4fab895a24427d4c3b70b613e9e06680cf1df13e9646288bd07393e8e383870b1ded3e8646889189f3f1b5448d4f9d923a1cfc76887429f37)) (q (ReplayFast.packedGroup 6 0x3be289ecbbf222e2ef289dcc4b0dc6313289cc5ab123144de0528910a26b3ec41d0513390924342898c4490f66437e7de90df1df544be0af8916a25b445c30a891712260dec02d8f42a25703fc48c8615122d44a645a88af125d449e16e896f05ad42c648d823305fe42c2892c867213a20ca891c867123544863b38763125d447e48880ad128602a288ec37502360d6a88dc67b07ea1a5a88cc5030a123bda88bc1f9122544560ee81c8a227064c0c88ef4a0b341644915111922a0d7c0c1814ca21f04940e4510d922a3f940f1814aa21739d473e8694a2130b0c3b5891c9e3f09cc48d4f378a2e146477b4f6d867224827b5cefd07d53c9e289850d1ded3f9607b8fe512293c6e33688470d3d38267048e2b1de93ca6389870f1ded3cc642387d7216d3c866258293189944168828f211e623ca47ba8adf1e363c9c53a8f6b14fa3db479c8a909e4f3db479c8f27152a2aac79b8ac09e433c745845105963a2c6c8828b0b1e422c32882cf7515b63df47c28f2f9e3a2c1a7bacf751e5e3cb455591051e4e2a5a797cabd1e5a2a7c5534f2da20a2a4c53a91079ed229e2882cf691ed629fa7b4cf69220a441c7968f2f22063c7a883cf3b149d44168778a5ca207244c50e8e49143d44065e58f0d179943fe6028f0b180d43f660990fd1826092c60a50fd923619c460a50fb922633541818cd6a1f3247c6a788591a993cce48f8d79215635da87bcd991e2a366a79acda11e2e368a793cf6b15063c9c8778f3514c13dae7b590f71e763cca87bd0ef14bd3cee5248f3b1222022452550f5a1ea2fe45fb821f124143d648d8bf70c962fe2879c91702d201347e150f1970606f45c250ef94ae3f8c52c50ed955e2ac425a84b31df543ae0408074a1d319e43d183f30d2d383648b81571c1a056a873c3ff0f464102872cefb1e0e3be2871c923117215f445250e187f214b286fc63b0d3d43763d787a9125d436e85a8877073d43662dd85b91f79435e76b8efaa1ab238c4268834a1a721744218838a1a320ec4dc8834a19f11142d150cd8fa2432e4248838a19319b4863c8471071431669583451a59430e48b85471d56430673f8efaa17f247c40089b1100542f639e891ca177060c4964eab922e41f47558546a173248c44e89c1114942de41a89a1107942d6855891ea1670e6c49150b192363e4477c804f1fd542be3e987d51ded42b62938914a15722ec1d68922a1530bfc16d50a79f4e010405350a586ba0d8449650a389562442850c0a9015e17e40218914a13f3e9c77c8041015d427634086871ded3926724805d122d426e19283231de942661af83631259425e48d827304ee252448950958de21bec77d5093923a19043cf8711116e4232848c91d0e8626c43a2508f9242383c70d833aa11b1cfc48e508b8ffa247a844c0870149421e3bf87831df5421648e8efb087a3eb43a250838abe24ba840c8470cea20d283fc1a7129606aa83ec543122d41ee0f981170395392602f84111235390677d8f0b1f4d3a2e25b84b9125d3a2622084a4a04b15cc2b7892e9d23245c48d906106ea413413681571c5e383477c4ff18e523fc283cc91b05fe3faa7fac7770ee23bea773c5cb125d3fee7de869a9ba7377c6e98ffb1dce410a743c6750d2d40de7de8698a09f09c448d506f96722d3a821c0c912253b9e7fd8033122a00d401889111bbe00dc7828dd51bae374c77e8ee71246213c80c904320de13f46f0506f922a248c4889019200e244c0658915109e3b44837904f122a213c81b8ed112221f147438ff5123d413e17f891aa0df41bc491884f12322444251904f094a187c7288e9f12421f1483c903d1d2212bc8128ef71d123a2c2da85b11f521d7479288cb11a60bf432581f10cda248c42786990d4e404c78a84fd1c820c5419088389c83248c19c83351c82392283cc84f1f7a19b434c506f85fe246a821cffb1bbe374c8214e879d023a1a724c92d1c9206241ce5025a04a2462827d04f05fe246a827d0411d3e1f148274ec38e8e2472827c633209e3b0a821d043122d408e3af89930eb93b0e3248ec30eb93a7e48890371d3e128a80dc6331d863bec22e87549dcf244c773901b1232408c26e80331bbe374c7fd89130196187c48a854f208613f47a84ee785fe246a811c913204624646ef8dd31ff63bf4782901b1226032c30f87c51dce117477d8fbd0c8e0bfc3369044a0470bfc48d5031919240c2814c43b1fe540f64888e9d1d32128a773c9191dce40f4814505587b2174c2e8501b9bbe374c7fd9043122d3fe64719012a03b245c80e89571f8541d680986989dcf24644688ecd0eb61d5477d86491d4240ac2d85043922607cc06550698a023f6626584c2a0cb35847888d62a017132c77b504f9d223bea807c0cb12253fee7fd900ea03317e480c50679df618ec3a34ffb9ff600cc6ea8031006e419c8278915006a3c146eb8efd109e24647f1891120162454820906520a6187c7ec891d20e619ac834891120163f6448e90730cd61a6436e8915206a246483290530c3e3f8c82186010c1a182c0e4818b1dce13747de8e9920ea16c2821cfe31232244483290530c3e245480590411da2410c48e90730cd61a647fc901b20aa137481b8fbd08763bdc3938ec1204541a649190191da23fe483484df09ba40dc837843b1dee3b0c7609022a0d3) (ReplayFast.packedGroup 6 0x41a678087db0b2641a2813cfe3222e409a93bc621082949d63108406a4e721b43284f3390da1c0287bc8d708a943e647d864e9ed30f041854f759eea3da2877cf75154643bc87c8ab69eff3dd47bf90f7154941968328f32a4874194921523fa47e490a938cd291a7949be6938d3ca4db34a469d526b9a4e34ea934ccff1a29499e67f8d12a4cb33047915263992e32ba930cc991959497e64b8caca4bb31bc642525b988e317292ccc4918b9495e6238c5ea4ab312462f52539ee230c27a4cba91e9149465d58f48a49f2dfc5ca524d97022e5a925cb5716d144168828b46a49344145a24f6995463dfa7bacf751ed229ea7baca77151d3e3e6c88f8e9ee7363c7c74f7d9b2236527c2cd8f1b29491e9238b2e9e5f491c5965105a48e44145984f819f022c52923d2471e5e3e147be8f731eea2b72923cf81163149167c08b169f1f364c7c7502f9b0a40ba799cd751e65490e6b98f32a2af35c48ab52419ade455a832cd4b20c948fe6a49064a207351c881523d9a8a440a7b1cd431ec548ee6a08f62a473341487dd23719e93c8e6698f229ecb33447b25015999e405487d8cdca02b40546755237a46a48dc66490fb19b148de80a8ce6a46b32cc919cc9f24633224917cc75245b3194915cc4f227b30e487ad0fd18453dc65fa8f709ef32fcc7bc4f7b97e23dea87fcbed1f0543f67c390fd21fe2fac87a8bfaa1ff43fc60450fda1fa305a7a4cbbb1e913e365dc8f8c9f172edc7c5510197663e227c3d2291f0e44045d8913d178144068808bcea4532e6c913cb87244b2dc4911cb5b24432d3490fcb371edf2c8c7bbcf1d161d3dfe55a90ee9e3b43e478e8f7f1eee2b545598f6e9e3b3c7458050f9954243de53b8a8a9ecf283c7b34f35941a3d9a7c7cf8f1e6a43dc6cf4f359e6a369a7c7cf8f21f243dc6ce50f99e6a3692832d0651abe43e46aa5065a0ca35a2881d1031aba43e46a95103a0ca359a7b1cf631ab643e46a84f63a0ca3592791cf2321f63382791d01519dd3d967b290fb19bd3d9680a8cec9e773cec87d8cda9e7740546744f719ee23cec87a8c029e7743fc6084f71a1fa307a7bccf791ee243d46004f71a1fe303a7bcd0fd18393dee7bd8f7921ea2ffa7bcd0ff18193dee87e8c1a9f073e0c7bd90f517f93dee87f8c0a9f0743f460c4f499e923e0c89e8bc89f0744045eb4f8d9f1a3e0c89e8bc69f0744045ea4f8b9f163e0c89e8bc49f0744045e94f899f123e0c89e8bc29f0744045e84f819f023e0c7b98ad91ef53e0678e8b04a1df43bc7c08f791ee22b5a877cf1d16053d9e7b390ef1e763d947918f632205487618d8920a4371f6c2668585232d406e48983070f8a246a841c7670ec6420c7d64ec19d82406a7f3c6770cfa19b47f382d6a433049488a514b85da452a90bc2ed123a22dc8a552159dfe10f421c4f159e2a238c48052139dfe01f403a4fed909e3fb2908d2110606244a908c78505b9438648a855321c1483e48a884909ae14aa7eccf011fb14836029891700aa015c48d88670a8540e6780812b01fe03b278bcf1720713a2648884791d113fce77f8ff29e9f3d3c48a4fab9222129c4c78faaa41707244ae81cca4130e744915045a08a246a903c547122d48162a68916a4070e744915201872e248a8ffc335124147f62d98918a3f716bc48c51f98b6224628fbc5ad123147d67868626a3e7152448b51f18a96245a8f7c52d122947b615c891ca3d73c0c31851e98ffe247a8f3cf1311c147967858666a3c71b3c48d51e19e2a0f0a8efc0a9122147762528910a3b7128c48851d9894e24428ebcf0708ed47563a2891ca3a71d0448e51d19e0608428e7c7431239473678284289e1f3c3c3e751cb8db2246a8e4c6d71235471e368891aa38b1b4c48d51c39e0203b28e0c2bb123946fe15e891ca37b0b0448e51bb9e1e0c4a8dcc2bf123946de78484f4a36b3bfc03a51b3815a24428d8c0a5122146be0538910a35b02ac48851ab9dfa00ba8d4c15d122d469e19b8920a34b0cfc49051a3867a24828d0c33b1241467e7888386a33b056448b519b829e24528cccf0500dd465e78084c2a32b3c34102519384de246a8c8c803123d463e2948914a31b148c48a518b8a5624528c4c5251229461e402891ea30b3c54480518384ee246a8c0c26d123545fe4508922a2fb2294491517b9e2e24128bcc89d124545de3fd891ea2eb229c49151739146248a8b8c89f124545be0618912a2db0e64491516b9dfe10e28b4cf170795459e1a083471259459648a84fd109e14a2883c91f10ae42ac8454f2d808a100c48a4f739ee63cb455c8f3915762a7c5518a8d14ea441a796cf2d22ca459c7968a75220e2a3c53b8f6721de3cec7b28f2322063d8c5068945141d459e7968a89151a29d48835165950e2a3453a91069feb326c7fa8c9ca2c7052c48a516185ea1e7c16d515f9666155c59a4ff79fee247a8aec0c71225456e77e866f081e0faa8acc77b0f0224ba881d10314413cce7998d7ca2af3ccc6bd4f2d9e5a2aa279dcf3b149943be8778a5aa24708ec11f8233224620ca8aac91d0c821ecc39f51538a8a245a8a8c18721d5453e6ab8d5906fa24828a6c37706da24b28a5c91d05ea45263208746a28f312c1418c4ca1d73bfc15090eaa28b2e0c2df8b84a287326c3b58c9ca2832e0c2e28b84a27f15940c08efb1e16))) (q (q (ReplayFast.packedGroup 6 0x4b02722c91b2676391480d89b325f6244c988891c9c8b246c99d86e1266239140ec920a9c8b4c2c48b53318312248a952c05925494cee491933b26360bc417682e705e6247494b9331240245b47da8e4525d63f1c0ec90b51c9e072448f91552296190404487651f5a1da43b19345122a047c091884726821a7c34b901b0d623cb424b82d72366090c70f8ef5125a3bfc78882911ebe1bf47998456a6834cec98d82ed123a4cc48b692eb216a248c48f914b0ec61da47d6876505e24554044864124023f1c72781d92682245c722929705e60b9c99592d7265a211c34f86971e5a125c8d98e1f125a3c4414886fd0dfe1c0c87b92751ebe394c7ad84d10a9e441c8bb881926794d1648f84d110ae45dc75d8eaf23f94cf675791f0a5d74cc4900916d1f6a4cec98d929705da247485592eb20cd4d0699881d924154cc60c48922a677248c48d933b05e20b7416c901b047608f411c91132662245c96b88671f8e076496f81c9123a247c9a088391092245408f8ef5242602fc489533b92364cec99e934520360b5c97d82dd123a245c9008fb522da4b5c43381d9216a072448f83592296432499f8faca68b4cf499d932d12354d0e48d86470ebe3b548e5532d923e4b7c48e81d90392245c96b88672682432490c813702724cb448a5341a4023ed448c933f266f4cdc7d6875aa67f246448b88671d561374207913908be42ba99ed33b03b2482a99dc18912454ce648d8fbd1df6191c8e553379326117497f52f585da0b62891c63d0d354cae99582f105b24c6c891532b924606240ec92df2416247448b891f26564bd498d929725cd4bd648d86e1262d4cae96f891d124606248b681d92416245c85a81c920b23ed448f8641108e4cac433891b2636452c48c92f51f594cae42385150c8220dc41f921906b2245416c92972296446c7d68919215e13749955335a31239dc8c55333a23220d2891c23b1236248c11e823922264cc448b92d710ce448c41b89c7123d4cc6491911303b2482a997c8571f754c5e98b891aa65b45b448f8857123a190448b90b520b23ed49968fe324264a5477a82d91e064a5c8aa914b0d2e3a047d683f50a9e3bdc7cb8f50a65b4cb480d89b305ba1d6494b87650ed24cbc34f532d922e1d6c7d6854f265a3d42997c6ad0d5e430a996c4dd12314cae22f9138a2cb4594994c995215941ee6918d36a623246c3709311262a245c83d8914a64f0bfc16b5109a2123be2992cd5706fe3562991d23f247a40bc9208f8520ba3dca83dc1dd20f54c8632486370fa647aa98fc5bb1df54c76124824322254c6e16e897105b14c665b08b76a62f4c2c4d99310a62b0ff498753138dc24c2a988c91b081a219c7cf530f909e4c3634c89ad0d354c2e48d840d10ce4712984c44322d54c1e22e8918a60b3ef477d863d1e354c0e1fa8ef6a60316ec22e91f8a5ff3eb477d86470ebd4bf621f916aa5f70bb416e52f9a1163ad48c352f7838e256c0e652f589ba47f475d92f39d6645da978c3fd0d324bbe73f90aca5db246426e85b923f94bae8b690ab123e211c32084d322ee4ba675d8eaf23f94b9e42392e58c824b8e34b8e790d3d419e48e8faf1f5a112483352e19f5a3bec31d91d4a5bf248c0c492dd875645b296dc91d0c82230c84652d987fe215c34b52d789fa145488a8914a59717e496552d5923a230c8aa52d390ba210441e52d19dee4b147b552cf90c645ea771cee11dc620da966c5f5259713e42f752c99f7a171c94652c787e63daa962c50f0a163bda961c91710c2155490352c1a3c6471476590c2a57f14142808ef6a57b146c28e908aa5770fd47b550898072422295cc7e112460c8449052b781e64ad607f91c2a56714444338832a563247422188c325594abe2808fd8a55b24743209286a557247c8c391910c7a134c77d4ed3a3223b4c84552a98c6e47aa78ccf1912214a9e2838849107d422648881e321114a9601c811923554a8e48e83ab010247b2950c31f063a3bd294fc16502d23be2855d0ab123d44ce2839132a53b24540f180f322c54a6e49188b70fa245c294cc03b026a46aa94bc2f90f66247294ac24f04a23bd2949c98712223cb43d2879f23624a46043891ca51f1f643ed8ef6a51b404c2e08fbca5171f64944c64923d54a1e48e879f21194a166978f62a507341c69052819a0e346a79dccf719963cea93fcca119693d0663b8c90a44331dc645522998a2319a87ed0fd18753e1e6128c3aa1ff30946205101a20243fa7c1cb8917393e265c48ba2a45b487c5b9522f96ba2dca918cb5d16f13dbe7b78b4e9e3b3c74595523396222caa91acf1d164948de5888b24a47348ac69892391a3148ae87d92391a3943ee87d922b246e33e287dd0fb1a1148ae9158f3b246a3332915d22b246632da915d22b2462328a915d22b245e3232915d22b245a31e2915d13d245631a289ed0f5227a314a87ad0fd21ea30f287ed0fd1f123e0c7c38beea1fb43f46134f89a44e3e249148bb4a44f48949138b9ea44b488c9128b8aa447487c9118b74a43f487c9108b5ea43f3dbc90f8b509edf3ddc7b78b3a9eef3c747bb8b269f273bfc6e08f931e813c767bf8f1d1625429e6e58dc9214e244293ecdbd1b763bf402a8fd1005d49ee80d8308a4f3406c3e350e585361ba4375829921c944fe2ae817d227d40a677f84592051) (ReplayFast.packedGroup 6 0x11f479f543f825604bc77a5435826e04e477a51258a2a4492870c91521c20fe42a99434a87b0d6469f543ba81646ec49651ada35a25048ef51cfa3a626b48e754398e2a1c5c77b543786e603fc7a151ef922a47bca1ac997215950ce62590e5189950c648882f1007646c2a17cb8303762e12a16c91103b2447aa15c8f5241550a611c823d1de9509e491858d284b23448bc542388ba1d62a10c1d92415507e08f9114a56723d4959541d9fca13540d6541b9a72345c68f54198c7e3beaa0bc91507e250563019188a82734ac9f08d2ca8233d9c9928f7720de3dbc8af8b20a81f1f444799174a81b078c8d8540b84fa09fc49654098f7e1e6aa03cf910436460aa02c087011242328d7c911235e252c8d65403a28e30fca00cc2118514ffe599933b0ae224529fecc5518ae451c6108f86a7df40bc920905d27dd4fee8fb89a522714fe6334866f1ded4fde4279332a7eb076490553f38cda20e2882c34f12414fb6423883c9e6b406c3df9072a4934c949248f35163e4e1c9f691049e6b3cbc8825387a6762c2a9deccf1257233ca992cad11fca2b4a8a7d14f123624846ac932527793d9e7b393871222100479a4fed998e33147f693f18f7224429f7cd971f1d4fb67c09246a5c34b8448e50f783e643da9f5c123279d4fa609293e786e20d6a9f2cfbd212a3faa9f1d15f1619374e0258dd323554f86407880d1df54f7e098813310694f763cf92e6a1132444844934ca7b7246c7cf8eab1f794f6655880d5155d4f5e48f863d0d3e3b5c8bb53d585da0b829e9c91f09a618dc845532ba65624729e8c9150aa6459627e9164a6034c0448c53cf80aa4f2a9e6c8f30fa222a29e5c03923554f2648f8efb255618f476b869ea78f248c468932ca78b26348ec4f57923a3d5c225908ca787263c76153c186e60d6a9dfc69d0d3e10049d991629e2f233c78b53bd90ce245a9ddc84f20414ee6417882b22f14ede09893b583e6414a9d9c859123d4ec648a885709aa3b4278ac84b1e294ebe34c8ecf0d2d4eb620083ff2356048c48a53ab922a13f49c953a98c12180c0e5811712294e9e10e91d0a74b00f48d54e799cfa39e48ed51539d5a454a9d1c1dd024a072a9d0c40d122e4e7e0f98912a73b245c2a784dd2409448e7de91231df54e6e48b854f09ba3d42799cfbd1e654e667de8efb0c7a1a7a9cbceb924094e561448ef8a72724542a784cf1e9e26248f75391919a3c5a9c7c54f1df54e363aa93430ebe3a5477d50ef966605dc59a4f39970617245c24f759eea3ce4877538b9e5a0ffc8d85389847a08e49a653879e6a3cb47b353859f7a4c329c1cc29187d4e06599856d16693d5626786031ea94cf6695880f1a59377e8ef8ddf23614cee599816d16694de648c93792636246c16e901b26764cf44688ee927024e0c48b92d710ce4b049a1840d1df54e0e0ec920aa7030764905891725ae219c9b2537fa6fa4ce2774cee912314df648d86e1262d4de6176891d26764de445b891ea6f73c3c4975379a6760bc494b82ed123a247c9ab92e71f5a485a9bbc9211eda25ac8d152ef87fa4bbc98a53759a16347a9b9c5cd1df54dc6440887f10694ca6994918ea6df3e147b9536d9666159459a536b96b22d829b4c917123213748f88eb720d54d9e444888710654d9648b891909ba47f475b91f0a6c71b8498a536183e6072a9afcb830b9a2e12843cc9b210e32729aed1f91d5a44e278bc8631e2d4d6e4278834a6b33b0c74d908ca6af247c3e893558c82211c97c535386fe245a9a8c1e103ba24544278f4ea69309241218ef4a67b4cf417882d9047a08e49a6533d92364cf43709349262e245a9a7c1f103954d360c281871de94d2e48d91c513663e7a9a4d33b1232234499e8f0503124cb40ec90b5030a061c9a4891d25f60bb404382d923da46fc7118e3d1dea376c6eb9053236202bc0fa81f303de25446fe80df24f60c340fe80e0a693246c3709315122a43dc0f98912a1ef077408b81caa67b4cec99e81891232234499690f720364bec48e88b7123d43de48c88d11236245c43390f71dd24ce2806c84f20194d1e6398c7aa67f2ccc2ae8b349eb701348ce50ab97ce40145f44fed998a4a5c6634ee988ba1d6c75091f8a1ef246c48b88671232234478b932d21ee137422f91fd1dd2170475b91f11e4e1f7432491791ff2472a99ec18926764cf448c933b03122344996901b12363fb416c90ab116e247a855c91d2156244c0f98185030e021c82991ed025e3d6a99ed2fb123a2464468932d116e247a883c641100d4a3648f87d1108e134c7fb4f5b9c463bd27f6c8d105da4a5c48e8185030e4cdc45688b311a2244c0f99053022e04bc0998fed122a3bd44278f0321ee117c7ad884f10c63994353928d0ebe47f439984db22363bda7adc69907ea3cfc77b84db24eb13148cb50f79f963ab48fc4fed8262045c09989151fda213c43c8838a65b45cc4e5917ea68316dc9a0532b8c761a7c76a8ec29e673bec86f863b13121a7278dc6411e353f367e6844b23613c468cb8ef6a6634cc44894e1fa15e4322998c1f322dd4cee99d933126360bc494b82ed123a4b9c48f53418b7a24ba9a2cc931951393e73f8e7324094bae03b91b4a623398c72f8e732185391617f8912a6634cc499d8e5f1236391417882dd20364c440ec920aa623245c20692d710ce)) (q (ReplayFast.packedGroup 6 0x385477c533390924cca926d24d16da2deaaabd09b240155563cf87110f353a5e3458834a3b3476474b91dc9ef707640c481d0a2eb248c8b889a922e9512662586f918994c4e989891aa56f045c8a89295030a4ada791cf232891499e79192669f173e2c7bd4f2f9e5e2d02934d24716855126a2492689ee351246885015a02a328465d4f799ef242ac7b88c32aaa73de4617544b9ef230b280ad01528953d9665f8f64aaa3235448c535386fa246c43593529d23079c48a81eb0c1a24426f4cde91d2154968579524a9b7396ca6d554f83b24d340e655058e125412a07d40f124550361f9891107ea0fdca068914a86f04b4a1b53a98bee4ea2990c67526414b5e28892d6a5171c84945554d822a4ada94cc24125313efe48882ed1f7d3e4e6dd8f92aa5f0914a9754f580a653d2a37c72728dd524e1fa9492a92b34ac69690c529294ad618c92b4a39f473c48e53918f864e42aa5c18b1e56178c0e34f5f9e323d7a9ffd3ff166948ce92292329fe7110422f8ff2a65b4cb449153fba7f62462aa4c5870b0a551e34586891ded551642793aeaa8719044238696aa83406c3df82dcaa7f24541ff884f1da154f64689172aa770c5c18c8ef4a43b0c6490e55399246426c8b6521da43a0c5c18a8ef5123e248c77e88b7205645faa9bd31b123554d61fd869caa6722dc4915531a51e45fa965c4810c2a1634965552f862e4e9aa96ccbd1ec954ae84e891aaa5301648d5552783b6074c49655259dee3c9c26f85792a1d548e79f9178aa3354644915521909e0ffc34b551f8fa222dc8ba551d9236445c0f9891710ce3c9ca8dc40f2581546638488bd2a2f15f49e355158e1223443ad5513a75e3beaa88c91507e237d2a87c4cd232d54369968922aa17154c8f9550980aa410aa83d11725ed540e0c49502aa0b22f4a80550383b206a2a80c57d2901530e48a891f298637d428490aea9ff530c48f54fd87da3daaa7dc2ff05c13f0e48b805b07023f0c0bc8175125953e632092d8a9ef42bc85b5265a4ca499aa7ac11927955366a6c94dd12593dbe7bb8f6f20de4cec58f54e3a9c6450c48e4df38f4224726f7cdef1be606a2a79c9110106447aa78cca529df512c65c9014a9db05e449654eb966605e459a54e99226016c8384df99bf237fc0d4538f8aa64e3aa73c58b0b123bdaa72ceb91df5538e64d82c5193953865588aaf01ae244aa0dd41b2479537e4609184a9bb312c79d8c4ca9b742bc31c91eaa9b33134625828d29af44ec48d54d5989625cc62654d3851a0a444964f3b8dc60a4448d527fa4fe3ceaa68c7a10f35533ea1f93b4a99b0ba448e54cb923211742e694c9a3f226648fd52fd8af6117c97e54c788f610fc2bd94aaa98b047c0918ef4a35b46b448854c389aa212484554c1849619c448d54bf922a0ffc3069188a97b06946fb81aaa97724645b6914529732ddc5c65415922a0ffca0a4f7f92222a247bf51a391a22462719d1ff1c66468aa5bc91f09a2422aa5ac9170a9e52ce26e91f0a963217c4329120a95f246422f85911f9552b638c871d1ded52ae38e94a988be45aa896d12b2259529e5c18b852282173c49754a5827236ec120803b293d528e06880d322ce3e9aa50cb9316da2ddaa4fd1ab1de95276207949b89f652661f88f6aa92f3ce49af8efaa92b0d2c496549389f6456aa2ad455124140b69ae91f9205a1d62a48d4491a1d424e0439092a91f25a48df548d888e3beaa45c34d1241522624284831ded4a1e0438f19250d521e7f18754a56b04b495a54859e4a470aa41c58d29032344454547f888218e477b547d80b641826f4c91b122e01441ba904f1bd2413278cc0891e3151e648a836528f151ee9f08f051df151e602191629d5b3ab48f95477917222a2a37c7d928dd51d602d8912a8e7245c8d48947225d51c607981e3034951be33992a8a8db0a3c496546b8cee4eeaa34c84f107d519e0f581a4a8cb211c9e4519581a246528b7c0f101f2470a6f8cf4b1be245baa31c91b22763152a30c2ed05464c6a76ac69f25c63b52a2fc641108e1a7c9738ed59daa3bea948d29703b246bc05787b1252151765998b3502fa060477c4e15834a38540d4545b9e4a3db2a2cc0d101a624b2a2bc0f101f6470a6fac91509aa21248c44dfb9bf637d40d154558c96087c48d4f7f9eea3dfc9ec8a9ca8a73e6c97a5451875647b2a27c7ad0f6e24ba7abc91d117a3d5a9e1c91d2786474a991d14f264548ae7f693bd1ece42ac992922aa4cb3fb49324f3ba77a3fb479d5285a29e4a1291dd14f247543ee99293bd1fda3d9c85590fb1a4140567f69014a48b4c949225101a15644027bdd0ab1ef548969928f67244a2e8a7bcd0ab1ef1494e85592529e5f4c947974f81a64a3e0278ecf67264a3c72923d325248d43d699290ab1ece43d287ecf67264a42ac87e522da64a3d9c9165223a64a3d9c911513d9ece4c94855913d18cd48d67b393252469489e9928f67244d51367b39325244a2e727b7d3251ece3dba7bbd3251ece3dda7bfd3251ece3dfa7bad3251ece3dd290fd3251ece487c5bc524ba492492a91fd14f247d41968a79064a487453c9215103a29e440a91ed14f247949a69de9268a4cf4ef49334f659fda3d92791cfed19863c8aa25d3bd19f551269de8cfca88f11e423e8ef6a88b1edc8c2544392220b9c8ef544188f2) (q (ReplayFast.packedGroup 6 0x5992b3dc7b90f420b62a87c50d09be543ab3cd113240159de22f958eaceb3cdcb30567383e60742b2ed2352cb959c67d684472121593e240964eacdf103c7b5566daa4a103cac0566b8e0a4cdab34c5890b164274a7390af2cc9599e3dc87a105b54a2631c87d32511599631c9288a7df440c9f752db88964b6ab31c7b10c821a5ab0ed06522ae5872b30c8470cda20fab2fc18d1fd9597683793e31edd4ff661b891b185630fc9fe4ea98e0a3aa2b2dc64121193d8eab695bca47318e48464ead8aba159477d4eb79d6e3ab27b3c639251542ae5c1962d170953f62058f3729fa3bda7f6c0f323854b76491829f25b94ef67838efaa2a73adc8a95325a1fa48a2915c6770a2657baac4c7bf2b114746a2a91d0a48f26f485e534f83aa4d3a991c5bb0b724d043738efaac3b40bc82e936ea483490482e4e859d0a58727bfca751efd3dbe7428a751edd50467428a75282158beb1793229cfb3a1453a8e7d248e48aa8a7ce7d1d0a29d4923914f264a4ef47f690ab1ece48e47b150fb9cfa3a1453a924721f548a673e9228a44b29d47429224a4bb39f492e50779cfa41da78eca751e3943f653a8e8521f948b653a8e852459488e53a8e85244548d653a9234a44f29d47429226a89b29d4742944c9eef29d47bb4f7594ea3dd2837ce8520dd487e7428a75243d492e742924aa4933a149248b5716d540beb17902ea0bb58bc82e56599cfa31aab2bce8516a959567428b52aca739f463650118a22211c47a87d10cda404296dc7b125b53aa63418ea89d9f3ef49a54e799cf23eb477d8ecf23a959467d690229fab3f5416b564f92260bfc16b564d85fe0b5a98fc5b9263d592e01e927cac9300f4af04ea98f4223e42409408a27b23e424085eea1eb3a1473e8a7521ea48a4b18913ca7df58bc92193eea7c3441478393e09d4b3a94754908aac8f2e3c5ac922eac8b21242838834ac8722dc043891cac8306cc4964f899f123e2ab1fcfe5256958f67248f42ac7721248225639908e1f4441a563787fa3beab1ac7d127d958063209600ac6703ec07791c2ac6330d4a6a8c36ac5f35fcaa88d809cfb318473e8c610e1a318a73ec91d0546318aa50cb7d294151f6a3e891a9c8b3914839510ba21639f44db869cac5b06ec0db8ef8ac57145408e89169d0b2d240c58b4a9d1b3a3474291d2ac530bc416c56279caa246c207952aac4b524469156238cfe1a1477b562189fa41127c1cf832201587e23f86852939587653a915f122a5174a708f6eac370bfc16d561985fe0b7aa95d52b2695585e15682d6a99b1c9438d8709299a0b7ab03ca752c0d5856a258c42ac2724743d8844b217958462f48b98ac1f19d433d8ef6ac1b247c4239186ac1715fc2c08ef6ac133e440d8940aac0f2a7c7ba5605923a0b6c16b87b30e4a3b0ab01c2ff1225580648e879f1d8557fe77f8ef6abfb3c6404391d2a08b20ec4dd8838a8ff24749e1947f2121439648d90e5208957ee74885d7039140e69509038abf3145c8cb55f7825a04d47d855f585f60b9c16d55f3825204847d855f183ae0624887556985ca55a2af7c40f2bdb11fc96355eb9f162e345d055e983120722af3c847123d579648891af23661e94a024f8ba48e3e2a880d24722013e369238f8ca4a3491c9284f49a48e3d2287ad24721e943f692390fca27b491c89e55e390ce3c9c41f55e180a646aaaefc3a3074e5642aeec3a723c1576e7698ebb1df5520638d9480abb3248c45e870922fd575e489805b2661575649188f70e3645e2a87c7d52a1d4dae5c894a1228a4daaae9c7d522653a6e74d87350e5e3b52882d48b220a3be2a85c917081a542aae8c91926d2264c9b2551b922e1a14a8d55cf966615d459a55cd8c8e1d9481155cb98961bac626547ba20a51eaa72d33529ca462aae4c3a923c1571e39b873522ed57166258c4d1e424e52ae1c5f10bf624baae0c40d0aa6481aaded5bd123956fe7858efaa8f7522ca3d51a5810602ba708ce11234956f6a468faeaadb24743b2956cab77395472c84f70996137cacd55b98a2a13f40e495b783ae2452adac45b242956ce48d918312923c7aad8cc4b212a3132ad7c4cf0b72153c8db55ad92360dec02d9180ab57445c30a8fc6ab534c4498b55a792220764a79c911019a53caad2d1191e6e3c9c48a891703ae482aad1c9230e4a45e2ab1c9230fa223ccab155a18c761de48ea5247975e3a445d65269a4d2491cacf8b28a48f491c5a0559f96662cd45908961163d4d4e9a98920ab3b11f4963559ba51e3c42accc29f25e946e685a88b7237d38c648a8f2d03c6466a949c69b25261a7a716ce2d1c6246e271bce3b1c6e46e27ccc9111f323bd2acbc21923a1565648a85f51be947a648f91e9135e4642ac9c91b00b60bfc8c0559182d6059c496558f888245aaac6c755137a1d5aac5c79529820b62ac4d01b05ad561e41e899f1065561609881d0ab070bfc9a49072ab03245c793907caaff445c8fc557da9de55ee8a18ca4aaf3219c810557783b2072281fc76d207d55d648a854f09a2462aab9d01b05b555c60d594bd1c323e42724ce49122555be04381a4aadb18fc9e1556ba13a5272ab4c2ef1259559e0ec81c8aacb18dc96c5513a3b2544aab1c7112ab555865c181b7170946f648e91b9129e46f2aafc3b123c15576344868b2055556e45b9174aab3) (ReplayFast.packedGroup 6 0x96489b579d92363ef499c840d26953c460928f78a58b4b14788576387525d8a835c99320d55e6e0908fecae53111cb9456f796da24645ac8b1f161a2a1cb03923712225bdc48b4e8b95623a2c5575749888e1da43a456f7adee48bcba45757986e246c6159757187e30848a396f0af3339fc8f95797899a422abcad4f312255e4e2bb931f0b455e46988934aaf1f42d445b916c9f0b3e147b9578d88824232bc5d06b13264bb2bc4ceb922ed52eea5d96c4af0f1ec4b3b869707e63bdabc2c5590ab624babc1cf252cbd5e064d99422aeff39241418feaaefb112422e91d6a0934b744bd9048aef725ec8b65779846653eaba4cf831e7250bcba48ab1155e43b406c8f0b215559963e99664aeef077408b9716ab5356a448b57759eea48dabb9cc432ee33164b2b576f990e4882bb6c29f2ed70ba416c576985520aacb885049853e412291dcd0d1a3e34e491e90651f0a48ec7b95083a0fa481cb3d84df0ac6420ca3f5581922e1a0484e86c12b015d9e02182f123615d961d5808703515d8e1d29458ad3f0eccb4f57618faa162426384db2bf15d7e08b9672a477455c91d8d352ebb3404940557d9e8255f2badd34b1cde4c32baccb3302fe2cd2babd0ff2de2596489d8c371f0d5d565ac8b6d28994b3e46992ceaea726448ea5609ac1206bca0557519f5a4242ba7cf1921215d367328e5f2b7959de23c9676ac832e0c5c290f12c815d2e7c88feaae932c3448a8f83289a4d7cb79d6f31665560626f9580a8f734aca3d8d2ca79b23449e64ead96663ab459a548191e65574a405747a24251fa9d3c2a9274d53f623e8e5329f9547672b8e532a3940e60c88dc120713de60c49566ab4324743d495a0ab7739742c795baa94b36fc6de94a4a4a349447bc4f499e923de2929d25124a549767a492529efb40bc7be4f85a05e3e12b29d65324b95d16b298c80acaf594c63f4f2f9e5e595a934d2692cad3e365d38f8cacab2cfcb2a4e799cf22472b02d0732c09546ea8d891aae871e7c80d87b305b9555eaab8922a1433a44850565bacb62472b57d6af12295ac6b58891caccb1c1cb32556b9caa55aa722c4811c89589e7299626abdf19e4af754758f7e246c80d9475209d536e72b94daa2174ae43f156bd86d25af2a87c5792a1d4b6e96d891cabf7062cafd55ed8cf257b273ace75221550dea1b89169ebb39247ae4f61a8aa3d82b25c1232c955d067f29730ae7f42d48aa891eae7b0a7c176931aae7732a46438c92ac9308f4b24530988be4c22b60c08f2d815ce62e1892ea9bf1ed4a6f57378d5e1d72880c119022a3bd2a26d44d2201592608c9648ae6b18542bb85ee9f132e347c45733990e323a7c5c40f2bfd48969128f8aae63247c423864121155cbe34e89b70d295cb623d847f1ded5cae1768f9b26355ca63b491d4ae4f41bc9185725846642a2b0ed23d24765872b5dc7ef2d755c8e98f91faacb3315cb2c57218906551ab8fc91716424cec87a544591c6212c3039444ae3b50a49d2536f9a1648f468f90651a6640bc9b7571b8fa23fdab8ccab101b22aba9f6c7d127d95c5e0f981d0ad7f2abc06d96beae2b563c77b4e6d9dee39b4ac057139e12571287ed0ed21f95c46a6281c8ae1f406c998570d91f25c2e34196f8a8c73dc46914e8583aa0742b7bca87161a5bdc8378f0b1d093ee67dc91dca9ab5964a6a9462ae1330fcb78570783e25c169a681d0ae0709249f55701974a3e32b7fcd2b220a34b2b5ec2ef2d793dfe7bf9236adfb3cdc857883aadf72cf4b2a56f9906e271c41956f7950e2444586891520de3dbc99f90ecadeb4d347f6555b92461f44aad56f3a27e2cd2b78cc552cb1485622c9214adcf2e34b7356efa46e41bab76c18d031e3bd2b75cf2d00861a5ab74cc7b191d5b9e61f8ba11f1630a2b72c839134620f2b71cd0b2a5a347ca488d331a4648ec69b923d2c395b860d3895303515b7e8378b62a0bb41bc917544998963134a2486f5125d4dbe9b7923b22af455c82e56dd985630fab6dd22f1f055b66a778c29194a30fcb6bcc8f2dab3154b2c8c7aada7312c1448c4ca7fb4ff4b2c565b916e596ab68c6412c195b3e8558f0b292d5b365998b3528ba3c1c756564796c6591ab65cf0b21d9591e5b694bb16ee591ab64cc8f29e15b1e45b88a8ad8b2e847c556c3a0de2d8c5bb56c180f246d2b5fc0dd12595af60f295c8a44f489c880562f9e32423283dd26b292241ecb1756bb8fe23b0ab39c1d7031259cab5cc3fb0d315ade0eb95e8ad6b432448f56b3922e18549cd56b18c8222dc9ac53e19a564f8469656af8a9e13448c756ad91ea1f4495355c1ab82245a94cc05325315aae2839468ad5300ec93e56a7807646aa74dc79f0cee1e6a96ac2f1108e230c96a914b0886583c74d56a5a16a5012914c91f0c82211c461908aa1fb43f487a92292d47451c61056a185e624b2b4fc3a524055a767c39228ad3715e42bd8ef6ad331da48e74e1d838e38740e456979332481ab4ac57d12315a4e456950ca8d319b4a34569188824462b47c4df232d5a3648a83ff109e3782b45c91509fa2124aba556b9ca655aa872c64921c95a2632090bca8471da4a1156778b1659dab43c9150aa60fe48565685a16a480ab2ecb1f2cba245a7dcce751f715a0e0c5858d03ae0722b40c2fd05ca0b6ab3fcf01213a59f623e94471f46))))) (q (q (q (ReplayFast.packedGroup 6 0x183c8b791f4b0533c9448c860f23fa45be2e192c8a8eb3084bea582d9e4a44ba877d24324823e12958c91d0e264ac29f8c2f527e151765998b3528ba24548af891721de60b2c05c58d22f137a60c39420b02f062ca104f158bfa22c478a5225951224444898a9f27b25d52837d607248a2ca4b7d923720de591c5ac8b6d244951f61b293e8acff371c6e48dcb2161536eb0794db1ded5d7668b8d0d1a3e34e49218f852482440cbae8d34abef0ff48f74e45848e3912b1fd3410dde3d1ab34c8572fb1593e0668fa7272a086c8c94e7b8dea39ea6f2c3ff21595906b20828521e14e561499394a0e33bd4b7696c0a09b413c7179180a0eb19b483a5823a22e608abedcfb13009391648f8e45124622dcbed87092a7a2462c03c7ed2311447683b925eb0872154a6f4e45923239144889843123e44747549807062a2482c03c3750312244c02d82ff300e445c30a8131209a0d6c854825f04ce449c8388df104f2578415582a91bca3bd4c1c8920b00f0bfcc0388490a0e593c2fc97db0bde449cb0b96692c7e248288ed11d062a2482b27c3750902244cb2782ff2bee0aac15482db2cfe0c54490567f922611f423c835b215e099caf0967f1de94476c218e4512224474a3e9817222e1854098891300b60bfc6f88de8b02f1c14b3b83750bf2605c3d097db0a0e06242f781310b12602c489901b28ea016c0f9825f04ca49f46f894fb1f2245bc7d8547db0860dd4c17891305fe42a412f947ca23b0dd4240891300b60bfcb27906105b657dc155825f04c244741ad50958b96475a722d7fd1225608613d828130413f560fd9168a8771daca1d5843b086244c48887b1123e215c32083ff20821a547ea85f91d120bfca3e85071c8a4254268852f1d72602485f4e459222476472297289fab24443d885f907fe3a2448f88570c821c3438392bf05fe51f47ea86f10df6111c3959828a8db56448975829b0523bea878cb83170a43c485581b3051651b2c22cebb20d64ba2c21c91f3086248c45b97db0e1254f448c58278bf6609ac21d7fd122561062fa84d52315582685a907eb0436084b044f2188925e4ab69d455212d5d5eb7897572da63c848558f82aea31c1445f87672c0160ee99e967128254a262a9918eacfb3b349c757dbafb623d449154f9917a419a76ac641116e5f6476a83f5251e52da88ed27d21355f6e47c97dab02b1d9cc0a57dbafb60c5449057dbafb64474bfe8912a23b248488e8911048e209c41683752bee0d6c48982ff00b60b6cb33891f29f2099c12f95e11fd63ec4780967ca23b2444123891305fe0b6cb33891f122217e412382a9104e20b41ba95f706b60a7c15688170a0e0bfc02d911d29f2601c133825f2bc23fac7d892891e025bb495a963f3076483c77b8eb908825d42c1fc7b129f160f6b458f62afb7091c48982ff05ad44764888fab07f2447441697dab07742fc7f292b5124160e6a2b983784363be2a0bd4171ded60d6a729190b0671ec41ff9040af77248c45b97bab063247c42b84cb0fb63fdaa9ec9230b1a54f2c17c13106b560b60b88ef8b05721243e8908ab04f1ebcc13571b9fca5c6ac0ac7631f5a0ff4c0a5829b052247ab6bd4ef2dae3292c14c4d122ee3ae4297582791ca22cc8c2551faa3e248ac12ce1703455d4e8338fad2ea5600609a9800b0473c942a08f42b04306e40da8ef8b03f426c1ad581d862a5a7ac0dce1b1f4d55360c6954ca377034c8dd5819a66a4cda73dc6f9125d3eae1fc8fab1cf647bac0bc13106b5605681290acb02747dc8fd89a71231484e0c79212b0230ed41d990a4b01f020c8d9580d848e4c9ab1fcefd07e23ec4b1f9188b01723e4aa3879ab013446c85754b996c252e4b62580786ca4472c02c2ff05ad600e48f8e651cd21344a729176b00304b477a57ff87fe213cb078696affb04c40f98f7aaff71f44a4157f982de05cc77c55cbab8647ba92bcc351236496c92b8c4b189a572c62186e92896525cbfbcb8d1f195fd62e495bf2c595fce2dd90ceaee7512cbb9559b89b6131cacd57f19cc2134cbc957ddac0e5f72bf7c60f23f95fb66fc8ef8afd74d34ac257e9a982412abf3c899112620cab09c9bd2c255f9662c9652a7db19b49f657e39f064514baa57e1aeaa48b48a28f82aa9707ccaa557df8c82247abeed2332df55f6e9d983652fb3190434b57d78c821a827cfcf9f123551e648a81e328f15f5648d8c3522765a72be9d35f285e5bca991c6e526455f4617882d8ad6b4ae4b5a57cf85ce0bf416e57cd8ea25e72be5d5c51e0e56c2be4c7b107e64102a20d11725ed5f06be095bca567144447a92b30bee5104b9a57c7923630dc8a39708a18f583c863576b9f365daabe2cfad0ac64482bdac6150a225ed2be1c7c111a618748bd53a784864e9abe0c63b27855efe45b891eaaef4d34abb57bd83ae4d340e456f792262a7cb7b57bba51e45d2bdcd4971f1f3c148554f7d9efa3e3abccc67711f220da985c91b122e4c2c2069798af6f1d6c4d98758af6b17dc89e57b3a22656127cfcfbd1f3d5ec648c86150aee5e2ab5fd6bf15615ebe4619698af5b103cace569988925a62bd5d3591daa3b0abd4c769087a473a8a9d15323f95e9e6528f64af4b3ce487657a3aaa6310abd0cca71ec95c4eb8995b09f3f10347cf55dd83da5772bc5c91909ba16e4bc5579f84ba) (ReplayFast.packedGroup 6 0x91cb268912af9b445c48b84df0e421c8c793891b0cda219c7a88eb12f9a3f2ab01c2472c993f1648d88671d9d3f7e384891d0e4a1c6c7ef903d122e3ff480f87231e7e1c848158f272d1e137c839901b1f8a1174b01891330ca246c7f3905310ce1854716937e9f8b137cc3290530c2a3f2a716ceb123e1619669f8125122a56ec48f4fdfa07a245c7fe901f09be3c0469f8709123a0d6494a915120a63f8c30a8fdea07b3ff480f8f010e463cfc390902b1a7e2484384891d13861c94098903d049e09441aa929530ca38b4c328d3f207a091c48d8ffd203e3c0494a8355298204c449083730e4240ac384891d13861c947e28f251d4e136c751963d2b6e43647de957f305a3c1c7a1912f1c9238dc9d490cf1172247a71bc91105da01fcaa091e3102238dc69f8251049e0774bd990e29c6f245471b8ef930be462c6fb918eab6f34fc4908373026240f4a60871b048e61947e28f251ffa407c26d963d1d461c848158709123a270c39295b70b7655fc7a18e4923924d2c80d92fb12224ea4867888321c556de7fe901f1f8a136c38d8d3f207a08ec123891b29821c2448e87252b6e34fc4908373026261947e28f251c923d0c0f98912ab6f47249a5901b2a82204497d93f11222626c48f4e2da69a4544ad28fe31c5a56dc7928ddd03a2075c48a8fd9123d56de69f813106e656dc89781f3122556de48e91511a7e4d341b98f3f205656dc48e8081269a0bb46f481d911ea620c71b9558ab6f24447f18d3f2b4a04c479f902b123e56dc75195f903e6244aafcd05303a2075c7ed55b79bba3f64adb81d09c5b454404789129c6f38dc71691a0ac7b246c22e875112263ef40f9963d23913f1669f903d048e3ff480f8f01252a0d54a6087231e7e1c8481589210e1224744e18fc5122a57e47f192b6abf33774afc84cd123d57e669f81312bf2465c412891b038e37ac8fd90d92696472c724970eb0cb34fc81e8ffd203e3c0494a872120561c2448e84df122645449db8fe330c95f3622e97cca07b34fc38d8725207a247c489964d276e404448d503d8e122474392871b1a7e4bd449087231ffa407c39089c31f2a41cc16c82eb05c640f40f98912a07b244c69f82d927e2406c098964d06023f9c48d903d1236244469f813106e63cfc81588251042204442e8863276a626448f959b1e2a4abc74885f32b0a06248be88ab20ea404c49783fb091e51a49cc52af9e2a246c957946d1e4a465c7f2975f03ae45f445587f9277e60a4809546d923651cc7a1946d02da392478991c920263ef425791f4a07b40f49da582db05a47eac4dcfbd0cda5ae498253db930e1a6a81ecf3f11ea3cdcb30891ea8d31db478752afa55e132c792985502da51cac4cc91b122224547ed85f907fe4bc42628fff1f9e3a7e74f845d0ead3ff638d8d3f0e12247439187250e42244c7ca8ffd1a7e1c94384891d0e36244c7ca867b1dfa24844e18247049e0d6448d989912220fcca348e49081e245c0f99437252a40f49ed4ffda5ea0b64b26907327e2406c7fe891703e604c4c4d90529ffb3ff448d589b92220fcc48d867b11ea3cdcace891f0fa2211c7ff883ea7b707cc69f93b7269a23d40e881d7122a5aac3e8891ea07b34fc123891b123a1c94410881d10221acc7ff869b0f7240149db80810b1a620c8f65469b13224444898d3f06b21c8c3909469122e4ed4acec67b1e6e5672a34cd3f0e4a244cc4c891107e6091c48d8359049e19ec77e872313861c844338f272f5a478caa0875127e251a4a6493b7269a414c0e491171d2240f49ed54699122225cb4194691229626669f824712361c94384891d05da55047fe8d3f1226093c77e891703e65faa7fec40f10ce3ff2871cd3f10422074871891eafd70764bf54ddda22e3f2a897d12f1bba3d0ac11d823312f25648ce589588ba5632c49d34b1cd64c32c48c2ed2c31621ec438922aa53246c1bd805b2a5256b2a18d4311de9623e3e89644b11b24542fc84f921c1622e48a84f92ae9622649188f70e36621ea9e89c9284d62169478922a00322e48bf54b7a96e40048c3535b8a0e4d6ac41d0b5075645f2c40c847216d5bbe58f8917122a2c2c8af96ee9c2338448ff556f83b20eac0c4956eb0ff327464d85ff0c0a61eac3ec1890756385275aceb91d6a3cf2b69d6d30eb161ee3b78775125d61e67da88d124015e96bf097a51f0561de8a18c72ab2f084cacb5285a5024a12c3ac7bf2045403ea43900eb0e7329ca7754778b0651dac38c373124161be8ec938eb0db245c77c929f1c1e51cac35cef91f22086cad94dff810a37fcb70586983c655bac33c917253e3be407e9472b0cb18547e552eb811e4baac31c07f235937de748938aaa5325b48c94f478c82416e423905aac7f58fc3768f469fa33bd47e8943f2a5151b648b811728d9523e48e948f238137fe48e8dff291e37dac30cb6112322df49b54df79bfe37dc8e0563b9e5658eac2fc55702e2245ac2ed4c10cee41ca6f6cded05ad616e72a959aada35b4448f5859a98258e28b1cfe51d223cb428f9162a1df34dc91e90eeb0af245427c9392b0ab0ffc42b852eb0a70bb4a7d5851909220d2aebc91305fe575ac27c7b12e913a567478e95239d61363d982ed2f5554d63709534a89b2dbca26584b9dea4a54af0584992262a7c9ec9234b08f24443d88e88a3eb)) (q (ReplayFast.packedGroup 6 0x4ec648a83ff27614ca67318e5f122a4e3c1fe90acac6f2454b1b9328b13b1c24a30891caefb4c7c7d6977d1df547d6a6086770cda42a448d4f1388ba1da43b053bda7024ef4a2e53f583124fd2c14d09d10714efe0ef91e0a54f42bc9534ddd8fa23772a36c6472b1951a648b88672b814ca648a84fd271e4ca283acff51e0a4422957c915123e135442490d9223260d2c4cd1170c2a072ab87cfad0c8e1c14c3a4deba03e520a95bc365256d41b6aa888d120d94ade11a93e6abf356ec77b5559810e61f26eec8b922e1472685796609bef01ec04791b4a9eb0944a7a50e3847658a2bd9c92322265dea9d4c9af0d3938de0eb9704a25f09447cd582d85fa0b8c16e557f8f3e5f6286cc91f09aa212476955b7a3a64f0c78c91b0ac7b17ac2f191709d4f24440ec91dea80f501c77c537fa98a4452716c3ef08163daac32c18b30c95dbea77976f194d61961c99178af9b091c7b755158a0a4aeabc0c45d0ed2234438497812a295b1e46896c6a1671a04b32577b92465dec85956c78e121f44b63548fa24261eca474fdf8f620ffc42b97d6a07b245495f91889edf0a7cc2953dba7b61a7ab2ed6072cb95046a088f6f122945be48e8e5f1cca3eb438491d2b0974d7c48c4f2f9e5e2ccc9348f81161a2c2c4af8b34b09b0bc4c265815b02a245276aced5123d4b5696a891cac9f593c48d57c1923a1ec4be04fab9f562452ba9d75312395c1e0e99706b0036004c2552f1a5e22452babd757123560eec1d891cb013271cc045803b00624527cfce611f3d5fc673497f0ab031afcac053cd8e364f32a7ece5729f942263df9088ab3b394cace4ef39de645bab10c8672c41616612398589e2b1edc78a58459d5e6112c0ed81d12455ad618a96b4af5b143cbd655dd85ee5772bb3d76712214c263859308a0934124491579589025e52b4fd69f12455ca6b94891caf535ea448e5699ad322472bd7d7af12395ed62bb97b4ae9b399cba6573f87565cfab00d601123941b6491906d240145c6491917d138645c2a64d4c91231418e8318922a0d7246483591fcb04f216cc135751aea22472952c2492549610e3059842afeb1734bfa5445916a51129d3c31d274d59de3859676a07336f481c57d5a7e24842884d10919355d7611d976ca4e3372c6e3945cac8f37446e6945caa5713f48654e2b80864a72712ce251c5647fa93dcf2d23613da642784fd20953d363e898809bb738ac6ed8f4c9eb3621c48c50db831642d4442916c9f6b3ed486d588b8bf2622a9bdc85511624dea7b2c18b1f6a222c900580bb016248aabdd57b1ec95ce67848ff49ff3134479e56ef917e2304497565dacba5bba74ecfe501e63b429bdc60b230959ce49196ed25b93c3e74885f903994b1626c84c725894fbe6998d6b27dd50de94a9598aabf0d8caaf4fff9ffe246271fd005123a021c8f68ffd923e1f44c414fdd922a213c1ff8fdca113406c16e5109993a538c8844fcb817202ba7ffcfff03ae3f2aaf1d12b23853f2e69f871b1ffe247c384891d0e4a04947e595e3122e244c0f981d121123ff469f871b28aa578c48b95930e461c8479b87d111ea5984353885d10c61b0c49087251fce07cc384891d1f2a3ffc0928e3f0e961d4c3a789c32b3a50dcacd8f0f0c1e59cc0c3937b1a7e049442387d12ce6061c8be9295116222ac828892f0962626a9bdd17d252a22c49bd4f0f9a7e211c71f8f0f030e47e494a8e9d1ff13c3e3e888f52cc221744318d3f024a211c3e88e3f2ce6061c8be91f9252a22c4455905131363c3cb9c508992220bb497a824f21113fe6828989aa6f722ac828937aabc734fc392871b2022246cb0189129f9734fc7ff81250e3638fc48f8ffd0ea61d3c39189c30e4a1c840e5911723f23f2caf18d3f1ffe04940e581f31225578e48b84df1dee583c4899117108e1f4469f96032a3a246c2e185cb10ce4e44af18ff92c4d38fe0929682ab27246c1239592a1e7245c0f990f2a87b445c9d14fff8e12247438d8fff12221c9469f946125ea0944127943d1f2a4bec17689151c7e1c2448e871b1ffe24443928d3f25ea0944127943d1d924bea71fcfbf03b2021c9a68e3f271646c46ef81d11eb239440248f6924f53b264888fbf03b24d3405d81d09fff1c843918915123e1c9438d8ffd1ffe3bdcb078ec90fa234fc47a959d254e244c361960312353b267fe8915109e0ffc39187210e4a1c6c384891d0ea6247c7ff960f1a7e3e5476487d10e9654ac26a8913173230845858f8124d249245ac8b65249a497468b8ffd122a213c1ff87230e421c9438d8709123e3ffcb078ec90fa21d2c64e8c87196231cc69f93b72c06245c58f891b186a457c9be8b292276578cb7d9497153e496c44998611eea41dc6b597012dde497ca25964718865b1462c8c292cae30fc64996f1195231eca968c8f1e463294a778f711a4649c4bae927f24425f547c18b6d245d425648a86031be954ae48a91192c1e3bdc1ff884f1a7e3f4c8c7860b0c02244c9db9603122e246c207938f2bc6219cab5952b11d6121c244909520253ffe48a8d3f2b76132c48b8fdb276e244a764cec91d961a6aac9c3752b254b1e23e92c707e63ffaacdc7230e42566c80f54379e0250dc77b94471c924b1aa1ed43d25e93ff639187211ffa40ac80f8f3f207a245c793968f1fbe5f3438d8d3f0e4a) (q (ReplayFast.packedGroup 6 0x1a5cbc397c907ea3a5448857879dee4214bc390130dbe1b74aa88f2d253a570c26885692316597c79289190b165fbabc3c9112f0e2462c62d34d2ace072448881d731893a56796929c9dcb1abc3af5893aaa2190448d869f31261cb477b97b708be2462badc91b0dc25d6a886c8f50476091c1a8835906aa09441278827102e2084417882d221a08ec123891b0dc2093c12888f512465bb41aa96730c820d441ac8827102e20bc41696651dca179474a96650dc2248cb7696730c82554497c8fbd1f5a637c746891132a20ab48458ea51dee654c8208f6b0f661aa4908845d12314846aa892110ead3a569008fb1055a3c0497c8fbd1f5a5eac74a97a90d223bdc7b586a92e6d3b963208827102e4be441397310476091c48d8fbd04a2093c1aa88f52ce6248cb7686e11f5a637c488882d2cca23a4478864106b2209c40b8821105e3f9477288e911e2091c48d835106b20d4c417882d2aa22464779845d2f6e47ec8fc94c90e163c9475191170bbe3bdc7a18e491ed65454ca74ee5a4023ec41568f0123863a54bd497ab230e3c94bdb86911dca404c8ad92b51241456e77b891722b61844736510da61a19049ed89111e5a248cb76910d1f624a7495e908b1fca578c49052bda1164af47f291630a4265548f8510da61a19049ed89111e5a1a7c48d905921164be4ca9910d1f76132caa8891b1f5a5d0c7d197b7260e4ce2caad2b51241654e79683f52219654674a97b6b29f3cb4886594d9f46613aa39c9172b22046ca39594b8e4a248a6f9c6830e3e0a7c6f9879ab29312040e34f539b8236ec7cd8f52b28f0eac7c3c31507415966b7896592c623e1aca2c2f129f545a6182837722d1650e7c19941a4e2573cb67593fa0ca3e127abc91d0e123d5aa43d4872bad64f64918723310d64ee48b81f320a564e6b4d8918b26f521c8da518f90ae448a8c6d18d231d64d645c977aafdf246477997ef202547861d881e505d64782851c23b06b54716346869323893fb61928feca17323448159178a347468c85c53c5a78a428aa85d5c11332542a81ec9151cae394c42b83f5207964ce74885f5039964c617f829f05c164be2e48918b25b091c854592ba6a60dccb7c5929922a212479e5927855a1c248b655458f625512c4bd8971e85649661b891b24aa496cb51944ab2475304c4050efa92243bac90d3951fd5647e08b93b4b2330eacc8c891eb23b033cc8dc03f015d646642397d912395fae0f997eab22f0bc4119961aa0c3045c7f0569391925a4a717c7d121a156b648d82ff2b59469606691a4ab27246cac9824705fe016c7179060b22b245c58f915f3209644ec309700a6d724649b58b6d16f5576eaed90be9d0f211c31b8e86b0df61bc856571183ae5c42c88d3f126353a160f88e84b21f0dac1b7892ca59b22dc48f565dacba48bac23c91107fe17e4c1f98472c1d582eb0592cca2130acc15881a49e1b39ec78694d2a2573c94895907cae735ce488452c9922a0fc48f7587bb0f6326a951c91d054e4a8aaa6c31f2a993b9e17682d8a4b30eac48f90b31239495692a92592c62310a91bd607246d5fc62fb844b11865fc2779c6df0dba3bcc77392c89e733ce49af9908af3b246c336979cb21b11f423c9524b217246c3369338b2133ef4b5c9398b14f23e4c785535aa6a1b841fd98a6a64f53043368677264e246ac83d29505ad534638294d0b20b2ca4b7d52c5ad6a248272cce551cb239742c992c4ab6f247476187b32b6d640e9a49890a1273c648495901824a5a0c48c58ff8306155c48a58fd924623d4c0558fb923a1c14761554587fe5512a89c677122a213ca89570b90ce5c2ac7cc14702c563de5bd8b909bcb213c6f258f5ae325b3ac79d0af30a163c633b9880ab5f1374ad756dbacba5b6ab84c91b186a44ecb8458ef8f7e4cdaa89c9110f460ffcb4692f12a2563b642e860f125d63ae45b9356a1e743ccc3358e996662cd42b08567125d4ef6ae793bcb11f23d4c4758e78b1a45f2c72d0b52c8647b2801c8492005638e48f88b72da1637638298dd123963868af8914b1bf247422386410f625ca485e870d2f1d521676b93daa3e347c49079484b1bb1c6c38f92deab5b246c10e95aca9bf23a42fe94deb1af17e4c6b58b1b1622452c6dc8f51245636673991caaff723d4bfd58d78a0e44f2c6acfe501e64622c69c491091a4242c68c04f2325633e85a98aeb19b245c07f837b1e854d1e8a19346b19753041279638b19323d4b1c5571a16a55c2c63c3f32cc5622ec458914b18b60fc48a58c382da15b448a5741835206b485a9740b183245442483f1207962feb078f4ca30b23dc42285fd0f4e22c48c258bd923630dcae2925aa9db13542974ddd9bba248a710ce2129d961eec3d8c9c9faf1ec47eb58bb922a4afcc5cc85709aa5052c5bd2f11df562d6348868f23115b2ea7093812d965172c59c37b124162c61ff9188b15f55444689202b15b0fccaa158ab90ae45da84bc91b1df24e5410d9096a947528c1a1834928b162a677b93f92f595196a32891eb14f26bc34c560d8cee58e2877cd2324da43ba8c6c99d2319557e17b955ea20b4414b064e2b9c562452860cdcf1ba2246c11a8f9104360dc4ad94e93a3fa3a4c89c50579d721a5482b90c0b14b482c48b58a3917213543e89730b1430bb49c5589fa69a559ab34c3f52cd1) (ReplayFast.packedGroup 6 0x20cace2d00528a1632633698c8b38737146e194292ed5433e8678efab3831eb436e8698a06f1ee41769036b37f1204cdf54f9923a1c24a7c59bf91ee6662cdec847215e20d2cdbd9b71fe94f3645c93cc9fab0ed41808fd4a57f245442484d52266574c3e992beb3775e8ca0159b9a70243b2737cc2933055b2eb6f96cb246539c67388e6f2159505eb6f9726a57f245495f9416b36f15acc3d59b59e125712cd9c91509aa3f6a8ddc2472375660e8b19982af2f247c46187131e5242bcbcb59b189aa6152ccac6693329666638d99989be71efc6f9517b8f8645eacbbcb1f122e47c491a9976acaf0a7c1749778b2d765ac6855403aee2500cb2b50ef9926498465492652a5a43bacd7cb5932d94f461fe93d0b35b1c1483355f7876a0ecc4965575922a215caba938f2bee3beac07c911019a603aa28c08728a153e6a7c891cb357244488f91b3201e3cb4bec59a9ac1e550acd3d4e128b9669628b8834b16f637c5ac9860aa8b2454aa298b6b34742d4bbd59a1922a213cb4359619c926582ccfc9232dda4122c55d8ab123d667678c849d201d615ec2b8914ad6713e4b5958578bea615accdd3f105b54f0609893c0a06f476481b59998f464af287fcc2b21fd665e737869ab2e365c448d51a79242469c4bd91a0b04b0ecc1d28f869c37386cc124e0d86f63832bb3d767122164d685a9934b32b18dc94559938f62596ac11d1f92992608c8fd599184765f42cc7d3d91e3a659cbfb818916ee5ddc5859232b31b34ac4058d2ca9af248c80f9886ab8b5714a6b542792461c84a13598bafca58c4b295989ac0e64545865987a2be6616bba905ca3e32c7c8f853bda77a4172cc1d7712cae58c6b188c3e9e3f3c7c4b89192b303614448f597f824a075c0e8597d923a1c5cbc6597ba4465a72cbcce910bea07226e9c1391ba565deb6f93e3246556b648d8dc51b864d24ad6559f923a3ca484851bba9824d6a71dce3b2375581eb0396fb2caa567c91b597583e6071ac4bd897122d65ce82e8f88a197480448f92b9219565c63df98d8b143021cc50596f9f06517482e596dae4e655cb62596ba9de41d46524e0d922e016c0f98e0cb2d348dc58581d720c2244acb3d6fb270e3dd2cb2d05d270e48bacb1d35306ea20ea883c857220d474e48e88c323a5658602d907c9d7b3af449757c58ece5e14be2595f86ba549ac20d84112296576b809924a377459c71c91baa763180c9d8595ba46e4172991d323263d6566320879f0d3d655e5b6905ca273246430a9138a60f117c48c574387fe1e8c34c4fbb96ee5fda7bacf752df65954acf9774a3e3654c5949655322a2c34bba5613ac262472beec9151616457cbee5955923e2454aca94ff25b70fd485756138c82230cb0992dab227492cc89515ba462630492698df22b53c76ca98f1cacaf316cb2b574598b65d12b29cc5b2ca5495662c9744aaa7554c92a5163aaa63112a25d44b24a93e365c78f8cad8b2e3cb624f2f9e5e2d92af1cf2f16cd49267979248a4d349a45b258c1a4d22d9a918d26924915046a089230a45f50449175233a8222d8ab03d60724654916b0392449eeb3dd491952d585da4b52729ce533181501ea03891aa17342e449156d3af6e5b4ac2dc58f30b53eae7d58910a59723dc96558918cee6242b44d6891239648e1239922a17f062485f550baa16245ab49d6931245651611999449fdb04847f6512b81fe44aac72c8b731c9400e3e89002ae1f39a4b87589d8e366272aafc1e92abd53f60f989129f3f397c7cf4e559caa53f2772d4c11dc956d638595b4a3af11748eb53c5a78a244272cc7db1cb1619695c9864ab3b395cace5845b08a2462bd6c66f2f594c262bd9308a43f244c54f93d9243d4af63359408a5fb1c8c97e5913a49a644a736c59b0b323b428add7011e91644ec898f48b29f13f442788f30cee20d2a8ac86721915cde11d82daa4231444b8559539eea4912ca8d0af22653a3647a87d12265637e48c8b6d228a63dabf7d01f284d462e7d380aea31b463448a544daa8e20fa80bc1d7202d5d9e0ee9766a447488ca264ee5a6a60d4c825500f92224a5c8ef5823922e445c7929822a71b0bc411d82dab1b363649c64e95810e0eac74a4f4b9e96406c8074e95831a51c2a26d7e32899646eab09074b12353043369891123561a6c3481e301ea3be47d3991aaf0f021ca384e7d9c3641fa74cce8f1d3247e29d4cfbd2752642287dd0fb1cfa34d2942d28522ad519e7f28f190b3a519ac49ce4512395a264619688aeb73cb40219188a3ef246448b992f273a137472491f71fc6410ab3cd6791245599649181892411618ec318910b1b363648f151d7889216ec3b491d6a3b324441ff91d8a91734ac696880d29162ccc59a9271277a4f8448a85652676245aa6ad7c729aa5bc285fc18b278e246275cceb11d7242fa886d2f92f556316416823b049e09441ac98c504761904123891b06a20d641aa8251049e205c410882f105a23d447888e9124659ccb76910d216a22fcbc792091f620ab4b328f012eb6624c36d978711d2443445f8247123608ec478882d1042205c1aa88f51246093c12896ed216a4824bc782ad2cca3ec4780989320261b6caa886910e5a5edc74a845f12313a5677b89190c1e11744908e950d523b9274ac817104220bc4168f6b21861764c6a92b4af0f)))) (q (q (ReplayFast.packedGroup 6 0x4b3e30b92ceaf27219cbce5331a47e4cc29c3d387320956fe8ab8f7cb38b3dccce25477a2ae3e12b90d7212956551a95fcc8f286e5b5278ecf75270e3c72caad25f268a4994caa59359ee634dcce2d9c51f0961069379840ab2b48fcaca513788f24bf2ce2d23d22ad3f0e9208f84b3bf30d448d913b24b54cc67be8d3724d94116932952d24d65894c20d23f1a6e56567c2926da47a490280acca520294a069408d349ee33dc493650d99ee23492a48d49124d9616e64a8caaa4c7324c931524f992632aa918d231249d4926924924ea497492c927524da4624932729d249249940be925924ca47f35ac91f52439ad6490a920cd6b24813dce6b6923ea0cb35b492151579ada4902a77cf1922d559569f8878905b9453e8a78f2f1f022ca491b965516c25284b8096152ee2324c654952d2922348c5bb95eb185230fcb788c7b191e3294a778d0b1a3e34e4881915724924934929944b20ee497c932926f20ca3dcc8178d96a06f0ba481b59e7b3ce2472b7acdbd2de93c8672f8f20ae3b36ecb8e4df3890237cabf7d7ef12455f163b197c49caf395c72956cb9eea5b2a772cee512395f5e33b97d6a79b15f49e659b18c0666c2a28d4511239664ecc9891c9c1b383448b4e5d9cba616aa4cc47d29315aceb5989169ba709346e95411a46650428f0c36323c13fb60c68fecae1f398cb874e558d0e3952cddd9bb2bbd48ceb0392329bcb379448a56fb83b26282977c84f25dd4c5633693151df5674e11e99d2a62b3ef498a5025993632747fa877520493c7678e96faa7934be49e45505a24256dacf1c1a133554cd6ce593352ebe244acf4d4372de14cd648a85f510921354283933533d2230c48c8f2133c6541486c59bd8cee66f2a82c8c3122a21242fa84d50a0e4cd4a8259e9923a678e490891933c6672c14f82ed33d20dec48a85072b2a3cb442498410aee5cf49e6904512260bfc02d98531faa53a499882430492034c05999b32f325ecccef83a3074e3f0acf4c91533d24ae442485f509aa141c99a99c5118643647908918b38b672ccf492b9123a0bb414f99c53396248448a891d053e141caca91373269671648e891510921354ce2908aa26f065cc5055dda7e20bc4b3459e99236678c48c99e92bba44dcb3b92bea26f24542fa99e30a0e2464cf4891b22665774461884909aa4cd4a8289150a0e565479682ed010e076489b55ddb3c6672c48d8915123a0a7c74692deb3d367a44618919122a21242fa84d50a0e4cd4aca95dd28ee112c24f97f12b7e5e4aa3bc9150bea212426a8507266a67a448c88c31e4223c4474857712366104a3b93091642219c30a85370aaa4e3c83599c90c8e4c8c3de91c6a61351dc48c99e92bba24542fa884909aa141c99a88c31e42246c85995951e5a17b49848fcf122a67a448c8b0b153e2db48a2891327b221242fa84d50a0e4cd44618f212b4e244ccf1891512363a34cf48919190e2c2c7c08a9f1eea6304c6f8b6d2462451492799cb1512663c92895dd18e221242fa84d50a0e4cd44618f212826610447488f1336e23e46588d171ada34fc68090ee9f9f40f433686411dee5d847d68f331f9e4a5caa0870d03b256daad3cf75151248cc5bb8f89245a569c71f55ddb3c6245448d8e8d0a0e5774aca59e9b3c6672c48e8915053e246c74692deb36f3fd42b499b6ae133084b8459e78ed21124bd796890e1a6442cf2d4c10cd60b62cf1c9132ffa672aadfcfad2b7d3c867338f20abbb577496e59c9923215dcce459e1876a07ec8b4560b8f466422990d4ad26423bda822c51111f2245442498410a7a14e482296f90fa61f5434597212c15677e0df8087226d677622f8754b3b750dcb9c53918c2e4e427ddc91916da45147dd59d987fe401c34c5513922212042839512a9331414a4c57739842246c61a913b2ee54ef69de8f82ae1330a4b845797868624b2958c91f2562247432088c30f3e211c8579797221956fe31f90bca7034e04ae795beae8b31ec7c193fca1031f4c8405631a4aa58c4ba259d7956212d455750efaaa6577c83b90eeac670c7cb1959d58a22219cb7c59d3b386667ace8c04d2039577e61a891b2f46577aa6acc2b187e5352ce7cb85325e2e0a74dcdd11b9e5712a1bce5f1cc256c2813ce671cd256c2a39cdc71b925712ac8c91d1f5a3b92aefd13b2ee151dea3b99cb9246160cce54e3fa70256feadf945ca8ef0624a3b55dd832e6282717c8f51c5d6556a96907b9ada41eabebc8470f3e5f5abbbc6a50d665be2a3bd477124139c694b82d8b32f1e7cc7d4e739ce6665aa3bd4771231541681e90af08863b943b29792a8ef51dc32088c32a0a39c44889777122539c648a8e710a0e1c2ccaa4ee588861c2c8e75505922254148244e718c82230c42389150bea141c738980332aa3eb422191d2a8ef2444a829049123954162bb88471c9223d446893cd11721f44a829477123a1c94391872105da3cdcb9e959912363b9480898c906a20d644898fd52bba38fccaa55ddaf9e0c54aee95df07420eccac89472abbf0e8caef9473a8e6407407f90271f2650da7d2cfa508ba3ea2c1acfad2f6d436648f89150a0e212426a90d93069661648a8b0b27026612794cf291d3567363d19910acb3596463d59679652659ace5c8f51bb967269a0906aa19f3c94c4b531fa63e433ace3c5e30bd2) (ReplayFast.packedGroup 6 0x245448d98d910ce247c3e8952b29825f8c48e82e905b21c9479a99dd8d021a1c48b84fd10ce2464add950b2056234484e845f33ba3b34bdb94c90d763a8475b8efab1b32464bf1891d04760ba448f891b12225d74b9b82d920363d4c392829d286a414c88b87d11e2e20b4343868121713c5e48c88d1122a246c48b88670fa2212427e957928d23c5c9a1939b11c63becc6c845d1dd21924bdb902b2bf61dcc3b6904725915f8ebf1891f122e246c43393ed11c623ac806866d108e412c48a89190a2a075c0e4818b3132246448d866d10ce66544688f2708be52bca64853f1de64d2aab2cd1724dd57e6b0f95f8afc7246c48c891f122e2344bf1871b0f7e6654ab295f1024a075c33589110f4654d4c8098991dd240cc22f8f2711a21c6ccca866b2bde3bdc947968f1cba45fc3fb960aaacb246448d97e30cd6247c48887a32a6a245c48a885707fe587cadd9565275e67bc77b8efb09a25abc26e8ed11e563a4448c9899295d4d3e84c990f06b55f8e489891d2fc6478409281d7123232c46808c73150e49145ac9269331261845cc97012ee6644ccef907712362d8458f89172be264040e4934f039662640c3818503ee4a54839901b12420bf405d9495153e2abc91a97d32e1231ec99c8d01196231cc543924516b249a4cc4986117325c04bb9991333be41dc48e97e303ae04940e48185030e4a548398c8724c649948f081cb03ee4d3c48c891712420bf4a4a8b61163e2a7c05d8aaf246a5f4cb848c7b191e616ca96949111a26404af884fd2dee51d491098731a16436469b92431f0a490491e8fff27714ce6336891911a2246c48b8d17336e3ffc433937d1dd24d9499c57e39226247c48c8917122a56ec48883ff10ae247448d97e3027204dc7cd99f711a22484a60866f27f24144ac4901f1dfe117c8208755286a54ec8e859f7996231cc5438b5933122e645b08b1f161648dc48b891522be65b4b848c7b16da4174488891b123e2464bf1851533ee3e0ca3a8f4107fe215cb5799f5231e399c8768d012276308461a8c871fea65bc6858a9f21f6345c8a7523b9a2e48eabf1cc7316b22a1ccc48b6117322c7c5859237122e24548af996d2e1231ec5b6905d123e24646588d01123a414c88b97e320a6245c48a891f1d2213f488b8919122e2454add891107fe247448d91ef22465304334866f27f241cc815901b205a234480f845f2cf9448e48a8857122e2444b4383ff23de3b44891891aafc707240c58187030a4a54839901b0176321c54f8aaf191e5f8ca3a922130e6342c27e891911a2245c48a95bb12220ffc42b891b2d5e67fc33793f9205a407c22f87551d9a1ae481859ff922224541ff891710ae5abc643891922be2c2c5b6891b2276308461a8b1f150e67d4cfb8ff521f6345c8a75031ab823bea9ddc40f2055448e48883ff10ae134489199c10aaa154448c88670fa24eec47588e3208e40c42e5845d207e532444897b6b1372464336884710ce412c289850d205a6654c4d8f2709ba52ba816ce671cbe2464468901f08ba3ba44d9902cb3fb43b491759fb8cd6219c47993bab3df56eccf759f5881a67d2cfcc2fd05b567d648a83ff2a6a43842a986e133e967de48a83ff10ae5abc9af8f3922463ef420690e10aa667d624991ccb3e7103ca4c510f83ae443acf8d26318e666dc8228c7b268a5bc4a399738b3df40a477b59ed99624112cf5ca9f1c7f2d647c198f5244543be779906aa84b3fc4a1259b7990e498c647985b20895f4e5b68b77123257acbe9996cb3134914cc4532d924615f4491871b11a24cb2c9fc92311a264faaecc92311a25762c9fc70922e549b668f8f7d1a7249b29f7d49127dd67460b481f333a14c267969662a66b4cd498490f712253e66bd199c8a9cb50fc9da56dfa2324342984d33526124ed448958418fa26142c3fc9150c06379276fc47b29a13b4e23f94d0a3d35354b84548791a21b2c3629486b1471c8c3909415ac1e4fdac15d005123e135445c982aaa931f446ee954930a1677646899dca6134c24491941511e604cc098960d123d545ea8b8922a82b2454427812f02564c2449194150cda246c48f84d50fa23fdcb95891ca82b4cd46588915109e04c469f812f025604cc5858f812612248c5cc904b282a308448f8d0109aa628c45c87d12c7247a4769891d18e623ac76f8d172e56581c48d8c353182403489d924d1642497491b925b20ee61fc64398df2e025dcc9319265268a54b4b12984124de522c91f96df1f0a52ec9209709247a31ec647996ab0ff245464d8c9d30fe1ddca725415922a213c097812b02664c24491891f09aa1f447fb891d03b20bc448a84d5282a514c12e82391f3164d669f9934a47749bc91d5285a8e65b5a881d103250a64fa9c3d3872c0d663e69f923cb2cb6414a5c5477a20651dacd3d05d334e6592a61c77728f54b6e6809374a9ff2454a7f92db2985569e857891ea6c719b49b15477a0ca51da8e3cc35238d3f3e433952aa38f5c24ce2cc8733764d14a968f2318f66712cc0d2b933014c8e1fa969a9f93484c05a8fc8a4ab44ec92a59c9a2765f92ce2cd01190e345c647985b2a5a5894937996b33894c2699a93f4b2d7345c4908d371a7234ac696933d1a3e0d3ccb5596f98e62474a78987319363274a719221058665bca3a5335a66a247a8e8d00523a1)) (q (ReplayFast.packedGroup 6 0x248418a98330312412411d967b05560aa4a1a90192d75672648d891921063fcc49199d32be224549dd8189123e245c490981d062a30d4543924516b249a4cc4986117325c045b08b1f161648dc8af996d2f46644ccef99c9122267acc19914319625d7411d8c71190e5a04aef925f268a54b47918d171c3a248caf88b0b246e2d640c48b6d20ba08ecb408c872eba31c4658981d062a450c5cc9617324e340418083a92c4a5594cee8d3728ee34cc68f8d0b29e2323c63d94d5153e38fa70ed67b05560aa4a1a95e9038e38740ed81f7214a428ab5dd68b2ce359c477d567b922e24549dd84fd30f25624b3d93370a9e5aeaceed0c533ba5252ce9c91f248a2d64934998930c2420c5cc970132263fcc491818933d6246c5b08b1f122e244448c892133a667ac7f99083123e2464488891b1246245c433818903ae072428a91c72e1623bc473970f0d061c143d0892120925da497b977b222e42d4ad495bd09ba3d442ac855b22425802ce9c9151616457c9dd884909fa48dccb699d30f425c2cb0f962111ce23bc85787d508824124acf87630ece3eb4bc297e2b3a7450c6438c352f46677c48d99c924be2454c1989211a7e32c4ce98c712bbe345cce294d516da646c6809954a38f2d64cc48b611222246ccf58ff31246420c5b68b770312075c48f8919190e248469f9143248a49a45cc991330c25c04cef8cb120925da4638907724be471c7f989232106062448c892103ae5da4bbd83a91a0249145ac926933122e64c8998612e02677c8248c7120ee4bdc0f881f7196267ac6438d3f22860bf4a4a8a9f1dbe577c68b9954a38f449c16b82dd29824fc44238f392bd6471a841c911123667ac48f9083122e2464bd6d6770c2a1ec4bd688670a2242cc78d91c929ce62a447488f109be43ba841c9172106246c48c891f122267acb3b90b3122a13e42fc8fd3099662a2841cff31246244448d99eb1d525af4841823b06ca248418a8913224a607409296811d0a428ec8790a2a24b3fcc0c48922a107244448b891b123e67ac48c967721053b7e5ac8a8733122d845b68b77163e245c76f8910a107144443397ad1c3d541ea859336aaf3655c7c651b7aada3beacadc9151616457ccad51e9a3d231ea7f9cff333d6246448f88f50b1a5b1a7f9cff3122e246c48c91b727762454abc891133d6075c47188eb123e22dca8385150a1a144c0e49439217d541e48b891b277624540eb840d1cc2219c45b950729821a043438709217e5cdc97b91172ed2420aa83c91b2776245448b88670e1242fca8395a8a777245c43384fd2a1546de8db8911122e246ccf581d71232219c48f88b71fe61c24ab690b3217e072497b8515222e5e0477d95d127763aaa8dbc919236e247c3e889171236219c48899eb116e3fcc48a95bb09fa54ac84e871711a255b422f97b72f023eb49c797e2a36f67ac48f91b7123222dcc8095f10e124f1a8dbc917123655e448a8919236e449488b84fd28d22452892c915122e414c28a88212a1546de7f98917122a67ac488891f116e246cc19823b0e1255b448c88d1236e599cbc0901b25fe4e3c2689125222e13f49cd5125a0a61454c9451b7916e2454384956d11a2245cba68f63271e13f4b5dc91509a2245c26e939b1e7a1874309885510a24484bdb96bb0b4e46daabcc91f33d6246c48b89192af2219c3e893a5122a5b1c2c8858f224a5a0aabcc91933d6247c45b9579320257c4c9f5579923e1f4448b891b123e245448c95bb33d622dc38488d1115216443e8909d109255e2c4dc13920a53dc66858f709dbf3b7cbe959ddaa4e07c40e64edfa46a57acc7ad9d731e95c767d697c09fe767ac48d891712223fcc48f971d11e61a0c3df90b32e163b7c793541b9a164364ab2923f1f0a506c920571d9226245c48d8ff3123e1f44cf5886712225c7448b891b1fe6247c3e899eb10ce54aca60870920e6406ccee571d922a075cb8e90c90f62145482981c9222e062cc4d5737a0564f1a964c1f103995e96bd28e631c7d3fce489891b122e3fccaf8891525925d74998891ea59367ac7f995f1122a246c4889833123d3fce48c99eb1236245c488891f1fe62444cf592c9123e246c384823b1e6a3e54b9b8f53053a50d48299117122a246ccee8f169fe73fccbde89152b7657e4b118f66a5934b2448c4ef39e7e42e2964d9eb1236244448f9995116e19043848847278e5f2481558338c82215cc194eb7abbe6552ce9c92333a65db2cf5c91d33d6248c0c483ab053e5dec49059eb923e245ccf5901112354fbe69b93eea6bf5fdca1797f71f1a4d7cb79905c9d433404822591b96b2522ca09905d30963e0aa12d4f1284965be5ac996f323653c2a12cd012b2b342c86c956532d65652bf1c4d1325167aecf5891d124606248248920b3d767acbf1891f1236245c48c97bd91a21c6c34188670fa223ccbde88330a2a143428996b72d065092bded5f1320245e2cf5d7e3123e246c48b933112293e3e7c18f8f33d56366afb9946a663219c3e8868311e621248104f71a1b23dc499857e3afc66364bde89129d9b0ba47a982d9053a5c42bded71d12394e9642484fd10755c76b8e938904724bdcb889151054202fc893571d85d20b6c7a982d9053a5c449a694c5030a5c740609052ae6f0ba411d81252e6e3e54829829d01824e94bde58d9922e) (q (ReplayFast.packedGroup 6 0x6654a2381312b0a60b480390372a4e4a5416e817922a202f480e4e89923a60fc3d88e893062583a8ddc8f50fa246ec941594396b22c2c5b6922f12322454ca19754aaeb247c48a89112aea247c48999fb2a2632c46108a87248a2d6481492691616581cc30925317325c04a258911122a0a7c7f3983f18e641dc3e88d3f153e340442b83ff12322db4ce78e6f32de246448f891333f6544c6588911122a0a7c7f3983f0fa20eac5cc8d0110ae0ffcce6964d25b24ebc34c8243200a321c46895d718422a1c9228b59205249a4585960730c2494cb80944b1222247c48a983f18e641dc5b699cf1cde498c93289190fa234fc54f885707fe3d3480684fd33d654ac47588e3186e5d5cb578d171dc261ecb8c8c7b21da4d14647922f2a5a53c47c196251a1648ecab2996b1a3e49fcb0e92211a665a74cc69448abaf245caeb9975220607cc90599a71fc63caca1f889510fe224c47588e31e1e52fc77080811bca4bc46f08fe50fea47040d38efb0eee17343ad91e723f23b6c75e596f923630d4ce9970922764034ce09975220607cc90599a718f62c844908d171e5623ac4718f0f03b64d4c42e92371faa529c6f28de1190e40949318c8f32de4d1493297a71a16518c68f956532d648ecb0e927f1a6648846958d2d218a522cb5f9324aaeb2474c18986ead7f0d2cb5f55138fa22454ca788f3122e24540f989111e1e213c33b951327be65d2cfdc913276e674c123993105c60bac14f96031222673417f8917122a0ffc48f89192b761f4482d97431d0e13f4cfd863d124255d47c399b91e7651be1b89183209e515410e8e4928de50d4af695fe9f0f0a7c1d58f87076a0ecc6f8952725915e86647985b2f4261caca7c7d1329d67be74885f9039161be48e983f0c821ec445b997d2c1d38761238e1caaeb24443d1891510ae0ffcaba986f08fe67bacecd71d12394b667f3991125b166e674885f92bd1661615482ab287e65d26f9c8f91be5468e0c5818923455ba67cd82e905c137b648995d705fe37b2a08ca8728213bce77996e8a8235044a708b591616581c5b0891532da6614cdc5007922224541ff900733b23cd49788fbd0d4e3a7acc2ce672701373e6e78e6730963e245858a8712226614cfe59ed9a7e345ccf659b996b22a1c585960716c224544889411337265b2987c8d10cda245498786dd109e1ec41ff90350e12414c795904b10c61a9c3568f132a8a182c3008f0f125e062cb4957e3b2221ad434c561fb39260dec8f8914a68f0bf49a359c9909e4ed4099904ab34f5d7c9da89150266213c8254dcf96162a1c91b8b592c0e2d845bb8915153e3bcc93895cf27025b3c6e799a71f113bce91b8b592c0e2d845bb8ef2acf7074cb3d5757986e3084ce78c29187e2a7c5ac8a872eae6724a70922eb0bf03f4c2f530f87fe4c3ace4cb59150e581c5b08b771842246c48890a32de248bc81399c8ae8719dc4279742b3db23cccf656e9b3765ba26f8c189053e6362c35d86b123554a648d891300b654a46f898369eef244448a85f92a2550465ac8b0b2c0e2d8448a94111eee471a890c2332c925f6a8e3d5eb285e2d64cb695eb33d3612c9c059dba8e6676a881d103276958c6b1899e933e14dbe9da82ff30ba4f7aa2ecc21186e246c64d8c9d29c60b0c3bb945c9faf19d47eb5873ac4a34dcc39936ea14730dcb6293832ead551648a884f2d1a5512b8ccb83170a4504a4b85cf1e893bce82e8ef2b1eb2d6454f8f7516c22db45bb8919150e4914934986112262444bfb8f8d31ea48bace7cb59153e3dd45b08b7712262a1cce795eb2d8a3c2c8559719245d617ec2f919c9c7f3c745b05477909e440ac93cb59324d67760eb9060b24f5c9cabc59cf9eea2d84543891116ee57acb6299cf33f9440e097812b27be3ec47f34ef3953e244c54389111f1263d48375029a4d249327b8ce49240965cecdd99732ee15ba66149345187e54b4b7896e91ee142de85b867b21713b160c49048b343091c94152cb9222245c9659053222e674c12388f305fe13f438d88d133423a44afd81c922f24d3440e8ec50fbe3bf402a94b51dee40a49f259a191a21c6c479884f09fa24441ff87a32d1a6684c37847f08f61e347608ef29dbf2d64cc48b6116da2ddc76f8918a50313e47959052a5070bfc839534785c60b82b18d631336f498c82299b7268e4d12a00c2fb05b566d69228b5924d26624c30924d163e48dc5b097272af24944a25907724be49949358c372c2a674ccb694032f4a66d4a00934518f63d04910952d29e249fcb128d0b25064a0469b91029c3b04dc09c97daa1fb2db4cad8f82a8032d6454389112d3a50048138f092ac243f276fd6c51dbe656acdacc2933695aee5cc940316da2ddacdacc37187e66d2ce4d9c92e2559ee0ed940ab3933994876540196b25a7474d94732b8a42aca0059eb89fa18042a88de4a8075dc4a018e9b28e642acaf5595b963e656c48b4f71a4c253c49328f70b36b2d6454389112de25d5c813965d21da5384cda5401a9c243d2cbdcb5933122d8458f8917122a2c3491b97d2a8bb5174b89997ab3175f94cc59147280165ce5ac8e9b28e6409c85596cd32e55e965ac8a87246e4174bd28910b3a7674c4894ff39f7a3f7ace9d9d31fe6248c48d891f1232420caf899eb122267243d087052e1e24549dd8923122e) (ReplayFast.packedGroup 6 0x246422e85bb299139d673a891123ba247c99095f1276139d69e2932132c6246c3368f4d123d43a67f29038a643658c48d866d278a245c48f88470fa24f7ccba8912b32724742259992b34b1f54cd259d1822e6742a63d50f298e48ac990594d8c82230c26684d3329a3bea9e2d1dd123e24449e29612a89f3caccba5963a3ba658ca278919123e15f4b6356cd9d365b32a27c91f32c6513c382864112224774461984f1232531cb0990e91cea0a7c123864111861ec43cb891332620ad4423916d25c64ae49e450e99222658c8ee90e9298e39d2874c6410cee211c874848108f6244ca7b98ad28ee245a73ac641118624443d8844b108e39d4c56908b25f213347d6960f0e92550c1f98fa2a89f658c48891dd2c260a7c98d82b52ef624829e2d049124139d648883fb1cea4f12cb1d963123a244c8ee944f048e4a0c48c93cd123d4ec69d88914a89f513c48e5963b2c6247aa3bc1f332ea4bdca3b8914b2c7658c48e95752c1a61649418912aaeb55d4cb191dd11721f4448c95010e421c8c79389170266446480b8914b2c72484824891cb17362e448a5575923a55d4cb18917123e244c288960d30b24a0acb1d1dd2aea2444cb191dd2aea5a4448f5963923e246442387d12f92658c45c99b32e6a37ac489921b00b607cc86756918a32145c80f87d11172520c48c57358bee5cd4a879690aaeb2474a27d04912413ce65c18b8522823ce42e7944eaf93146433d8834aedf3d04bb75733ae66616a9f4cc8724c5435e3d88641108e4b9c86b93daa3bb247c49091dd122224649f497c92aea244abe4c91b123a211c32097c90cda1ec4b3b90b31dee5d84c8497291d120ab438499a2aaeb244448f957523ba248448c93e923c24d7c336891d123259dcbd698ad122e63641549788a6bf244448f957523ba248448c93e923c24d7cad69788a6bf30849228b59205249a4cc4986124a62db45b08b7723ba246448b86150a222c7c61b8911123e55d449093e923c224743d88c712cee450cc56935f1222247c9f4891d12324774b3b82ff12421ec432094c10cee583c78097612c9a585c7d8972900aa4eb49a3535fb07e4b9c586923726be512cb0a997320ee629c423891d2cc60fcc32093db0f624b9cc56891705fe0c54123981d291a0ab4af9972927ce44341b190b5117e48241da8f9711822194786824706e20bfc7f595b300aa0ccc7f68fb09f2f245c4238f971d7252ca7cbd3e51df665847658f9729b5523648e8641108e5e3ca4658a79a7e629c6588d1731b20ab4643983b1a026552bc4d54d123a211cb3b98ad2f12598cc6c840105563ec49a491012bc15e2648e967700b60bfc3d88641298219dcb0797db2c2e5d8408c95e12e5210049a358d9923a1904423977b216a523697c948d2da14d1e9f2972ea3c3247447a858d2d8d4fa648993e923ba55d4baf9082a7d3248448f91dd27d255d4489904923c25d7c48b51e191ea1f44c5399232506244a9f4c9132aea477449093e92ebe420a9f4c247062a4fa41af8913024a478414f8e85268e6362758ceb12f113a2648e87691d1138fe5ac8a8712225dc4a01902716ee43b471f5373b25e4dcacc9c91d0e12664a76cc54f09a213e4c2a51ddaaea247c48881d7108e4774bb4892120925dec48e90b50c821ec476c92f92f1a62b276cd5751db2045c8ee89212092075cbb48911123a1ec448f86412ef642d48c3978d3159461e48e891f0c825dec85a99d3108e24448c3948d298219dcb268912af1b1c2cbc6548d923a1ec4320884725ce1a7c7d68ed7291a42f276cd0172ae962b63d887d30faa3bdcb0798aca3bb247c423957512221f448ee81172c563b6448991dd124255d408b99d31a020eac48f81252c561f4448b951503ae047cbb498471962211c5cc8c2125064c6c97b95831bee24645b68c8732460bac171911703e207dc04090eb1f422254a4a987d2dc206947f18d1726ba41d4a658fe502822a7cb798ff7161a31cccda4ed9923a19043d88709116e5ac4cbe8ec331c63fdc88692f91db2583c77d8ea307f65cbc727911725ed477680b9574b08f247caba867711e6244caf8975f1e9a245ab48d081288d55d6aba8915123e244449096911fb6132c824984712395a46489969123ba244448f8915123a60fc3d883ff1e8e215cc19891b0c821a54b93891310622444a60891d0f62247c320891510ae0ffcb2699b9055a62c46f097291cf15c9e69f97269cf3132c73c8e832c1d4776490957520915a464909575122a247c48896910bf247748515691ad225ffc4888915123e5a4448e983312361ec41ff8f4723ba66e448957ff9a7e5c9c48950a3a0922472b93d5751222245448f891d3066246cc1f94c10f620ffc7a38c87184249145ac902924d22c2cb03986124a62e64b80944b18e241dc8a1925f196230dc5b0964d330a245c58f915f246e2db4b93996d20ba428cce259b99c3a66e2b48c9212aea4122c9dc917287e64ea8eec911122a0ffc42b8fd70f624774b4889110f62190448a885707fe4774c58844109965ffa7bbd9a1276e674acf4d42f33d149c693896ce9d13111c85e5575923e245448883ff2aea17e47448913123e245448895751fb6132c7f285f90a0e379447a8fdd1eee1f4414f885707fe46ec48d90831d1a5aac808866d03e624849a99947256a3f5448c95510766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f44b3a4ed99db2247a86ccd0b21b2559491f8d1724d93b6648891dd31c63b64489892311ea4044cbe99a1123565f6491891d0f621c248a48641116e65f4423929b2a3e164c3a6960f318e536ac49c92311a23ffcc7e4ed992263b6448a891703e6075cac24ed99db2246c8ee892331c64044c494ed9b1c6624c27c89110bf23b648ee89232d9644dc2a99855099661bab65c913048e4a0a89bc91d0e1222dcb8e5893922e244c0f9958503ae638c48b89133126246c8ee89231222246489b891123ba638c48989173126246cc198a9f16422a1c58592372d962464639913b186a3084922938731824934a50925324b641dc65898f52ee64fa449188d10b1a321c42b85f907fe3f7447a8f150fa219b42838fdb31fa4e448b899c123de345c7ff90250fe64d146968ea0a26f44dcc5d4dcf96b22a7c5908dcf122d624ecd09892b1c7247cc7189151fae215c8ee89232b2a653c47986770fa2245c9ef997512255656490959523ba3f5ccc998e327ee5d0aa35c9c922e55d0e48b891b048e248c38d89110f46247c48a885707fe23cc33b87d12e8651ac82d984f09fa67ac9bd93af1226219480282ff2a5e246496595bb22ea51bc4558e7aaa5f0a74a9753f7a76e244aacac91131c6245448f91dd12463f5caca99950cd623cc3e8999908f64fdaacac91f31c624547eb91dd124656549988916ab2b4edc4894fd79fae24629bdc7b726f561de6478d0130ee5654b4e99db29e1613e3e8891510ae0ffc48e986f0f621c2445b8641309e132c281910720ae3cf27ebd8e3122a664c48f891112263f5cc19891d1eee244c8ee89233326638c48a8fd7201a245c48f87d10cda67244318911164265a40f983ff10ae670469f8b99184249145ac902924ba49a4585960730c25c04a25983318e641dc48e8cb132ea3c3c097812b1e563e6cb4690d51bca5f8c812977327d2321c9a2952d1e4650946478c7b2e122a7ca084fd79226638c48f89151222477448d8fd73342513ac51c9230fa2628a7ebcc8717323084922999316b240a492e926931c62c2cb0398612e02512c48891dd123e24547eb8c7320ee513c49187d11a7e30dcb0a891312360bfc6588b6125066174b5d891b122624448ee9993123e638c48a944f2506092417f985d190e2e646108a87248a2d64814925d24d22c2cb0398612e02512c7eb8c7320ee248c69f8c372c2a32c40f9997533923c3c0958f2b1bca3e6cb46853d153e2db496c8b211c7e5d5c31e93e918f643b4680926528b95aee48b8b1f22be67ac27e99232a56217c91b99af2d76435468b88eb18524fa4c3d8c3f268a54b47919425191e31ecb789473286e4f8468099f0a293247445b9148a8bb323c68098772b2a5174a7858a3ab76628c85b4fd790ae0ffc49187b10e1222dc3208fd722365cdaa27c923123a61bc38488b70b1e4f1ac71d8e3024a075c0e458e3a3ba248c48f98e30cee23cc7a689172c7258ac0eb81cf03e6244aacad733191e5652b66d6cd2d39638ecc981d731c6674c08b81c8b1c7443c68091dd1246664c48f891333ba245c9d88c3731c634fc6108c73173249145ac902924ba49a4cee998930c25c04a259077123a345c4908cb103ae072497b8123023e07dc0f88f9b289e4c6a85bc84712461f447a68675216d638e48f91dd12461904488870931c619ec86b8918a7631f44adc9514a89f321c17582e3153e525476f944ea1af248c38488b70c825cdc33a98e38fa222dcc2798e326ae435a996d23316ed4d0648d8867124624642be93412a2e4c84a6487512f39513eb0a8c73185239bca27594991e663c29cfd39f3291664e8ee9993123e248c45c932d12315656a969594b29b1f44cca994cb3274774491891f0fa2477449189190afa664c488891f27625104bc588d1264222e48bf87210e46550c8ee8923123215f4468891f117245fc7ff87252bb231cccc9932112224ec4a20978b2b62584c5cc8c21228a2a1c9228b6d246249746588d0112262a7c941931b2982644497b82eb05c6211ca3281f103ee07ccc84892133ae6624cbb8c37292a345cc6094a11f7652ec92d96151852662c7379630aa87246c7de952510ce589acc9c91f1222245cc5c9975122562e60998117317161de680891f18fa5ccc647952d2b2a53c4c3b976ea78b248c45c95170e425492b18cc3f190e58c2a27cc3f2c61477648f891123ba584ca2793c511ea4124490594d9e4e5452a27c91f12264774488944f2be224448ee994d1226513c48f594db29a4f144798cb111d6477448894451a7e2e646108919228a2a1c9228b6d24624974443888f112a21fc48f8d013326211c14f891325ee3f9c88b81f303e207dcaa19301122e2c7ccc48c732f166304ad892ab31be675c1fd936d26fa5c0498d99cd28960bac17196b91d0e4ea483b8e7f2c7e30dc8fc8a9f1242345cb0a845f32ee5254bb88f2729764fa4cd88c2924ca2c3461f926b2fc25bc4b4e8c7b2ede5cccb7152ab923e4aac77d863d29095ae648f88472d7251929e4d2e32791513e9d898b9289e245aca6c91123ba247cb099049124148a60f9943f038d550e3d886412a864b9491496d127b60fcc76b994ca78b4f148ee8e7512224bf4a7b99631236247cc5dd99531754bf623c92fd123153dea7b93c51cea658c48d9011123d53de48b975f122548be586922ea643) (ReplayFast.packedGroup 6 0x54645ac8923116e2344384950d03165a549698f77046632c48a18b991222457c27e8913153e5c9417f928326521ee4638956d163e6624ba68b61271e321c76f99d7277648d4cd7942512424b4c72482631fd55096a12911728824112a12d24524d26624c309701186e66ec9a29913324a41dc930952d1e46481c90288210b4a34fc5b68b85284a5974ba28c8ea08b3c3c8704edf97324914c51951916b249a44918709116e3ddc468950d031637b4489932933126184b80891125a608cc941956d2e4a1ee4ba6938f322631c454f84fd0b2232c48a18d171df6504c2689929320234fc76c8edf186e6494cdd907724c24d146809044a65313f442492d30466244417f928303e66774b338f0f265260f26f6d8a3124622dc46887092a1a062cb4a89171bda24540eb942a9bdb248448b837b1246628c45b88d10e1254342c8858f2d2a272c9698f77046621244898ded2c9a0bfc9db805b2a96533c7139181290e60a27bbc92311e65a52800c9230afa4002c51c91d12465a5496982e9122623ccb925695ad2a248c48f87092ab624626eec7a10f7e1a0cb96879a9da71efc7694f33922a180c7994f678cfe3d9ab4ac91f2d2a24646ee8915314624646ee9695122a212449187d112264b4c48b8f771236434479593b49eef245c424892311a21f4448e823305fe5334a35818b0b1e1644cba92832a8e4f7a6eecddd12264b4c7bb892311a2247411982ff2c965334a3596e9023e5a0a7bbd91f33a55b7e42496de9bbb248c6ee857d12315a5648992d3123a321c1748c731732345c4908923150e491448887d12d2a2d647bb93b724d21c6c48b8b1f3312674cc898b6130c2451cbbc952f2e020a84a1a891916da23448ba8b771a0251ac45588b103166404afd955d2b722454585995b2d164384424933122be5b147fa9021186e59fc860992533764d1442f886527c25b3c7c7907727d2499c74593fd18f6323cbd3962527de347c685901524422a7c992569592465a546ee552f842a54baa76d04729d93e56392871b1f295a5eb4b91f29f3b245427e88b7089615f430184d51f3a5a2c870931eab031a0434386152a4a5604ce94f1d9e3a662276cc86709fa56ec84e90cc9f33246c61a8f989e671424a8852cf8f864b3a7cfc91b1f3e3cca969d2d303123b62969d2d3329a672c48f594d9db20624ca6505faf0a3d42a0dd52d1e463404a0d594d9222653448a905f12364b4c489892331722444ca6891507fe417c48d866d109e670449192d3288a180c76c818b225267ac9d584fd30fe1554804512992264edc48b58b9a01a245c48f98b9276940264919009123619b49be88672642642c3e19129268159d6a7194f0b29b247c49192d31172417c48d89191226545c391994d12464b4c45c89192a2e1c8c82f891b0cda234476c818b024a59d49e29321081e624c7e256759226647c48b594db29a647c48b5893af16065cc4c505f9db2062448c905f2a324b4a82fced90312417ac9ed3492505417e76c905f0492090c9a6505fa0be24749418912a0bf4b4c48f8ed90316248c4798ddcb2931f44ca452d3923e3b64969905f12320624c44508389be3f6282fc9111db2062c48f92d30312417c48d90831226248ccca891911a22db40c38185196249145ac902924d2308447a87d1108e40449c8866d310e5b1cc9e95a331262c844908d1718e63cdcb3a9387319221745b09861252a3ce45bb925320a2321cbfb92572a6a4b1cbb990772b36535c93193991fea49b4783934533a25bfc750505fa0be244a969c91f1db2062c0c4892312322344969871b1ffd51ae491946b22f14dbea2a95b2a5a74b4c76c818912464dbc48d99d312264edc8069836a6df3b6448f891320bf0bfc0c2818726920624491928320be4dbc48e52d39db20624491891911a2247c0c592d30e363ffe49188f30fa245e2969cb99248a2d64934891716424e1cc30970125a6244476c8189122607cc48d8923276e3ffcc8f8919261e31ccbb98b6116da2ddc48a8b0b246e471cb848c7b2e66308461a961520524974a25913b2fca4fa4658952d1e46247c423866d11d6587c42e8f391a7e3404cf6948b20ba3e0c6439876a5a73b640c48923123e4b4c76c8185030e4d249418912a5a72474384936f916e42fa7ffccb1248a2d648148c2117324974934891716424e1cc30970128963b645b68b6116ee0624491891911a2247c0c589110fa2211cb63917918e61c847ff872320ee4dbc48d97730cda4fa49698917276e244a969d3ed25a64ccc4318f39122a2c34af5933b246e5c2482e8c7b1f065ccca3a976f21b14dbe76c8189124624640c5891f0fa25b1c48e8847122e4dbc4894ed99db24774c7199cb123d3b668ee98e3123e3b64c4489189db33b64a1391dd1246247cc7188f5122265f448988f52022246c7a694c12505509e48f8ed931c624648ee8923108e509c48d8e2f0a2e23d43e897c929ad4366a968f231a024362a13d1dd1246638c48c858d184249145ac902924d2245c590938730c2494c5b08cb11db2247c3e888f5108e5f2469f89112d8e509cc9e98872fde45c463996fd1e6e566c9a998c9186e244c02d81f324da4cecc4b8f2520d2465c58687f3246e34046968921324e03f4a258b6d190e41d4be590771de549b648a84cb1fb53b66c7191dd1db22464c44891eaceb)) (q (ReplayFast.packedGroup 6 0xc5495b812902425f6a827c9111242628c48e8f37122e5d7c48a81f30312246c02d837b33c2247c48c92d32cfe0bfc11995ad1e1e413cb33827f04fa63347d593b7038e0734cc2812f025604cc0ed81d32cf657dc1d297b3226a1f4445b948133016336119891703e6016cb26972505560984a1f98cd1fa13eae48a8507122e07cc48d805b06f6247c48e92d312221c142408fab2a523c2407e8e0d30be3d8c8ce81bf241e55c2acfc68b123a1e84aa384412b3d3cde48f98a31e6e06247ca8919123a2444cee89172776219caa994ed0e125e0445b91b6a9db244448c8f9533ba4eec79b98a30312245c433955309fa212449094ed122224647ca99dd27763cdcc518189122e219caa998c125a60ab489382ff2c26674aa76d4ed05520aacb88969733a6180cc698df4a9db2444c608917123a4b4c893977b20360bfc85a933733a63d8c46988cb0c06634c3da87ab29d95a5e4888917123a4b4c17f82332cce3d8cb3888bf118257343e187bd0d9a411cb4b58c1923a1e84b8787052ce1554e48b84fd09a252d42a7911725ee64a2b38d6711239677679b98a3031224747ca99dd1616554c9699985224e248468b8c711732321c8a193b71a7e581c92298c1241632c417f830103a6076c17e9495316e5d244884e5d91a23bdc72e84cb303162de61a81d303b60624bbd8d01033a0e940cc8b6d316e2d64a6c8b832e022d84c89925b16ee41dcaf58eb6aaa7554c79b81f312223e54c5190530266062478799dd11de239c479891d0e0a24443d088493146062449099850f325dec7d590b51ec6134475a8de1325246441f885690ad61f54ba355539e6e07cc488891d1f2a628c82981330312482c0e981db248a6774585960731824edc69f90b32286321c4248b9918e2345c49092d321a2661495c87d10faa5dec82c8d01033a06645b698b7076a2d645c1970116c2644c5bb95eb2aa641dc6ee8cb1224e0bfc17e95df292a65526eec6831bba3b4ca564f37923e3cdc4888919123a59dc7ca8507216617b42f4956b122e3cdc2f485ed3146062448e90b31f2a212447a8911123259dc28385f912425d7c7d58e572ef64f0485a844b09aa544479085a3215e576a9e0d2453146244448e8ea92ebe2c2cb0398c116b261845b089191f2a141cb3b90b31e6e17b42f4956b164248dc92685f91f56062447a8cb112424b4cbbd91271a020e9417f82fd16da4f045bb8d3f23b22c2cb038b5916c22ddc6e751d9a3b2649c93897f6a3b331c492899df20ee24748a18c8718e2345c48895df32aa1ec48ec94129caf212428389110bf2628c49092d305520aaca1f8e571dee3c042658fb12852462402984012355395e77e8e5721d23ec2ab5d56b215e420e8418ef69e6f246448e8f372906247a79bc91f1222247475489192cee3e54c51892125a6062479b823b303a5a049e089172b02219ccf992a69e6f628c488891d12323e540c496770a0e17e449091332ba63cdcca892b9213a5d7c77e8e551cae5264b7c8fe509a21fb43f497770d861b2481c8fad23ca3ec477d987931294f0611d8315031207cc1b993c12b0a3f54caf4f37922e5604cea54838e121f4445b88f529053e5648e8f95122a3cdc4888921314606240eb9061202e047cb1599d3122e57c448c95e9123e4b4c11997692e2a5dec38290b510ce247491592ad0882387a79bc91d123e42cc48c98a312424b4c48896771d523cdcbaf891733a6219c11997151e02371418f811f1dee5bd4207912aabd3075c48f92d30e1222dcbfd975f2be257a448b99d32c56047c119971511e65c2a7cac9112c26247ac69c91d1f5a230cab698d32ef95c56b258fb12c9959b643390b32cd94b3e47892cea88f3e8ca2397149e9f245448e884911863d3ac45d88b1ec551f618a947cb147248cc5188f51f295d665998b352eb242ea7cac91f3146248c7ca891d116e1c24a9e89189f2b247c96998a312263e5448d823305fe246449194cd310d3e567ca891f1246628cc64891f3146145c28c94d712313e56969891f3146248c7ca8f58b147246448998a31eee674c0f989231222246cc8f8915123e5a5445b8709217e3c3c8598849276a04ccbc0973707e237847f956959eee2d64543924524d22e64c5199d312465a54489891b12425fccc8f8b0b2c0e644cc30970133be24549698c87276a04bc095813311e632c469f891f186a345c48e8c7305d25dac7cd90771a02562ca149389224e4334875920b05fa0c0405a886716da074c0ed9495153e673c5578b212bbe650ca6a99b6afe74edcce94f558afa16e47aa4f779eee245448f84d5124622e448886032d2a24642be97f31246247c45c89cb2a2e1c8439192ae9eef3ddcc51969521ea4b4c48f89231172246c433891911a215f4a8c950f2a2e4c8448e87250e421c8c80f82e92a82562c793840f2582478c4cc86470ea64c2cb914f77b23e244a87ac917022e4ed448956cdad9a43d27a7c91d08963d3cb438faeb147628c48c540184660b94a005329b376545461b5749916e1c243d8864126ae5d247f9c66d1fe5628e48f8b99248a628ca8c8b5924d24ca4586960730c25c04c8992d31eee248c45b88d10e1254340c58915221e34fc6f682331962450c4899283323e31c4cbd9553190e41dc92f96f71856660c9a2941b29e2323c63d93b12f8d4ca66f68a873146) (ReplayFast.packedGroup 6 0x2abcca197a31f321a9ca4794d5189a45049ff9255264a4fa463e97332a5a3c8c93597a1150e3134992891124423f7c63957a19a025e829cfd39f2db64f3448f539f92361a0cb6d88f33146244448f99d30fa2062438d87bf2ebe245442493df273e65d43cd91850b1a5ab4c6b93910f3a63b445588c711515f0e43297c2accf50a4bb64f3792361efc9a1891932e23bec324969b26413d561d5977aafe30eacb8882a72ef551f60c8819328525db2b6dd6b7314624840c49048a9c32d64a70942f2db55ade48896b7122a51f448c891d2fe23d5445e87090c06112c79b891b25a60bfc11996671f5e0fe48ed84b529d2245c7ce891eafe3247cc51891d1e6e246c17f92d304665fc4bda89112cce51f4b5b89150c062484cf0891709fa3d3abf8d2d31e6e246c11982ff2d6e2444a3e891d1232628cb3397b5123e2454283891d0896230cbf8909507f23ebabdac7052c2d5ade48e89191e6e246ca3e96b72f6a4b4c48898a312420bfc11996671eae4e9c48f92d30466592c88993cd2c9a0aacb8857b5a906247ab5bd2d31242628c79b96b7123251f4488891d25a63cdc48d98a32f6a0bfc1199649122e599cb0b891f122217dc48e844b11865fc491c8f63321a3ee2b24d7b51e6e246cc51892125a60dec02d95ad2c92448407f811503e6444c81c98f903a148e648e88c324715ed6a3e891912225ed448b975f314551f679b891b12322474c51892125a6244448f947d319a1c24a4188f3116e238cab681892e4a0bfc1199667224e0bbcba6838d05520aaccc2971132762454adc938f32523f942688f6321c23a443008f0f0356069488b81f730423c647f590911c9252c490358cda48a2d64934891f123a450c64392d31e6e246c8a38c37123231c4c5189212cfe0bfc11998cd33d632c4bee99eb25a63cdc48d823305fe2484a3e891f31465adc95b89a32c2e5672beec91516165f748af8b6130c265b448f8915109213f448883ff2d5e24743d8947d123223a44789677311a17e49369805302a5f04b388de52c1e22fc82386ed1fbd65b65cc99e12c9a5c94c899701163e0aac131826924b648dc7f5907732da015492f92a121fa4ff4ce28d3f06e238741ad50fd963e24548af8b0b16b22a1c48890fd33ae2a7c91150fd96b25b3c87e559d9222246448e967725a63cdc48d823305fe628c49082db04c63fac72480552b3a5f6c8578f01218e536c9a9936eb00b4b4c79b891b31460ab41199804b3d763349698f37124251f448f89193146244447c88e711de26ec3c581892b725adc48a8849123a1c143d0975133d60ffc7ef96af1e8a59c47d68ecb20455ade0c4891b04665af4b5b92f72c96047c0f881f71f625de4bbd82e5074a502cab4914d2b660d9c10e821b2e225b04858834302f6467ac66d2d31e6e246c11982ff28fa628c490891700b656b47f599e111f26332cf0c18933c151f648f891d122251f448a9843209e13f4c5181891e6e246c48c92d305fe08ccb3395ed0e121f4445b956d2e9a4e3cc948fe509a23d8c8708e910c0267bc9d28601123a5b1c2c895bb116e1f44c21884909fa5204a2694b1212251fc244949aa74b593470e838d274a0694a58974eabdb24749698f37123608cc17f89112cce413ca3e891509fa628c0c4891f124257b4b2697252802585c1549029062a0dc470e835b2032099c870968b24fa3d8cb8390b53022480a814d8a31e6e246c96982332bda593417f9725196224744888921248a2d64934904f28fa5f74c308b61122a457c27e8b0b2052247c8a18c87186e24646388d3f2102098c7f58e4900b6015458f8fb1246e3c04c939251324a41dc92f9729173265b4ce293fd16da2a7cbd2549b8812526ab94d6772b3a3bdaaf6c91d25a63cdc48d823305fe2444b33891f28fa2454c218849209e13f4c5181891232248438295ed062a0dc4320867733d60ffc7ef97292d5e0a0c9f295b300aa0874b8e90b52f1e480c1558fb1066650d48e190191fca54fab8ed751123a1c14b00971d29625f0c7a255eda5a63cdc48d823305fe247c48e891128fa2454c21904f09fa2484ba8867733d63f7cc4090812bda3b8c3ea972d1f6e3ca2cf0c91b04660bfccf0805b241666147f5977b074a59eaa3ec9213146247479b92d31236413c48f8919046651f4b8a96c70b22163cc5f5715a5a6628cb5e8f37123608cc17f89212ebe075c827818912325c54969892131463cdc48d823328fa247417f89112cce5af4b25904f0312247c48c97d32cf2212427e891d0e0a59dc30a848131ae17e42c495472c8a63ccb7c83f12936102429d852f09a21fac7b15679a5ee5adc0f881f7028a04fc08f8fb12ef65de41d282e52ad24534a05919f2b660cac193821d2cf15f4e969892131463cdc48d823328fa34fcb5e924516b249a448e975f331261845b08b1f2c96413c0c490292286321c61b8c711a2e2c3491b98f52fa62474969892131463cdc48d823328fa0bfc488904f123e2464b3b851133795f4e928992517324bdcb5b90772fa65bdc0f881f7023e497ccdd93fd1f624d1463d9779191e340417297a724ce525483d5715ac9a5c54b92940105520aac18f811f2e221444b4f8e85225a0744b7a914d03ee3c94ab4940b06ce3facad98e49065e4814c7f919eb37b66f4af6c91b25a624441f995ed2efe5f5a95bc91b0466))) (q (q (ReplayFast.packedGroup 6 0x678a8e9cefb0c7e55b4afe91d324f6167c6fa5419a66a245c48a84fd1236219c72e96f912424ef448c998f25463b14a0c92bf18e2542c7fa8c87228a345c61a8b1f16163e04c8a94e52bc62db4c6f8913153e4e04bfb925133be44740ec818922da61e468081a11fe6076448a8849266a245c8eb932101aa39b4c6999aa9fe756c4a0996e718423fccbcf9628a3d331c4b80925133be4474aef93452a5a3c8c82e8f831a0247a2a0cd335122e245443384fd2a16247c38288c328325be2951d98f277a2484762891cb31f245472e891b266a403448b5419923a3eb43c48faf31f61124a0c53bd922a246c99a89171cba246448f892311a21f4445c93bd1db15d76920975d331d397699a8917122a13f448d8867027204dc72e89192a164a8c7d8866d06b20d5c8988139254604dc1ac8fb3266a245c48a84fd1236219c48c950b1f620d5c7da813702724a8c7d889211cba4dd27dac91d2cd60624c3c5131909e44c499a8917122a13f448d88671232542c7d88fb526ea24827dac91d25b63ed4b355131ab320b6448e93f122623eb4b44891e9cbb4a8c1ac9335122e246c48a8e5d2b324cc448f52a392460d6448a8e5d1236248c1ac813702724cd448b94532662247a72ec91b0cda4cd448b937d10ce2474a7c88bd0e124584b4c901b321548b699090db2d31581680d9604b2672474224876921793e9648e85bb1f4a5a629c9c915122e4e4cc99939aa43f487c7c48b6d24593cce491917f1f824bde39292f4b2e31c6ccb858539f36614a71ece3d125948a6a519376aa9323ccaa4597581a6034405994592bee45a27e7cf19092e49eaba9c4d5123a215c3cf864125125d4a79bd51b1e6d60ae02a94a4b30f24545859986a617245c48d88672b52266498556ed80fe3e4c05980aeacd71efcb3552db909e4f44cd651e998e25c04aef891d23d2616c7328e5f210e4b6acd6d9ad12394afe95c952b123d64ce88b9932a45b244c54f93d9245952466388e6f249e41dca48524f98e239bc9c18c71123a4d1492792bf210d5f86bf09658ad875dd4b625289a5122452bf8c92303124dd415297f0a7c72a7c8f88b1f122e6124996d32d27c65b0aa3ed5eb246739bc919537592460eac0c4977aa4674d14a96962524de3dcc7c2915724c6663ca45923326e964d69a293832daf5b5cc9a59d3aa2a246a942c18b0bd24862919d4f120ba48ca994d11d26324994af5938326524d14942576d83124862944c3fd251166b63cf99aca7a34f4448a5965831207229c0d1f1163e245c48a8b0b22be5dd4b61526196163e0448a934524c2326c64e94e327061ddc9c09964a003248c4689000a77b248c2c3872322fd48ce7c192329d373a6c813947327795d766809374b28357acca096c49ca73cbc72954e5abc6394a7a9d3872bc5659ecb395e2b0a3045cc2856c5a82e655ecab96c4b387670c7a994e4a8e73a6ca3990aab087239cc215935aa5a518cc9a5261a68a5ccc8a192609efb54b47918f7c9f8749947e152db923630d4b2b913b25b54e7e0a481430391596687f9658aca7450cb2956db881e5a6a8f4cc3523d13f0e9a2926b2a5a48fcb1292631f8548ce87f9659191d4a16a96962524de3dcc7c2915724c6663c9f0928526e964d67919934a4c331ccb6a4ff9922a4e3c7fc8efab0a304ccc288914b1a724541fc83f10c062474a87968b1f46634a841d0af210556fea0b9578a107539c84152dba23a458ab73d6152ee24d14933926b1ee63e148ab92632c4a54b4bd38cb1191e23e4b6a8b992dcd64d69379934a2c7458cbb893452a5a3c8cb6e96d5191e53c4a31926f1ee64b6c7c25675a68a54b4b3a5491a4ca54b4a484f7da8c649bc7b98f7d25b7455c96d998ea9235894a48906524c656fab3ad62524c6455ac2dcc8f30b654b4b1295651ee63e148ab9263331e51ecb3a9374a70f49149c39988b2cf47c4ca99966b31f34e4cc750659a6e4192931cd37331d458e61591629ee734fc7b9523f9a7e48fa83bd07724c5594eb299260ae3f23dc16b527ba4f624427b8d11702aa3dc2b66d6cd2e3d53fea7f891eae6f5cdc49152efa5de24529dac8f52769510630a9440b3030c54cc0521fa43e244c54f93d924655f0e47797c29e3f3c7c48d59c39b7e670a7eac3791fa95adeb5b8912acaf4944cef58a3b226677ab5bc9192d6e628c969965712365b6cb5b98a325a64e7cbae976d053e0ba4a60823933a651f4b76982b123e1f447468fcf10921f4448886032a8207cccba922925ee3cac9ef8eff1e66224c72e92a29f9f3f3c48b4e5d909242cc72e56ed923e2454c5196b7273e0a7c96982e912365504a3e96db33a615f4468976d29825d7448896ed10ce543c959944125ee4bb498081f32a3a407c9a18efb2b7256a2b76d8a3122a5d7c48b59d3adb64e7c46892d331465adcbb6823d04725304bae8d3f05d20a7c6588c351236345c4908a87248a2d6448f99d307565bb493487d1323e5db411e82392dda0eac46894c105d20a7cbae88f50b1a520c74689152a9a37fcb338eff010243ac95191272dc23f8c05e80b5200a085c12b825325164a7c8cc95a52c5a64acc11591f9732647c9da9541122a2c2c795943f190e449c905960730a2433486990d522a2020418082fd03a6076cc8988eb1126219c5b698f51fc602d454f99cf292a64dcbdb8b2133be) (ReplayFast.packedGroup 6 0x4cd448b97f133ce2464bd8950f25aa3e8c4de867b2d124b9477d85a127ad4866bf889192e7a2474ce59335122e14447e69516ae7b4b14990973d2fe223e499a89170a22247c49092190492090cc2c999ea4334b1417694fb1225672e99a89172fe2185448c57f1a642062448c914516da5fc448f88c31a02450cce58c8717324c84962951703ba4cd458f891725ae4864a0f976928823d4c990951703ba5da40e697f1123e672c96282ed2e7a1e7c33b8641108e5bac490977b056e4e9c9bf96ed12253d4e6388641108e584c544924533123d4c8ad98df2e023f3465899112636679c1788c21289644749328913153e61249ec93272c9a4cb49e493492bd6345c77f92eb1cde6024b79985b161a5f827e6c91f2c26211c32088c303ba4cd448b87050f3e19dc95696eb1e323f34bb3984d2afe4ac426984dd1cd64e5c8bb57f1aa2e672c48e97f11241672ece5928d2b21672e990951703ba672c48c891f258a62749e692d52635564648c92c526422474b9e93cd123d4c869628923313a24642be93c71172247a96ad335122e543c96a500185da4c6c150958312255d4e4338c371a2e5854ba952c5a66a245c96297b1123619b499a8919122e4b1430a857720024c8414f85111236219cad49591123d4c8699a8917258a5ec448d866d266a245c962851110ce4c8448c85770c2a56a448f9591923a246c85988c32b225492990c91b266a245c962900110ce0bb4aa089190aee5e7499088d11d8a2482962d335122e545c0ee92c50a2a659480052c5a002545c96282ab055206249bf52c5a0024cd448b891b10ce4b148008189123e3cfc8b690b52a2e077496f976d123a246c3369335122e4df448c88672a1e584c320891326ce1c2c7d1966d2c4e103c26e86db22ca5df4c9980d50342403a9b3d2df123a246c859976d26ce19b448c9335122e5ebc9bc96db22c9549648e8919122e246c433864111865494b13840f0db63ef4903977d260264cc75f88d311961ebc809578b96664c2eaf591e8aedb400488b8fc6a5bf3cfc96f5367a6ce1e4499a891b0cda245c433976d2df2247a9b3d001266a245c48d8867258a246c9b39335123219b43df930b1e7e245c433978b26ce4cd448c8913123619b43df930b1e7e400448b88672a2e07740c590db1eca4454a0f81cd02463e4c7b2891b12321efc48b88671e065a6ca8d89211d8a48b27c9cef51f262474cd696990f3e1374a8d93fb32723f8c31a962f23695e2ebc5955120b13e4e99a891705da3e4c059891f298e618abc5c9172f16246c3df93211e6d5db6a8b976d20014d9e80091171f8d3cfe8009335122e3cfca8b81dd0a2a659279fd335122e246c43390012a2e0774ce5866d1e7e4d9c48c857d23d64bb449097e72b524c0477d864732e25ad49bc51eba002445c7e34f3fa002545c09281dd32c9672e1ca9768a0034004ce5891ea003248c48c857d2a2e077499a891720021454c4c850d0a26246c336902d26fa407cbc58efb1f8a191c29f94af1e4e3cfc31991eaa0032464800951912394006176891f1232248c4688913123619b42be9517266a245ca8787d12a2a400499093a30e4a407caa0951ca57b1e7c95e5753aee23f0a8b2c91b0cda245c4338eab1f894af638d948925793f0e88e8fc2aa2f2454a8b9335122e153c8b2975312464e4cc2b931d1232213c9d583f527a656bc48f88092a1e3cb42ff860509fa4d4426e85b920d618744898f6f123a230c3208fa32a09615ea8b9335122e615c48a84fd26a2073488b8919109e4eac2a7916507ea4f4c26e85b920d54f4e48f857b0b2e5a6c85793d2a727545c99a8917122a246427e891b2726153c8b297530312248aba9d335122e13f49a8928d314224729e8d35332c1459648a884f22c9545ea8b891d266a245c48a884f27a25d4c48c998f123e543c26a99e70c82230cb98963722ee56448578ed72c1e0fd434d991712255d4ea8b891d266a245c48a84fd0e0a5d4c48f55179232663ca8b89191bea248448f93cd1d89545eb9e94611246545c45c891e9beb37d499a8915122e13f44919549123d37d6cc78915266a245c123884f27a237d47aa891d25b6244c17f961722c2419c461891ea5b74cd448b8915123a4b6c461891e9eab24847aa8ec51be93d5699a8917122a213c9e8998f048e3d54cc78df5048e0bb4c9889129eab3d54a7c93f12152244a6fad98f1232248cc4e857d278e22e448f59799f12524272ed4551e3d3d5648a891d117a4b6acc7d98f03124cd448b89151236219c27e89192a163d5448e8fad1cba65e46fa891ea6072a249134ee5ae1e0bc4b1482db055a406cae64df5923a245427e950f118642cc6fa8ee526053d5648f9335122a245c48d8921331e397448c84fd10ce542c176829f2a823d54836866d219a3b12836c29f1236219c48a84fd062a093c12891132f3a65e483693210af6436ca7f891f1d824c8c6fa4f55b31e062499a89171242663cacc829f122a3d5448d9331123d663e48c9519123a0bb499a8917122a13f448d88672a16248c468857d2642642caa087252a2e22e448f53bd8d0e1a04416882921714bde38d92f69cbb246c336891f1236248472e93bd1232663c95189151d8a4cd448b8867257e13f4a858fad1092230ca0c82ad2296244c0ec818923a611748eb84492f6e035484898af092a)) (q (ReplayFast.packedGroup 6 0x53041558dbd2542515c78089171232445c14f891d055a0764768824704664b5c433891f2166675495d8641108e539c77b85ed26d2117c8b586e11f9e4c32768cf791ef607cc48b8511053e247448f82ad1ef23ff449082ab1b7a4a84a6082cb2b5208ec3208f7b03e6245c88b8ed1081a1b84997934b122a20447f6930d1e4a39dc7a84ed185563ff4490829f123e0ab47bc94c11ef607cc48b8867207945ee476886911a645ea81ec91d0c8236f4950818928ae3c047bd81f3122e445c0ec92bb21664da648c8ef729ce117c9b493cea5770624207912b2cbe470c48a8fe52576176c81e53cf923a3eb422f97b7315e42d476197a92e7956a6990818928ae3c047bd81f3122e246488b81d933aa4b5c43395a9216617a42f685dd2ba23eb49e797b7315e3b447928e01225641ac2078ef7288e53bc6ef97f503593b468598f012cbe470c48a8fe5033e2124768927b33e6511a9e7cf0108ba117c77d8ef71e16103cb378fa722563cb4b2f91af33e624527fec9211ffa3ec477e8f7b03e6245c48c91171ef20aac156829f031207649e79349252a375c48d886725ae4df4b5495d1338e162cad356a992365ad448e8fad2fbe3bec31d95b7216a62bcbdb845f1c3e247a9e7cffd1f623dec14f891d05560aa49e789152d52213cb8193cf122a3dec7d896a9109e07cc48b818925ae3ff477e8919222e3de414f891d05560ab415488672a164e6cb5a8fad293e245c96b939b10ce542c77e829f123a0ab47248055241a45947cf84df315e42d492c97a91ded527ea4f8f2d261a3ef422e97b7315e42d492c891f2f52420ab81c91b05fe01548b0949f1e5a5f6448f57df88ba5edcc5790b5123e5ea470f56a99ef20bc4b54803b2d4e246c05b80c1235e37cc16d53cf9ef607cc48b818925ae3ec47fe9117053e247415693cf279600e448d8e49016e219c75595a91f5a24740ec929122ca5f7c78c844723653e7e7d6891b266e5edc80d89b308ba45847cf4ffda9823ec49908b591ef607cc58f8e531e5e2db448c81f703e23de414f891d2286321c63882ab055206247fe8c210cda19dc4db91f5123630dc65895f50f660bcc163970300aa2454585949f1f023cb4c8a98612632656c9298f8d324a44744908d17292a3facb208f8933764d14a968f2324d6247c68094830c82589483286951f0a534c8ab981d24c53ff6a6082f12d525a9c48d80c10d060b6ab8bd43f2e2d5f7e48e97df23a961f624b972eab9324b485295c8b017248c468980ab1cf639c4915531826e0614ab38923123a22dc3e888f51232639e46898e6a873248c45b94392a61607e09b8dbd1b82607a70cce1903b261f47fe920b122d61f648f87d11ffa245c99081d9010e61f4468818b2b0601640978fc11c26383cc5991a89f8342d47e094612a19560e990891f0fa20764043987d11a2560c990934d1ffa245c490837b01fa087404381d91c3646840c38e09030a062c48f987d11a2514c38d8ffeab0706140c590b51f825caa7fec91f3292244c70c891f190e1f446e68dc92dfe0bfc1768cb126420764043987d2ac22d645cc931b20e6645c5b682a1053a530412499231842492cc9e934d2a9e627ca158847276249747018e1525ae07c40fb8b1f186e340488483af07620abc82594d91e5e31cc64d925b31ee5c04ba94e1991a2163470c96b72642021c0ec88f51ffa38540c281872b06244a941c2472506244a748ce0526ed386670c93212d6d386670c87d1123d38662c68e19122e18542888e912baa021cb5b55d591a21634c3e95d49d233a440ec913d1221383e7078e0b0345386670c837b12413866489805b1c3223442c688f721e23ff4b5b808703b23854709892101fa07040e28162a1e34c84b5b4e198b1a23d470c88d121e2530499a8f4d123d4cd6a6096b7266a076404389131ba237346e4891f0fa258d4c47988326a6245407a8e7d30da068a878d6b705da244c17f82da9c33244c17f824720e5384e7098e18ac83590414390f09eeb3dd448b8b1f22be5b0aa45cd2b1a5a522c40699052f7252e2a31d46324de48fcbae8f84a7e34fc417695bf12394516c258eacae0b094412783592e095e1e99081852f0d386670c81a2b3d32d64bfb99e92af156fe48f86412219654e5ac995324d247c4c308b1f122e2454585915f2eea56fa926d60726324c845ac5231a46249348a28b5924d15ec63bc877b1d59486604180cd23bd38f617691de9c9b445c30a81cc9cfb58acb1c5867b23a619a70bce171cf9629699898a4a8a3247417694509c8f391c7268e3cad9b5a7481396cc9ce7246ccca891eb30f2c7ccc38916b06b117cc1a5675acea3e12b51cb0b163e48dabd3d7a7190e323a8cac1f123295b76b6e96592d465b52727ce4f108e190434d8e731cee4812990d32124324cd448b97f12f620ab4490829f339624642bb82ab258a545c489970325420aa48898fa52b6253147d89633163e2a7ccb391f126d64f6468b914516da492448e914318e2321c28881dd123e34047e688c3108e1904b09948325aa32c4c8b992d151247d461093e32f56494cbfb944b223a4994b9e936d33ce3084bb88e6f2c2a487c61b932f1619679e9a2952d2c4a55947b98f8522ae498ca3d80cd01063a9ab9ec91d1f5a3bec8e78f0b1f4e667290cd2c524324c6c178973d123a247c42388c33222) (q (ReplayFast.packedGroup 6 0x3b440c4945703ee07c40ec88671dca4cdc895938f11a21b1c35d8f072d3e3be448f8297052a5724ad44df39e4a245c28882f11e020a7c48e80cf008259fc853886727363d44b3b8df32256155c84e961b05b63924207901b2332439477b4dc7a76638ac424891eabcf579c0ec829f123a3ff449082ab1b7a4a847188f7b03e6245c7688dc710ce430c48c91171ef20ab40c492e30f661ec48b087af0f52406c05d91df2b9a42d40cf95fd23861da43b38f2525ae4b3c82f979cab9b0a7c48e8ffd12420aac6de92a11c624b8c3d987b11ef63b448b080bb235e3cb415689191b8e406cae681f3122e445c7bc8189315e4e847f280f31d3a463448a95fb1dd24e3a9d0c18905563ff46de892125420a7c48e8e311ef607cc48b8dc710ce3de415691c3123e1444a2b8f0103e6245c88b891d03b244ac20793a121664da2718c641123d4b8e7bd81f3122e3ff44908ed11b8e219c8618919222e3de40c4866d0a224b8c34f9041055636f495089171ef20a7c48e82ad1c624e6c7cf98cf2f5538c648b89152cbe03cc792912b1c623d4435786a90aba5942861cdc71da23dec0f989171232445c14f891d055a062417f92d710ce45848618f1b123d430e36d86b10d561adc81187692185371e6e38ed105563ff46de892125424c847bd81f3122e24640fb81f11ef2321c14f891d055a06240ec8b5912360bfc96b9161123e520c32088472d3e5e646f790b50752501484693591d861d948c18d012d3e536448e8641122e4b5c61b891b18423c0458f8e531e5e2db448c911727b2086cc1c90ab31ee494c92d96e51e8e1a5ccd4972f196257d4b3b94d3292a2a2468b8feb3312392498c90c3153e5fdc411881b103e597497c9978a307460c8c094d3016e634434a4defa6423de47bd81f112423b4448d81f3122e062496b82ab1ffa36f495081d91b8e0bfc48f8847053e247448c94832d3e5e64a2b8def26420aac7fe8dbd12424a847bc8ed112360a7c48e891903b206247bd91171b8e0bfc0f9891725ae247ca419665315e07c4423969f2f3219048b0945703ee0ab405b950304d647dc04194bd28e23f947008fdb234e4864a218e432d4147de77c9395050e0a1434f892d05e647d2a81c91d264207640c4891f0c82246c7808917123256cca2a98390666508c04194bd2cbe540c7f28915251247dc88d8fad25c2536c74096d29bdf460482698391f4e37bc82158d19e5a125c8d956e59e5a125cc075799a6a60dc4bcc95f52c360bcc8a653d1a7a23faa6e3ced103123ff41558dbd12424a84a2b8f7b03ee07c414f891d1b8e5b94b4f98d1123e3b441558ffd1b7a24849508847053e2474320818928ae3c047bd81f3122e246488b8f79055a076486f98af216a4f3c48c82ab1ffa36f449092a11e023dec0f989171ef217a42f1858b27f2219c95d91c8a79f4f3c26e984525e641aa9e7c91d0c82033c7828fad279e6764afe93f93355437e7828f01122e4c8448c81d921be1374b59891501e600fc8cd92e90302178c7a852e9a5d241acc978eb32c1245dac68c91b05fe013c7f5939505160a3c49683a905e64efc16d91f52766656448f50df923a3eb49e793372f6e4fe480d845d22c2437ab72c9191ef20a7c48e9483123d3b4648c8f79053e24747689483123d3b46768891b046630849908f7b03e6245c0c4892125ae091c61b8f791ffa345c16a8cb105a20b2ca6082ab1b7a4a84a2b8b59163e394c7978b6d12320a7c48e9143190e31c415681d927b25b949a9885f10ca247c320884726125714c688dcb1e16086cb7f916b016e593c54f93db0d3e47c454487af0f52618498c965d294e494c7c68f89317a39bc9c1911d268a5b5a8b5c91d108e4c24ae28641184230dc48d8b1f1ca63cbc48b914318e24f648b5939523262a7c8f8986124a662f488e96631e5a675434891af0ed2517c3b3876329be1374bc28f70acc747c498c8b1f1e5e61843208c212cc61a5c54487af2cba5c647c68f891cde64d2c68c1d9053e2474a6082cb1da2246c119891f1242211c98486412dca4d4c16881891ffa0aac6de92a128ae3e9c8b58ef931a22484768891b0466247c423829f123a19047bd81f3122e5b94432885f03124b5c16594c105563ff46de92a11ef20ab40ec8f051d4e597c01f991d06664a44b5292029d4f190448a983f1d4e46bc79696af0d2e3eb43d787a92bfa22fc82395caa61346949849218b1a3246c9ca98d11df15b9648f8ed1123608cc7bd81f3122e062449092d7048e3de47fe82d1059653041558dbd2542515c48c81f7222e321c14f891d055a0764b7c8641108e17a42f685dd2dca574478f891d0c82515c10d8fa722d6247432081d926223eb4cea966331aa3a9c8e195fd06665a1278fcd011e3e0db4a548e4f2f064bbaa54cfad29520cc490190b52ec6473ccce97aaa953211cb2f91c3122a3a741fa8fcf295242ba78fc91b2f96211c0f9891725ae5be45b68919222e24748a18c7103b23c7c9888fad33aa598cc6a921923864e54792996123253c7e4238641184230dc68b932116b207cc58f8e531e5e445c0ec93d9261a4f6c34f8f2d151248649489989019e02dc7d3986126322a7cb7f8f1f1e16494cb2e8e39317a3e348d0911d1e4a5b9c7279496a2d74c349ed8f2d235d67567e7869121213b460c48f791ef607cc7fe89210596) (ReplayFast.packedGroup 6 0x17a42f685dd29825704ada968b1df63b9448c530b85520aac7fe943f122e50d4c8b891b10ce0bc4a6289151e563f1c88b8919296a50cc48f952b2982525ea4b82da9bbf3e04c8293191e5e61847298ddf246e5b3c98558359e16427aa40c1a51c062464b3b9430a11f0aa41558ffd287e245ca1a9917123653148068914b19f3ff415482ab298a2454795943f122e50d414f891d055a633c7848919123e423c45b88d12902645c48d88672a1660d476c508fa6420aa41558ffd287e245c0c498cf123256ac6e48083123e5bfca628915286a21247848f1905e23cac14f891d055a423c14f891d319e3c247fe82a90556531448a8f2b287e245ca1a88672642062448c950b1f5a5a7c48f8b591dde0a7c48e98cf1e123ff415482ab298a2454795943f122e219c48c950b1f5a0bc415694c10d065a0416d901b0602570478489170312076499b90232aa262bca2a86bb0752066c903907d0aae516c8ca97969ddf245c433891510920a7c1568f1921223b44c8b8c351962247485995611e122c7c7978b0b1f02457cc8298611ca6450c6438c7127b25be4a958d171dde1f549018f19216a473a901d20312322db4aa893192f6e3dd4bfb8a9f08ba117c5cc9657330e56c477b911d1f1267cc9819162a11f246c17f82332e4a451cc788fad21223b443c29353204651548478e1123020e246ec907f01e23ec2a40c7d111e65204c2058f191f2245c14f82ad31e1451e15482ab1ffa50d4a628915287e245c48d8d17228e30dc990956116b22c7c7978b0b1f02457cc829861053e24748a18c8718e22e64c89970116da496c98c911d2bd666ec9a2995b1f065b74bd38f2324d63dcc7c2915724c63404b1258f1922a212494492ad0fd663c2c67d3211e322d6415482ab1ffa50fca628b0b122e24547959435053e24741568189319e5304a1482d504663c04658891b10ce47a4c67823305a23ff40e182a9055650fc48b891b10ce3c64a6289151e560a7c48e82ad0312246430a939b2a163eb472097b7315e42d48e751e997323f1c88b891916da57049cd8fad23d2219c866891ea3d3247cb7c90911a2e3bbc7ba98af216a473a7bac91b123a42cc48b88672b824e6c7d68b1f1e5e3e048af990530c2394c8a18c87266e5edc54f87bd0f86117cbba8f751dee47a420792c3294d39067f1845d1c824572c67c08305e20aa41558ffd287e531448a8f2b286a0a7c1568189319e3f1cc3582ff1236400c85a8919122e219c78c891d0c2a4e6ca858fad239d400e15482ab1ffa50fc48b94350312531448a82f10106633c7e3986b05fe246c433901b1e560a7c48e82ad123e400ca839202abcf245c30a939b11a24cdaa83c9192aa218549cd9506b0d7246478c89170c2a3cac14f82ad30d6212448f58cf810657147fe82a90556531448a8f2b286a50fc14f82ad0312445c48c949701063c64178986b1092247ac77c91710ce4e6ca8598eea92f4c845ac82a905563ff4a1f8b1f1e5e53145858f81122e24548af990530c2070c5cc970116da246488b8e531e5650d414f891d2286321c63882ad20360b4c17f8cb1123630d4b2b8a9f1dca219c9cd950b266e4474cc38f75292e23447c18d1722c561ae48b891d05b661ac433939b2a163b44b3598cf1f5d61ae48b891d123659fcc358f9126a63faca5a8e49240e154c7d68ed12122247a768c7890f0e20da7fec2ab03123dec7bc81f31232245c7fe8f011b7a248495094571da2579c17885111b8e38ac8e1891f1fca42c47fe82ab1b7a24849508e2b2cbe24540c491c31ef607cc48b8f792bce14441788ed128ae24640fb81f1222e0a7c48e82ad03b2219c772939b2a163bec7d68f0708ba5edcaa898af0752067c84f91671eda515481198752ae542c648d967f05fe5c9447c8e3b21423c6404190b130d643049a996f92a8e162cb904e3b923602dc066974aa1430bc40ec90a0a2cf459c17e8e3aa1434284bad80ae9c57579c1788ed105563ff46de8921254224647bd81f703e23de414f891d055a06240ec8e2b1e4a0aac7fe8dbd12424a847bd81f3122e3de4af3851105e23b440c494571232445c0ec8df3225607647bd911703e624647fe892103120aac6de92a128ae3b44af38f25122e0bc414f891d055a65842a9854f0aa21554ae4901b05b61efcbe187850f76246c48f96ef23323e42ae4c1d91ef23dec88b81f312323ff44908189055636f495094571da2579c6f9891705e23c0414f891d0aa6153c7d695c912365c947c8891f11f25e54a79959f29a1658648b8f790a220bc4a2b8f5112363e4448f8083019a46948508f2d008647ba895d12b055636f49509457122e445c14f891d055a406c16d87bf2f861e143dd891b123e3fac72499611ee24e749a9885f0aa61544a0396ef233144ae8958f511ee241e2715c9151c56010cb5e891f06ce520cb4f9459125a46bc05782fd2d021e8478c8ea9212250ec48d512b9e4a0aac7fe8dbd12424a847bd81f3122e3de4af3851105e23b44780891903ee07c488b829f123a0ab40c485530a9e3eb481194552b66219c77293370c9244ac9c788d1315e103c36386bb2d3e0ea477b94e7123e4854ad4948933f2643c852981eab67246cad982ff27a146667b194f2ab932464156829f123a3dec0f989170aa6153c7d6902305563ff46de892125423de4af3851105e2))))) (q (q (q (ReplayFast.packedGroup 6 0xaac7fe943f122e4fcc48d82ff186e2d6458f8f2f298a2c2c7c0891522be6414c308e53319e30849298f2b286a0a7c48e9143190e31c4156818903b2399472f8f071cce612c3b48f69298219ec8fa86750cee4584658891f0c825ac48a59091210a42d478c960f215e420c91b8e1509be2e64a0b99e9317a57147ec995716da44749c1924f2daa54b468b8c8f1ef93da614f891d0ed23c1c73293f312360bfc61b932116b20aa41558ffd287e2c7c79794c516163e0448b891522be6414c308e53319e30849299435109e450c6438c71055a06240ec89211a2e3da49a98fb12aa2234448f8d01307e48dca0b99e9324a585488e91d5196249946ed8f193356033cb7f926b1ee63e148ab92632c4a54b49a2977128065374be58b991c2a070c8b497629bb724748e79091216a45846ed98ae9ed3117414f891d0ed2399c72f89172b56213c79582ad10723da441b92bf2d3e3cb41fa91e50eb6508c7788ec71ec2194c87c92770fca3d74903907d0aa2155426f8ef7221610f4bd496ef21215a7e490969f08ba0a7c48e87691cce246c42782ad261a3b6c49082ff053e247415582ad216a0ea41c49919239e458478c999d269203440698e051c0645349bb81ad1c66606a76dd8af0eb6508c3c58edb1d8e3d8493987c91de249e28eac91d0c820b343cf957f1f9e47527d8cd17053e24743b4984b1e0e246c17f8c3716b22c7c7978b0b1f02245c48a915f320a618472992532286321c63882ad284651547d88e071c0a380c8d391ff071e0e240d2907f1c2e2db478c94cb2b8a62f498c911d2fee2a7cb0a9775330e5dc47c4934527065b5464797a71efa32c43cf8e3123a93df679194f1123e3df4680961124653ec648d82ab1f624d246ec9180addf1ea4b7751e5923a62bc85a891f0c8256da9f9c2a905563ff4a1a94c5122a633c4278f2b287e245c14f891d055a06240ec886726c64fcc33692b9123256aca5a8fad23ca5f7c22e840f07ea5edc9619207315e234c465855121ba64628f2c91d26c63eb4336884f262a3ef4323863b261a479479695b70fce247ac67c91905e23ff415598cf1bb64ae415494c5122a50d448f8849287e245c6ea962105b6406c43392bf1e56434414f891d055a56aca5a950b1dca3eb499b8efb20461aec351907d189a137c2d49497213a3f1c2f695b49bab633c490891f05e24c840ec8ffd1c0e3ec46ea91a51bb20aac6ed838b25720aa4a628915286a0ab414f818912360bfcb928feb2c763e449a98e151232460478c9455211e4c840c498cf0716076448d82f11ffa381c7d88dd5234a0aac6ed8dd912420bfc7f58f911c2a3c64784891f2cfe5bfcb92839105525314795943f286a0a7c48e8fad31e2451a847d0230f0a4242c67c92105e23ff415482ab298a2454795943f122e50d414f891d055a0764c67908f05a60b547b18fc7222e07c40fb8919123e212471d90b507520e941c4943110ce5884341970b2e1e542c9cd8ed10f3263047d78efb24f610f4b3790aea863531448a943f122e2124795891d123650c4a0587a1308655b47f5974d271e39247fc92072d0e126c30094b1212138ee99081d91ec624647e39117211e0b5416998cf05e23ff415482ab298a2454795943f053e24741568189034a3854c578e0331de3ec471d8dd5015d3d8e48f8f63211e0aa41558ffd286a23e416a82d3319e531448a8f2b287e245c990818903b22124908891b2e96423c15482ab1ffa50d447c943f122e484448d94c5122a21240e198cf053e247415690b507520e248b494310f426234c45574b834a3f9470190a11f6203346ec974a9ec7423c15482ab1ffa50d447c81c3319e50fc48b94c5053e24741569321031207647848e15123e42d41d483892422246c8b494310f4262347b1543183b250c4a168e052451423e9908b5905520aac7fe943f163e3cbca628b0b1f02245c48a915f320a61847299435053e24748a18c8718e232c4c8b908f261637246e695612dfe3404b51941733d2595c88e926516da345c82e926b1f123dccaef9674a617633c84782a905563ff4a1f8917286a645c48d886719620bc4a6289151e56457c58f8b0b053e24748a18c87055a4c840c481d916b24c2cae0930b319e0aa41558ffd287e50d4a628f2b053e247cc8b891b05e2245c48a891d03b242cccf99083123157065cc8fc7222e24645b695c1296a50cca4b94c128523c0470181a5123e42d492c8ef71a2e377ca4e956d091656f2a4bc2f1292d67ce433868733e617b4b7c59f38d0e103ccf9927b1ed54c2e15482ab1ffa50fc48b9435322e246c43394c5122a3cac14f891d2616633c84782a905563ff4a1f8917286a645c48d886719620bc4a6289151e56457c58f8b0b053e24748a18c87055a4c840c481d916b24f0cc6782a905563ff4a1f8917286a645c48d886705e2531448a8f2b053e247415681d9260e4c840ec818905520aac14f891d1ffa633ca408389075250fc48b99171236219c17894c5122a3cac156901b0602247c4248f6d123a59dc48c4f6da86250b493d8e0529465abc7b6891928aa542cb28530785b6247ca6096f90bc217a42f685dd260e5704ada958f2d163beca799834a7872e647e3911712322db4ae094b508be3eb4bdb98af1a2e42d448f88491bbe55b4ade93c30942127cc03530ba616247c899952b0bc2) (ReplayFast.packedGroup 6 0x409ebe690e7204e247ccc88641213665fc42b93212ffa245c75493f303120764c19959905ae0b6480d929720823cb41fe83f51d4a42d4bbd89209d4b247c3208857122e248418a920112325544ad5939b266e3eb43858fa3217a137c2658ea51e323d448bb8e9323fa46cc2a88f5f1dd6033c22997f520a956668739027123e6644cbf88572ffa245c75493f303121e7c33592e512420c5490089192aa256ac9cd966aaf9b439c84d9991123e65fc42b97cd2b325bec48d866b2afd439e84d9991123e65fc42b93f32642076448e945107560bb4be680872ab2566480291bf1236439c71a8fa71c79409e9f98fe7204d6796cf292972081409e384891f116e6644320909b32fe215c9f981d9204e0bb4aee984d27e2452c8aa84d11112226c94795c71d023abc75d91faa04f190442b902705b1426e9f9824f1232426c468824712365ff448b997f1d5256ac9cd94c13322247c42b8189124239cc18a976527e62464cbf93212ffa245c48f909b2b76091c48d8ea92b564e6ca60999110ae076477f807d1dee524c1fa9385123a51441d582ed2ab240148df90411c6a122c7d3900eaecb50d47bc858d2eca1904bc78709265e61348449336aecb4c840c481d9123a5144bb296fb200a532c7fd5385af024e1284dd97f27e6091c48d99912982247c42b81d91242426c762807d24262474c1999ab01665c1284dc24712365ff448b997f1d524fcc12789192b564e6c12894c13322247c42b8189252a426ca9c8f012ce642d448e86411d0a06249f98251049e50d4490824712365ff448b997f1d522464ad5939b2aae554484d9673123a247ca6099910c824cbc7bc92951e025f5499b8fa310ce4aea742d7ab2cd23e8acbfc92103122454cbf81f7024a3a149f983152b125f3cc129099277e643c1ad93f3122a5624b01891b123e5ff448b8f112022093c12894c127e62454ac4960312365f3c18a818932fe07dc88b81251d0a5ff448b891f03b245b4900981d1d8a0ea4afb9099123a190496b88472166219cc6296610faa40f494b96eb253a444477a8f8b240d4efe1d482f3277d40f69f995892c06246c0c48125062a65fcbfe891725ae247c762891d318a219cb3087d529824df478882dd017e484c94a903d25763e8aac4c3150312664448f93f303b2562416798dd255a091c48d82cf26423c440c4997f123e4fcc47b99bf212639cc8d680b324264a547808e95257a2472956d16d1d8a42d448e92ad0f3e3f3c7a35589831265fc0fb8919024a3a1448f93f32b123c44be694fb123a0b9ca41934eab1324640c4831527e661e4cbf81f7024a3a1478897fd122e247c48d866b2b1251e417682e705924c4c48e934f2e3e59ac7b38e59257951e60c4997f03ee04947428f11123e4fcc17082fd01764d3ccdf909323594d3e18a916d303a0ea49a75991a7e606240ec82f1328a08eccc882e1123651e448c818927e65ff448b8921062a61e4cc898dd328a246cad584fd31de4fcc48f97fd122e6644ca29331123563be76298ef123951e648a812532fe3c440219479017646bc0578921033e66fcbbd4ea98a2a13e47bc55978f62403ab8bd94512360bc40ec97172852565cb148ef91d52429a9f9d3f31231477ea5191dea7e74fcc48d8ffd05520aaca62943f286a0a7c1569321031207649378391071e0e34c6782ff122a213c7958917123a3c142a9928907fa3f9485694bd28ce247cca486410fa222dc8aa82db220a3a449a458cf85520aac7fe943f298a245479598cf2642245cad58e6524de0e34a1a884f053e2474156818903b24dc4a6289151e5650fc48e91f5242e19d433d902b122e52d426e881b295e49d4b0752179f5a485c48f5371a6e24cac9ab8efaa657247473487650c764cacafe8e152e79654e54f9952a4df247c14f891d319e1904732932105520aac7fe943f122e56ac9f98c3716b22c7c79794c516163e0448a915f320a61847298c2124a650d44278f2b2286321c63881d91242345c9378d012b62246c17f8c3716b22c7c7978b0b1f02245c48a915f320a61847298c2124a6213c7308e691e124cf49ce96af1ff23924796980f246e5c4cc5e941733d24474b0a9771268a499c9358f731f0a455c93196252a5a32c416a867732424a4aad8d5b124b644748ea928907fa1fcc6969579153e654aabcd6152ee24d14933926b1ee63e148ab92632c4a54b4abc8cb0a3ab0a7c6388c87123a450c61b8b59163e3cbc5858f81122e24548af990530c2394c61092532b62496c88e884f055a504c7d691d5196249949358f731f0a455c93196252a5a4d14bb89615153e654aabcc6772afd475633b91d4a4df345c14f891d319e399415482ab1ffa50fc48b95ab27e6246c61b94c5122a3084a1a8f2b190e0ab40ec926f19624c8448b8b1f2af2585448e8641122a213c0ec8d0130b656c4a1b92f8aaf32d645858f81122a457cc829579246e505aabccb591e5e2c2c7c0891522be6414c3092372af149be320884f059a19dc813d287271655faa1bc915109e245ca1b90272e2656c47fc8083019a52d440d99aab0b731c4bb88c71123a450c9908b59163e3cbc5858f81122e24548af990530c2394c929925b223a4d14933952d30b65894b6a926f27063dcc7c2915724c651eca178b6d2632656c7c45329986e2e64b808b6d324a4ca2732d3210552)) (q (ReplayFast.packedGroup 6 0x19b40c4891725ae5c2c433840d1d625e429eecfe727b9491ebfe8d01123e4fcc990818903b22d64923891716424fd4baf81f31e5e394c48a8b0b1ef62124283812b219630847f38641311e4e1c91b986124a64d6c49093f32642491c48b93f52ffa23e4be78cb10bba432c6108b591642394c797975f122a247c7f3938730c2494c5859237311e19040f98f7b025e04ac28388491a0206240ec977b1faa3b1485a83a918e2600c84392a1123e19044248eff00fa484cb2a97ab301259a47d19730a5434a849008c8716da4c64cf494132896447468b926524d63dcc7c2915724c65894a969345292a5dca9add08126b6669495c89211a2e4b748b692012f1e321c7ea8c7107522db48a1931933d2512c88e964d32b255fcc6e94890f3e5d44b0092871dc64e2cc26879b1dba600c3e095c2ac9b245c0f98cb12f9e4994a09926b1ee63e148ab92632c4a54b49a2977332225934c048eff269152569a4964ca827245c6958d2d282652549f0832d06520d3478397f91eb53e8e2658fa2a197491c48b81f31ef604bc09593f52ebe2454283891f10924fcc0c481d905e224848658f2501fa2464b868eb111f217a416e962920d608e4a14907100fa484c84f80b51b964284bfa941cae1b5ff49f9994512365c344909247122e432c48c80fd03e63dec0a88f25123e5d7c48a884927ea141c71781892ef60e941d48fd526a60bc409595410cda04bc0ec9981240261e41968ddd047250a48388eff00fa484cc79909f1fc63c2cc09958d26e61b0ca0e9499214246c4a2c825b04aa467a6eed7fd27e6651448d866d27ea5d7c48a85073302247cae981f31ef604ac85982f10312076417097d11bba48647e49716a1974fcc48f97fd248e245cbaf891510924fd42839945123638bc0c4970d12425dec1d283a91faa4d4c17881f31ef604acaa090b30cda076486582f1122e07cc7bd812b27ea5d7c48a8507123e21249f9818903b223e42ee97cf05ba58a4a14807d242602f405a919d015e4284796941d1c4247ba865d5d333024804aa889192196141c490998126a63bfc03e921331e63f8cac694550d864684a4c91dea19750a4be88ddd2cd648647849716ae1b4fccca2891b05e2491c48b81f31ef604acaa0891f2ffa5d7c48a884927ea141c717866d03120764b7c970d21963ac42f482dd2c522484aa89429123201f49098fe3016a3ea4a3690a126e65072923d2472ffa4c840c492d71a02247c9f981d916b24f648438c871f5a3f9c42386411242345cb8d8c712a6e5dec85a83a9074a665c65896d11dfe01f4909891916da5f649f996d100fa2464ad592131dfe247cbfe818925ae3f9c49095372ef642d4b8d8641108e3eb40ec88671fde5ad470f9879081e595485e93051f8a3a2474c99ab0bd202cc7e357d9923630dcca2964d32223084bec90bd1e5a125c8d98a89019e65d492296cf27c22a7ca6e926924623c74c7b931924a65fdc92d911d2dce648ca489809245e3e22758d1170bc23f1a923d7fd03124b5c48f93f3108e190449098eb2ef642d448c95ab09ba491c7f78eb12d163d42923d3f31236491c48d82ff27e6651448f818925ae3f9c49098eb2ef642d49aa89192b560e941d4971b0c82211c78497d90d3e3cc4c5680d101a620648a6964f1c92016c75558ad923e190485a98ad26a93cc6bfe93f31fce247c320891b328a211c34f97d903124b5c490971b1e123cc47a696f9310245b4900978f26a60ea41da89192b561374c56891b05fe24849f980cd1f4e593ca519395043602c405b95b3234e484c7bd8e0526915a2e9fa975f0bba5a2a923c79f322163aec75891eb15b62b478c9246b15b3cb40ec91b3015e62b424b870b2e7d491e9239404acab595405a9596ada33eb448f86412ffa4c840c492d727e63f9c490971b2a6e5dec85a999719620e941d48c711a2e211c64390871a022d64b6892b90faa4804aa8891916da515c89d88671fde3b0cbea99110f625e7499b8c351512612c7d192452496103cb139269238a1a44c7b8c212cde494c2f6925b17324fd488e9701163e66249329319309251f2761d7fd123e211c990818925ae3eb49f98fe7124254dcbbd90b507520e94b6886412e36665ca2b8fef10ce4ae448c95ab16da48041da95510faa32c468b8c87210e07645ac90bd1d863c647d1840f260a3f14c258e891d32492c54499ab0bd25844922945927ea49a458f9989240e63dc98c98ff30925e2a982cfad328a4c1478d8e8f0d621aac3ab545792360bfc9f9994525725c6c48f8641108e3f9c0c481d92f9e4c6cb269911309a4d2412190bd2fb21a7c3858f191e5a125cc0491b3122a0344a62914d1ef6515c886c0b72c9d5b469f9891f2ffa4c840c492d71fce2484a9b977b216a5c6c6388d170c82211c7d68c87210e34040ec8b592a2a6204b9896d112363f94ca282ff1842595485e910d31f61a7c78c97b519623b5cba0824926923bec9509039248a6624c259201163e49a4c3094e52aa2532c92985e9265154de3208847116e1c243e89949309a5454a9b571b923e211c99081892ade5c6c82457fd923e4fcc0c481d92ffa245ccc8997f1d52215c84d90e70c825f34813891b05fe60348b095e527e63f9aaf2d83f32b255fc9728f2d1242246cc068917062a0dc4bc789192b565ed4c7d8fad2bca3c249ce8e492c9d) (q (ReplayFast.packedGroup 6 0x18ec942813d02763a6448e863b11d6238c59a8b330ac2159c85a887b115a37ecc7490dd23661bb4c3e95a09d333a64bd895ce9d331c24adb5285923a5adc9f989231d8a272cc70818b1232234448f8923116e1c248bf4eeda7e6248cb5b8ec51dda42d448f9285123a190474c8b3516663b3448b856127e6248c76288e311d6159c942891d22b2247c3208eed216a5adc8af891503b204f438495b69d3363840c58e98a50b247c94288471dda42d4766891722be24549ba811f2fd14a167628ecd122e457c48a81252d6e4a1448f8eed216a45bc48c8ecd122e3b148af8915024a4cecb5b91a3222a178494293f31246234474984df166a14cc79285ed123e3bb485a808705da41cca60825120c63b3448b933b27e6248c48c928312361c94bc0955ea0c7418c95c87d92f364a547cd8eff2abe4b44a069438a0e74cec9f9892320e65ada8b7c91d0c823a628d1d33b27e6248cb5b8185030e4a548398ec52d6e3b3448b915f122a4a14092891f1dda42d448e86411d3141ce97a872520e53bb648f93f312463b3448b8b35166615842b38ec51dda468c48e88e311d645649f98923123a1904b5b8ecd122e457c48a81d91666246446887092a1a56dc09e96829d334fcc49196b71d9a245c0ec891911a2626474c916ea3473bb4b5b8ecd122e457c48a978726ea3b14b5b8ecd122e457c48a9285024a4fcc491882711ea468a839cecd122e457c48a81252d6e076499d8ec5123262649f9892311a24a14839901b1dd1468e8d18919252a23447995375a6764fcc49196b71d9a245c762884713965fa49ba85152e56674abf4d3f312463b144e588f52d6e3b3448b8b3531c2414c0c58919222e23447498f330a6214d4bf44eeda6764fcc49196b71d9a245c8af8915166a2ccc2b085671d8a21ec77688b7123a5e1c475903f12324004a28891aab9f1df4c74533ba6764fcc491533b91e63b12766d6b71d8a3b3447a933b122a573c48c88d11bd22cd459998c303b2591c7208ecd2d6e3b1447a9421123223440c593f313964cec48a8e37109e076417698a129d61c248bf87390e761a5c8fa8912a9d73b1476688f32d6e0bb404388f5284206146f48b35166605d4a7581d912264d849ba815102a650fca298f9b1c4a388c97d91ed237a0ec47234e41923a244c0f993611c8250fcad68920ad4f345ca314ecda7e6248a8d1d5772d6d638647a95669c6f5adc76293f3124623d471b8dc11b7a37140c2941f313e50fcc704e379c6e3b148d193f3124623d4b5b82f11d9a4e24a2982db26ea414cb5380c112253b3676291a327e6248c47a96b703b2559ca1081cd122e457c48a8ecd024650a47cd9151122602fc97d4e37923a38dc9f989230e123b1447a88eb11c65adc0ec9321166a2cccbe287092f7e42fabe2d421122e457c9b6933f0ac25f1448a813b239e457c48a8b35166642d443e8875297a06aca65913ea39f473c78c99d92ecd38de9f989230e123b1447a96b703b2072496690bea6eb04bc09198e1b1c2245a8d1cec511e64fcc491563991e6248a762c91f27e63b1449187092ab6246271ad1b91c6a6392c81c1893206248a762c921123a3b149f996389d8b3b144915639ac72247c48c91a3216a1f448ba51a39232247cb1c98873206468c48b915f122a2ccc0eb96b72642247404381a50276559ac81c18b320651aab1cc91f123a0a8c49091a3122e58e4aaf871b26e958e648e82a32d6e468c48b93f312461c8c3908f272c726244489555fa2be2454b5b891d2abe0494043932103ae4bd41768251049e4bec71b934d1ca2392cbac982d1225392e48e83af0352392c8df545188ba2344bdb51a3923e4fcc49196b723464cec48a87d128a214242818ff1302e2462a28d1a326762454a28884927e6248c3e888350f1e1a2474b90b9123149ee93d869ab207234448c51a39232468cc81891f27e6246cb5b96df310e5082b6fd6b727e662744915903a7e6248ca28933b122a244cc81891eab47141cad15903ad6e21243e88e8d21a2568e7958fe6a3474fcc491891911a2061c0c2818b28a25adc99d89151226468c9f989230fa2247a8d1d1a32b4645e448e87230e42640c48d96df123d39063848fad12264cdcbdb901b1c81491e38d8922ae0b2344b824fe783b23f82b82d02b22e55146a2896b727e6248c384891d0e361c940ec92f52e0a07cc489581792462344c0b5451a7e6248cb5b891911a2605c3e8891eb02f45e4c059816adbb3cac27c81c89d372d6474d55779b76370cabb56059f5a581274dd6d51d365b729f9c9132d6e4c840ec818927e6247ca288fe71242491cbfe891f27e606249ee9945123619b4b8593f52ebe07cc47c89151ef6141c74696452ba62124cc087d327be4804a4489bf2aa2246471694e731e6117ca55872f2f6d4f7e47c93df334a4ae43e9948931ba50227f3d3f31fce4fcc48f97fd248e4b9c48d8189262e491c48f93f32ebe2454424991103e63dec09593f52ebe2454283891f1092491c9f981d926c642ccb14912728523bfc03e9213016a447c8508e552015644648d994532224b9298bc91725ae4c5c43393111d625be2a28c91d28a20eacab782ed010e556480291bf1fca37e471a9869213e3e9c48a8fbf10923f9ca908fdb27b612847bc8f2b31694b9eca2991125cd5c2ebfe93f3123e491c9ee99451236) (ReplayFast.packedGroup 6 0x585458f88492df65abc68b8921219a3864be58b6d2ea65dc46958d2d268a0d34a96948b2db2518aca4d3f33291496ec89995d2276496abe4d3f312265f247ff96b7123a58e4c6d92f525f625c448d913b186a5fc404394c105da2d640ec8ecd19622e6463990f7323a245c58f891916da321c806937d2e722c34b678f81320a4c64af595df29e2323cb6a93831842247c9c493b11245577e48e96b72f9258e417698db03b25fc4043991d1ffe4bd497d8971298243dc48b937d2e72321c6398b9916da2d6458f8f2f12325b3cc7b97011d9a246c8068b0d1f02641498c95eb2bbe4d14c51911d196254b479196a6af93247c7ff97c92d6e247404382ed237242d40f1932120c200fcb2197ed32063d34c72934d1c464bdabe4ceed22e25f24b5b818b222a5adc7ff891d2c56247c73e960d29824bd2830d6b7123a3ffc48f90611cfa62444895061ad6e247448f8eed1ffe4184c40989112254186b5b891d05da247c77681e3010e3ffc48b9061122e5adc48e808705da247c9908f4d03c63ffc84096b7123a021cc2882ed335237f448b891f1dda3ffcc6596192d6e24747ff8087123e3bb41768917108e078c9f690d126a62484b1e964330ce244ab1ed1712c7a062ca7e81ceac33246cb0c8912a1034d3484090b52c8638548c58912a0c346e48b8818b2f9241844895081a69a5adc77681e322e25f248308912af933bb442397c90bc6420481d58cb83c6632c71198e522e258f40c590611225614648f9851248e640ac28c91f311219dcca489171dda61444894f4d923e3bb4b5b891d1ffe3d3495289189e9b245cc40989112254a9694296b7254a246c49093ed26a619b47a68eed1b7e36ec8808039123a021c0f182ed015e3bf47ff99952056620c8be91bf2c8637f487989129fff5adc48e994b123e078c7ff818b31c22464c058ec51c6e62fcbc389171fc2244abc3c11f02463e6ac70d6b731b66384a0f81231f353ffe48f891d12325adcca581e3250a602ca35950d1ffe42d4bc382a1053a3e6ca628efd20a6445c80093b5122540068008917250a3bb448d866d332a54544338f270a1a14fc8168ecea0df244c54f93d920dd622648c9889123d4cee99d8ead22e539a62f89012a47f4c64ca051b1a3622442bf8d7f12d6d490692093f3247d666e3cf999a9cc7399c17f891b1cc639a480d92feb3cb6794969517b8c2e45eab21d6431c6a248aa8ec1d92d6d66a60ec80aea4f7094493d5139923244e44914f0385da5adac05d8db30153866b5b8e19124564069f99900b1fb4a14c7e51b5830e46d2bfdc187236949169908b59248a49a2caed8613226657286ed0dd123d5816bc08efb0c765812714cec51c6e583a793cf272c566264a5750ddad6e0a7448e82a92a66437471492852ff654340c594209c530a7448e82a92a66244c9428e291e064374bfd951f2c725434b9b818b03b20734cd482f1322e63a448d97810d0e5472cd4c2a921ba0a7448e95332ff60764942950d0316073488b8f032e6e547cb1c89131c5219eccd487b331d2586c48d97812a3966a633d8847123a190448b85132a664a14a868ec51c6e547cabd933733524524bd58e6b0ec61d9c26e9785240949069208f84a1bb0ab4ca558e9a0361e2c16d5567a86a559a6fdcb2121e22d647975321a6425ada920d3f324815816b028922a2f745ec4915385a70a248ac4ed89d12453a6638489229bcf379c49155e7abce248aa28d451124563aec758922ae0b5c1449158e1b1c2248a942c8d1124539f673e8922a5ef4bdc4915949b292248a8a4d14912454ed69da8922a05b40b4491588fb11e248acccd99912456656cca89229d1b3a344915901b202248a966d2cd1245632ec658922ac1b583449157fbaff6248ac72d8e5124562fec5f8922b0cb61944915781af02248a7a6cf4d12456166c2c8922b04f609c49153eda7da248ab2dd65b12455ac6b588922ac87590c49151b9a372248aaddd5bb12455556aaa8922a95f52bc491542ba856248a825d04b124540368068922a19b4334491501fa03e248a815d02b12453ab64638922b2171c84491536d9396248a99dc8ad124546963918922a67f22344914e378b1e248a762c59112453bb63e88922a2bf1f6c491557b91c6248a99bc8eb12453f9e647914329e146c60ec807d23616146b5b98511fcd5b2664391432d915fb670a97eca96f215ca5b98a590ae6292767c91b1d9e454e48b891909ba454ab02c8d12c0a4cdac52c3fd20813b9e1288ee6a79724649e5818b314a246c123957b0bce4f2aabdd3f32ace04e409b957b30a6244aabdc91f2ac62472c52d8a527e6248ac52c91f12324f2c0c59683122a16340ec98a4a07740ec49153cba796246446893f312453d067a0957a9d374e0c74d5523aa46248a9e5d3f30f261e64a35891ead074fcc491871b024a4fcc491891911a25a0c7ff891e9f9704a401c8fcb279544e62c688d1227149ee09493cab017248c3e8980aa7b74f6c93d4de7ad6e1c2448e891b0e3651826f1cde31bce02ba766cecd122e457c48a8eed2de64fcc49196b703b23b1447a8e3705da4cfc14e82a1298a627c01c91a512254cfeb5b8ecd122e4cfc99d8eed1c6e0bb49b692fb2636406c48d8867321538de71b96b726424fcc4918ec511d6238c766891722be245477696f301063ab40ec8b33123a)))) (q (q (ReplayFast.packedGroup 6 0x2464722891722be60ac1268dd300aa4fac8d589151e5a559c17f989933363f8c1268921109e0dc448c8dbb1b7e559ca309285278e4f94416882922f14f96490946112324c3434b93e50e663c1ca289096a2bf36fc6dd89192ace491c8af8e452d6e04e448b891b12320764c4c928526ba5e04a3097b70eca3bec2068fc4a2bf246422f8dbf1dfa36ec9239567123e50e6a308919250a54cca1c915f22fd4d96b5b8919248e5e04a3081d9250a4d94a8592ff1df6406c8448f0b0c76666c97090412dca3be2722d6b7248e3914b5b929900a607cc6df8dbd1dfa36eca308919250a3d2cbc0864730e219248158921243a09449db980129ea60bc3368f2d122a4ecc98a9693259e4ee498698271cd23782722c91b049a4fac48a8e45276d3d2ea308919250a3d2a97dd6b7329224749c181d91232062c7f49567039a36ec97d4fe392324a149ae8fe32a11559eb5b818b1fd2559aa29d6b731b60d64abb9294a48f491ca3094533206247aa29d6b7329224740ec94531f36518448c9887123d3e6eca581c902723e6ccd0891b25f64f2cccc8fbf017602cc9ea915125294beeca4891d27064beaa29d6b728c2076448c81cd310e247a923d24731b65adcca481d93296514c0e452fbad6e021c7cd8ef525f602fcbfd5453ac725adcca48139123a0d64a2959a1ad6e652448e824730a5491ec6d96b7030e06140c5891d010e6524a3081d912324a149db8917248e3bf409c98992c726684176929512360b6cc748fcb1dd2245448f99952b763bdc22f935d2f25491eca4891d269a58e49c1594bad6e37046e281852acd3a66b5b92992fd55186a308e9912395186a308e9932915186b5b94611236021c176994b248e4bd416e8ee727064d348d2990b1d925adcbf589129d93245c4898ec93152553cab380bf236962a6c5489191e02137c94a91391fc646d2764cfbf1d9202d48a89434a8c3491ca3096b6a44b4fcc48f565dad6e2d64544891327b22a7cb2e9225122d4226b5b82ed211244bc79a5383ad6e36fc6e2824f28a541beb5b8a9f20de4e0cb2c53f3a7e6639a825d3f3209558169f99604a6774fcc99d5999a7e66662c44d3f3311138a69f98e28b1b74fccc6d5639a7e658e2806d3f3201945ee9f9917aa70b4fcc9c24e99a7e63a62af3d3f32bcd51469f99450b1d74fccc755531a7e654c289cd3f3227150e69f99438ae0b4fccb825523a7e6548ac05d3f3301538669f98e18a50b4fcc9425463a7e6518a7e1d3f31f854ef69f993bcad4f4fccb53546ba7e651aa8a4d3f322914ed69f993b4ae6f4fccb9b5995a7e66652b49d3f32d254b369f992ccb1fb4fccc7e5865a7e66192bc0d3f32f01621e9f99886b04f4fccc1357bba7e65eea76ad3f31daa248aa8fd3f32a3d596e9f9965aaab74fccaad56b1a7e65ac2addd3f32b75558e9f99562aaab4fccaaa54afa7e652baca5d3f33295503e9f9940ea8574fcca1553b9a7e64ee2a86d3f32a194f1e9f993c6b10b4fccc42502ba7e640aac85d3f332154db69f9936ca48f4fcc92351a5a7e6469299fd3f3267d38de9f98e369fd34fcc7f44ec5a7e63b12776d3f31dd9457e9f9915eaa674fcca99517fa7e645fa8bcd3f322f155ee9f9957aa66f4fcc99b4e6f923a31c4737973aaca7594c83b565996b25964a3996d4a44b48947339144a44b2a2454f8b1f244a5384b79594196b24c64ca08e9aa1e343c45ac923ea1ff308487f995b1f055b165ac96c51d3551cea399226b1cf6524c6d8eed2a66639ab9dd1432e753f1648d866d1f89451658f8917244a45147c1507798e6321c83b5949b292247a91fcb0b122a581c91b923eaf275e4c48d5949923a4fccca489171d1a246cbe498db2c723c0c0c38185327a244abe4d6b7123a021c9f98eed2f9224544249171313a623c41a951d1e5645d48f693f33292245cb5b891d010e3a348b8989d2a3a5f2448a988f1bce4014ca59903284147b68f6994b320607226f3d0f1034a379cc815005a00a2474be4891527e645d477688491fca422c9f98eed2f922454c4e958726a6212441a85090a06652448b90f12a3a45c4746891b2d6e247404391bf2c86407cc8189192fda42e40288de31cba4aa28bac2ed2d6d627648c96b70cea19ec746891b27e64a14815989d28d545c685a93f31dda5f2448a891922e245d47628e3732165052746d7c9122a4fcc7468eed1092568c86896393292245c781891d29824e24ce18912a9834fccbe489152b463bb442490d13292245ca609949122e43c45ac97c9122a4fcc7468b991bf62c845858f811d9a6414c8998612e023084a258c872b463bb468b913b2d6e21248689639123a0bb47818185030e32c45b69319010e31cc097943f28a65cac7cd8e23186a5dcc68091ed237a41dc9328195170657ac93093832a5a5b54a319625191e5594a789241193a538ca619262a9834ed448955a3b2924fcc48b81332b464ed448955a3af9224549f985090a06568c80f9902ab47652448b97c9122a5adcad189129e075084b5b5949a7e65f2448a900d32922474781891b2982586c489524d96164934b5b54c192325adcbe4891527e65304c4781d9123a4c84043891b329213f4c2c82492e5634046588b9916b22c2c7c09269046630dc121934d2856645492d8971190e31cc97d989f1c0606941578c9b223a499461098612e02) (ReplayFast.packedGroup 5 0x245ca8a891ea09752949128917248e5adc433946120964b5c96690bea097518448c904b0d0e1a04b9b9533123d622648c924728c2556c48f5225a94a246491296b703e6491ca3081d912324a140e6818b2a1a54cc48f54a5a48e518448c9285123e54cca8696b7294a622474c891712320764722823b2fa243749a68e4d248e4a14a30938d1cc64edcbc08fe93202627c48a8f2b27364eec77d5889923e2464ab19246a76f5adc48f94a5248e246448d9563322d3a66b5b89191d324edc86e988921c55296b5b8e45248e51840ec8919250a529409881f32fd64edcac28dc31b8a437412798891ce2580cc83891b2f02406c9da98fd103a204c9de98eb1f794ef69de98652396474434f54a5ad6e391492381d91232245ca52904d12365b7488b86151c9a652caa78187252a43747389832adbb491c826891b1c8a5b74a4994a52872247a738d6b70f3e39c2a1cd46112324a14a1c8eff08be4d74bdb96b710ae190448c8fad314a1cc499783fd2a62679486e8ef4a9275b74826891b248e247cb5b8917294a524c33784fb07ea518448c928510ae51ac2f693852d5e50f49cd56ddad6e413448d9247294a245c0ec891903163934b6e97812056413448d9995123d40ae815840f22c960ceb5b924728c2076448c9285123e54cc3208857314a60cca0290411e5a0fd4c5091b32b6e5eecb58965b1f4e52dc785933f310a3bec74084d129923aecc55504d9c8a491c82696b7294a247c42b82ff048e666ca3089191fd23b14ca598532d6245247148ed4a09b491c48f953328c22464942950ca94b2454c80946112324a1448f95332a193916b5b92471c8a3e9ca5296b71c8a3e9c8268e4525026224c4c80b7313562669408e453132491a826c91b049a015417f904d06e22482a52d6b700a607cca528f0b027236fc6de8efd1b762464ab3959324f64edcc0089151e5a2484bc08373109e3d0c48a982728c2246427c917b271e42b42ee85f12676404c336930c9e873d0c79293b5122a518448c92852a464c5428394af0baa3782c4cd6b7294a622409c81d90392062c48b8919313219ac3cf825127965a0c8d589151e5a454cb35866b0d5e58e4aaa566b909e1a628a9c66b122e2464942884f261a219c37091532cd54a06b5b89171c8a3e9ca528f0b01aa033c09c8dbf1b7a36ec923946103b22464128956731324a0472280b73136636c48c8dbb1b7e559ca30928528d6247a940d27b2356245479680a305b65e0480d80bb271e626c940884f2d664d94af38fbd13164732a52d6b70272529405c80b720a662249c657bbaa66518448c97bb1cb65c12722d6b7027236fc6dd924703b2)) (q (ReplayFast.packedGroup 4 0x3f9c7378f4120956406a308919250a6404a869533123d4eee48f96b727762454a15891710ce518448c92852a663bb4a86818b32024b5c86453bba856245c6dd8f0928c224649dd92252ab658e4806994b28a6247ca999604aab7518448c955b123d4896a3089193016247aa15d461123250acaad891ea8575adca3081d912324a14a15818b2a1a54cc48f57abaa661904bd54dbbad6e36ec9128c21311230dc48d94a5248e51849908b5903b224649428b6d123e3404c7593f32a661904ab1951f1dda211cbe58b992a1a5cc465893372af6062c71b8ec51c523f94a109245309a245c58f902f26364c2496b925d21ba4424c5e90c72e2231c4bd5885f122a2c2cb039953249a1ea4b0a94a72806656c878923721fe594c7c1994124ca5a74b998f412afa5a9a6ddd6b7244a622448d94a5248e51840ec8919250a36ec6e08dc31dfe01f417f891f31d64fcca9986412ac63bb44238de92aee553ca86972b122e145471b8e29218e5eacc26892126a6565c88693dab2bb245c68b8b1f2286321c6108c3712364c845ac8ecd16da246448a8b0b2c0e654c98c995d2c2a4474a01973b1f8654b46818f232b76518cb0796c9307e3dfcb6256079616581a912d6b73112246c9238919322e558c48f504b9e46518ac44d889294a412c40a922526da) (q (ReplayFast.packedGroup 3 0x3c24a308919250a636c9da989b122e445c77497929c53640c48f540fa8c2246494290b5281e247aa15c919285651849428e292a1a54cc48f542b923e5adca159561122a4eec48d932116b22c7c7978dbb1b9a3724784946112324a14a9995632a3e5bfc424950d1962584476299170c826134c968e1918e26572ab0d6b72776246c17f8c37264236ecab08b6d16b250ac58f8f2f31ee492c78493d928c23b3448c92853202386468b8c71123e54ccab1951f301654346589611031638a4c8b97011e92507c6109925108e1904bd5984d0f62666c5449349190e66248d89143223a4c649cf8a9f2bd62c34b2e906f2d9a) (ReplayFast.packedGroup 2 0x12265adc6dd946126420764a15891d010e6524b1c940f1c2a640c48f5949a8566524a308919250a38a485a950d1fd2652c97d4e29ad6e50ac48e9321010e36eca3081d91c2a38a4b5b942b329224749c1934d030e0614a1a82ed325a246c844818b1b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000802000000000004000000004000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000802000000000004000000004000010084000000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000802000000000004000000004000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 158, 205, 215, 230, 235] 0x84000802000000000004000000004000010084000000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
