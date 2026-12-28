import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21c434867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11518d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x124818)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb7d68236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d53a8)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec4f89b)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc7d8830e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdd5b324a)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d82a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe75c738c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4d81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x102dfe260)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x104169) (leaf 0x133836))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023f47c881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf25dd256)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x128820)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcbd9031e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x10616d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x143856))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1422744681d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12e8ac)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x11a804)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xeadce252)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105603262)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437851) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3945a8a5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x114a27)) (.fork (leaf 0x1aa2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x110a1f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfedf625e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdedb624c)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf85e925a)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1298a2)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd1d9c244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x103e00260)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3b47586b)) (.fork (leaf 0x11218f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x109145) (leaf 0x11d88a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c460881)) (.fork (leaf 0x10f19b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe65c5388)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xcdd94242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc658523e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x13a2544681d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf025c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5d64234)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xecdd2254)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e06262)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd7da8248)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b826)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d4568a5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f8ae)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12681c)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf75e725a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb0d5a2b2)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe7dc838e)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023846f8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd0d9a244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1035ff260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde19c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x10d18f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x125643484))) (.fork (.fork (leaf 0x103145) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e478881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe5dc4250)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x121892)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04406)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c436851) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1622bc568ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe45c124e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xcad8e240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18620c21803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdf5b736c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x17a2844e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf95eb25a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe9dcc252)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd259d338)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150870))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x131832)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c62cc51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb224a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5)) (.fork (leaf 0x1422744d895) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61cc31833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe6dc638a)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xced96242)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xda1341680d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260)) (leaf 0x1111c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc758723e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6d66234)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeddd4254)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x124898)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb8569236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeedd63aa)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d89b)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc8589310)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10915f) (leaf 0x12f82e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b3364)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x87)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d8aa)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe7dc8250)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x122894)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x102dfe3fa)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a169) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239464869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b859)) (.fork (leaf 0x106a0b) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f478881)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c828)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea35469855)) (.fork (leaf 0xee1d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722dc5a8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1288a0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x121812)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x15222414809)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625449883) (leaf 0x144681286))) (.fork (.fork (leaf 0x109151) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfadee25c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04262)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c436869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2dc578a7)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe3dc037e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0x16228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x104a07) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf8dea25a)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb255d2b8)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe95cb252)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd1d9c336)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x103e003fe)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xba16c2a853)) (.fork (leaf 0x1c629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b1360)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10c145) (leaf 0xbf57723a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x20238460881)) (.fork (leaf 0x11419b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668c5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xce595242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c4f897)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12781e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc6d8623e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xed5d3254)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb956b236)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b8a6)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10f1d3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da394568a5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1121ef)) (.fork (leaf 0x16a2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe35bf37c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10ea1b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfe5f525e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234466851)) (.fork (leaf 0x1da1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12689c)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11e88c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf7de825a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x129822)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd159b244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x16629451883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb035e)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44274))) (.fork (.fork (leaf 0x105145) (leaf 0x11d80a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e460881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5250)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcd593242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2844f89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043e861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x73066)) (.fork (leaf 0x17a2744a88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x106605262)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x102169) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c434851) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2ec568ab)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe45c1380)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcb58f240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12222408809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdfdb824c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e82c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea5cd252)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1318b2)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61cc2d853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdcdb2362)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x85)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe75c7250)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1141df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xcf597242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e26c4781f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10a163) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1171a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc758730c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11b806)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e2744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd65a5348)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b74089881510221fdc3fa87c901d222141a280b710890976079811e847708ec4d2425b8afe14ea11dc237047626ba079c9b101e603ec408425988fa11b2079c0bf01e5094e35b86bb1389094670881331c2508f611e89a6849f295c3b5423d8bd228fc2f5423b934a1de42c185c6846f22fc11b41b1836226aa11cc9a90d1629343444237919223444da833706fd03ce079811e846b043408f422992fe26ba0f6c1ed1369089e4d9821f142a0c2a10fc30f136508660998498842f0ed44d940ab8156159c4d6421593521de433189a909e224e434542139356057c21b816081db21f407688828423057c1f841ab835626aa105c5cb134908261e681ff8912119a0fec48d12e626b20fcc88b03f107ee1a08343023107b60f6886703f3223c08f41f78b9e26920f9c9ad091202a6054821c83df20c441a811a83db26d443180f310cd07ae19c83350231079e31b89ad091226da0eac315063604720e9ce2f1c7d058e0b18c8a83a3058c64441c382c6321a0dfc163190906ee0b18c82826f04dc5cf41b7826e2e720d7c1371735069e09b8b98834b04dc5cb413d827a2e420d1c13d171d068609e8b8c833f04f45c5419d827a2e220a1c14316e5066e0a18b708333050c5b7419782862db20c8c14316d5063e0aa8b0a83170554584418982aa2c1a0c3c1551609061604c8ae8829f053c56c4183829e2b5a0a8c1511595059e0a88ac882832aec0b38141155906060b38aa882df268c287416d933a0a4a0b5c39106fd05a635a86290d210596303860913890196032806100c617a43cf89aa82c731fc0008c8082c3069c4d5415393620bbc01782f4829b26a43488a2d0d1d052e5708ae30147153c05189b482872d9c0948b68827b2e145c3813b827618e44d68163136d04ee4d58161136d04e65ba89fd16ed04de5c9812d172903e62c789ae81372cec07c8b3c8017002c5a68b3b167a03fc005814702aa2d3404d8afb16162c740058b4f16662c9207fcb0f13ea2c4204dcb3d16762bc44f58af2801705a404d8155161a051c57f815315de053c56f80ff027204ec09e8143026e002c71e8e3b14dd002e0058a7c826f04dc545414382962a5209ec143154504ee09e8ab2827304e456140ff829a2b4204dc155028e02640a7815116422c8c5878b1116162bec57e8af115e62bac56c8acb01fe050409d8aab155a2a9c54d809b153103fe55d8ab5156e03fc0b24169966e2c920b3c167152e049454c416782762a6a0b2c5dd134d0556580812b1605051e04c815315d902660aa8165028e050409d8abd157e2adc5558aad154e2a6c04c8a9882cb05445664155829e2b6a0a9c15302a205345674153829e2b720a8cac500062b1a0a7cad3024e2b520a6c139028e2b0209cc13d02722ac209ec143027a2a820a1c14b02862a4a0a5c14b029a38ec71c8a6c829b002c53d414b826e2a220a3c13902822aba09cc13d02722a7a09ec143027a2a420a1c143028e38e471b8a6a828f002c53c4143826e2a1a0a0c13902762a7209cc13d02722a3a09ec13d028238dc71a8a688283002c53b413d826e2a1209dc139151a04ec09e8e331c62299209ec00b14e504ee09b8a80827304e409d8e351c66299a09dc00b14e904e65418137934229fa005c99d14e100260048a2b001504d60048a29001504ce0048a27001504c60048a25001504be0048a210015001e0048a130015001600289d5000d04b600289d3000d04ae00289d1000d000e00289cf000d000600089cd000504a600089cb0005049e00089c90005049600089c70005047e4d1899f138104764d0899d137d046e4cf89a3137904664ce89a11375045e4c6800a822b25dc005411392a6002a088c9510015043e4a6800a821b1fcc00340fd8fe2001a07dc7ef000d03d63f6800681e71fac00340f18fd2001a077c7e7000d03b63f2800681d71f8c00340e98fc2001a073c7b9000503963d9800281c71ec400140e18f5e000a06fc7a9001503763d2800a81b7194c00340d98ca2001a06bc64f000d03463268006819f192c00340cd8c92001a065c647000d03263228006818f187400140c58c2e000a061c615000503062bc8006817f15d400340bd8ae2001a05dc56b000d02e62b48006816f14d400140b58a5a001a059c52b000d02c62948006815f149c00340ad8a4a001a052c523000d02862908006813f147c003409d8a3a001a04dc4d90005026626b8002812f001c26a8004812b001c26980048127001c26880048123001c2678004811f001c2668004811b001c26580048117000c26280008113000c2618000810f000c2608000810b000c25f80008107000c25d800080ff002425c800a80fb12b4004407b8896002203cc2b5000901de159800480eb0abc0024073855a0012038c2ab000901be154800480db09fc000405984f6000202ac16d000901460b28004809f04f4000404d82760002024c1390001011e0608004808702ec0024041816a001201cc089000100d6043800080670214000403181060002017c07b000900b603c8004805700d4000402980660002013c02f000100960168000804700ac00040218052000200fc027000100760028025000d006e0028023000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xecc25084b2877b26942e48a3703ed0eee2a5812b0eb222942be43b9937211bc50f846a849f093c4d743b78d5626aa1d7c46f13710eb623889b887570fc44db43a98e7226b21d2c73713590e8639989ac873f001c3d6439d8d5e26aa1ccc69313510e5600087bc826704cc4bc4135826a12ba1c7c5c713490e2e2e489a4870b04ac2be437b90d226d21bcc86513690a16000828486ef219c4da4375903626c21b9c81913610dbe094813e806f049401b41ad835a26aa1b6c3f3136d0da61fd89b686cf0fe44db435d87ee26da0d4c1a91355020600180808327064c4d4435b8252187a110c2211359088e11189ac844b08944d642f585ea26c2179c2f313610d6634789a886af1a444d4433f902226c219cc68b13510cd640989b08667205c4d84311862226ca183c3071365042e08589a6866311a44dc432f8bde269a196c1270a750c262f989a6833317a44d341898ed626ba0a8c5ed134d03fe0cc89a501fe2d6c5928b5116a62d742ff8b3d16822cac0a88b0f01f22c4207fc30903122cf459d8b25165603fc0a840219a8a00846a34195832a26a2190c0d501a6046218fc9a50eea1534105423d934a13c411e430f97ae1af45ec430d913e22944e242c185822ae20c4c18916890ab61568e0686170ab4702430983122d1a0a5c14b15c90a7e14f8af4860b20544d843019bc6379422189b685ff33cc18e8cf485f7309c3a38c2885f335144488d4685ef1b240e7811f05e3001408e42ef98ca061463142ed986a30dc6138c291836284460942eb8e6226b2174c15f07f10b960c287930f2a26ac4d3844100ce0582171c15d02b626b43c989aa85c30e0c50b837c80b726cc15c83b500b50b6e446888913890b56419883703ff07fc4dc42cf935a08ac11242c787160ebc1c3426d887605d420d42638ff213a4409418b8cbe199408d4185935e0614136879b135506163ce89a682ab098c4dc4149936202b405a8810828f0d8444889b482870c344d9413d8cea19dc08d413987ea26da09bc12509bd03de33886690235026e0a4863113510266679832d19e9002e09c82c7026e04f40a78b830286062c0c2800b0132051c0aa8b6316a22d945878b2501362c445a98ae30b3a269204dcae915fa026c5888b0f16a62d445788af301ee174c4d3409b96162be45848b1f1666026c5a44185830a2c645928b2e83172c940c58b331696002c5b242c785522eb209ccbc1177e0b1c5d7813917610b1e0a78b7f034606dc0cdc2a91755053e0cd82c703122d2c0a7818b16690b1e5b08189168a2cec59e8b5f16a627e45a84189829e2cbc592415182822c520a7c141030a2c6a0a0c189058e0b3c0a7815105820502167c14b15cd0b1e14f8af6858326cc16382c1134e2adc2868ab4858f26ac55b806b15690b0655a8069156d0af6638800718e50ad6655800519590ace4d98cb9059a32ea158c2b1134e35e41dd8d7a856335e446c8d7a855f0abc6ed893d1bb10abe4d882af1bb224fc6ed42af935237642168dda855b380c11d8e008557387c09a8e20831f389c0048e288317061458f818f053e051c57d418583160aac0a5818485570a7c57c414b82962692154cba1135e19e45d142a59366327c64e82a7136d087610e89ac849b309c1268c28853f2bc40558af2853b2d445a986130c22047a14dc4eb0d2500fe4d2839b072200fc1054299926e24c214bc58109ca137a149c93512610a466de84011b7d0a2647f8a5d12010a1e43089b4850726ac3cf863701c10a0623689b880b726cc0ea811d00b6089a13ec8ed11de046a13dc68d135108ee4b0847f137102ee4d385ed017608e62fc811e83b3075c0ec8118846f270c130822b044508a62e689a48363057410e41ab904620b408f4109936a219c52e88688177269c2f680bb0bd103ce43189b480a30874111805101d308bc08e40e3936a047c29f81f910d1038635489aa80d301a44d940bd8a82171a05bc6d70da62712012c6d50db6271200fc01f130626ba010c89d112e047a00fc025003e00840178227136d00fe2a489b4807b0c2c4d9403b97ba2fca016cc27046630a2011c88714762202010c03b135200f44d889a5007e000c0128021024a08a449c827b004602dc32d811280470084011803b0452009401e802d007e000c00f812504fa02f205cc9af0cae1daa05bc9b301c223644d889a9137224e44d28237047603cc13d82390172189408d855f016e03a444240e1876a269a05cc0f31362038c3fa88130f7e038408f80b91109039e43589b4817b26944d489b9136208dc073823b11b226b42b189b70356042405e89ae81cf269c1da89b281c726c407180e7102506ae4d581b1140206aa13fc6250c3d04c66f681311bdd09f60168023003e26cc4d5827d13fe06b422089b684fb26ac0d8815f136d09ee3bc89ae84f3047c3e4886a84ef0e0450d837c815702ac2b289a684eb345c696412f9b0a04bc6c3426b9c1a09aa139c73b135909c612e811e84df26cc21d830a81d303a429e811e84a3094470b426b84a23852131c4711416119a0b7c16f0bdd09764d880f501fa204211ec9a50ef2160c2e440e9936203a4075881082df28cc2f8411393521a34066868a81e702fc12e40bd937226a44d88939134a1de42c1879d0cc608542e4823d0d1a02f42fd816f019a145428b811f098e132407986df108e)) (q (ReplayFast.packedGroup 6 0x125c24f89b089d335bc6b684e3874e2692270c14f01fd11b623689b489bf10d420d44dd8356089a02bc30f1761007e02b801f006d136e48a8913023d13664b789730759062e4d4811b0316188c05744d7905a089a26ac32f013e0662086c0ef0219134e51a838a89a317ec2fe89c4899f28dc07344cd934e17dc2ab832e886f10dc20d425b8aba096a078c30501e20cd2265c2a30509132607d80eb11010e9e26488d1074e26c2264c8cf1369131e0228036898b180c30089c489870c8c08e44c18d6a047a0e2cbd7038a2f6225fcc270ea230a225ec30f178a0bba0a0cb25028112ee67e84b999a2339a25bcbd70da22f6225acdbd122a36fa259cbd7037a2f6209cc9b7027228541b344b1911e156444144af9b4236c2256cbd70d922f62255cbfd1809035e4d589ad0c6a0ea406b839c8953309c3aa8c2881930e9406482ea817f039c05f80f2894f0b2c162811889432f5c3618bd8893f32343e88c8e893734f46a94499876a269a24bcc8d051e323a057c339015e0d5a24acda5092736d46e24147828e0472246c3f7056209441fc819b04d6063a245c743023d0e0e1c18a1906fd11fe32a8659023511e66028c1a821b043444240d191f603444814475935a18d43a083a882a30c2451d815088e326c449a846f8f9e02c619a80b106e909e64da81ed03f2152c13c446d83f2047c3e4837a88d7269c2fb8559065d11a623e833088cf26d43e7896901e5117e4d884f112760cd201fc9a50bee00fa147c7d3051e26d2111c22113fe088a09bc11b08be04da232c95d137208ec0ed828085a307840ef82d088c3139c09b445f8cd6199c08d445b82f204621ebc8f513720f5c4db4459828a115e0ad836e88ab05140b8836e83b326942a485f7041503d648080f511f504fe08c81d9027d028e05189a4832b0f541e981188327064c5028194836b06d40dc811c85a7164419642d185a20b4c08c44539b3e36ca228cd9f1b5d06fe6ca8d71037d113e6a58d5c8823348469d43f59a4234d21f9ccf91a1d060e0c18ce287e3333467142bd999a33a2159c2bd05650fa66168c4287c730b462443df855a305a1eecc01182d0f3e6008c1c85530aa45f9419183222f3a1e5cbb5179d0f260c88bc885df2ed45e442b5854a0fd46af42a5854a0fcc6a642a583760fc469b41bb83760fa469141bb833e0f8c688419f833e0bbc67d419f83060ad46724183854a060c0cf81bb19290a961528cce83070f1c0c183df18b50f1e17b83dd18890bde15783cf185d0abe15683cb18310ab615683c918050ab615483c717e908de505847b135a11dc11b42a9834a0aa45ef41a5832206945e54191833a06445db42ab8d86071c17b4167895610420a0c1411682059c1578b58833b05040ce82ab168504c609882ac87f704c41fd43f787ee0fea226cdbb1b95112e6dc8dca889336ec6e444479b723722222cd9b1b5510f66cd8da8887335a40e844319a823562217cd431aad10b66a08d568853345c697441f9a3234b220bccef1a09104e6788d04881f33c46834407835e33620b1cc4f02c5101662881628807309461c4401984630e21ffcc25187506de5fd8c0c8017002c5f541a380162fa20a0c1a302822c5a0d1cb131659063e70c818e8337386470e40ff81fe2f4a0c0c0ff17a1002e07f800b17a9053e0c08bb881ff0ffc0cd81b7034603fc0a78b8087ff06045de43fd83022eea0c7ce1b031d09467078250855b37fc15643fb9bfa0ab2185cdfb06150fe66fc830a8263375c09843f79baa04c2160cdd305810ac66e882c0853f373c14f41d19aee07420e1cd75038504be6b9812f056235fa097c12f1b150fd66a483f39a660fc668f83e99a1a0f8e67b82ef99c20ad61528cca835f326c0d741a79932069a0d0cc9703410ace649819e854b06ec15982b519220a9465042b5856a32ba159c2b31979058e6308162832f317c0cb418798ba061a15ecc59030506ee1ef81bb057a315c1778c66857b0af463a43df98820f7661583cf982a0f2e5ff83c997e20f1e5ed82a9978e06960c88bb2833b2d5c0b34191855e0aa40d2819d16f22d540c842a985522e92157cb3f05572c4c594414b954e052a0e9caa50295063e0e9818f055638920c7c18f1c59074e0e982af0556388a157c18f1c5504c60988deb055e3782098c1311be90b061608de9055e377a160c1311be50a7e14f8de7055e377214fc1311be107460e882b11b0507460978d8e8387070c1588d80838704bc6c641bf837e0ac46be41bf825e36220d7c1af037e0a9465441bf856a32da0d7c2b31989069e0d381af054a329a0d7c2b51969069e1598cc2834306840d382a51949069e15a8cb283430acc660419f833e06841528ca283430ad4658419f856632fa0b1c163033e0bbc637419f857a31f20cbc1d1032e0bbc6364197857a31ea0c3c1c3030e0bbc6354187857a31e20c1c1bf03060bbc6344183857a31da0c0c181035e03fc5be81a083030aa45d4416782ce069c0cf819716f5059e1548ba68297061c14f814b0306059c0c082c0878b13cc4d243bf91b2269c1df89b282b31fdc3fd821706f9014602889ac827f04a40be8159027d0a6e4d486b905350f0e4d489370c621a4214bc125052d09fe094827e817b26942c480bc84b7049c12d416982d226a2104c20913710f065a98b510bfe2692004c4390012) (ReplayFast.packedGroup 6 0x34042238d150b0a127a159c523056517162918196880b148c20245c38a46058a0c1c5230305067e291819e8b83035402f80368b2726bc4bd84d081eb164c07a80db023d16fe0188039043911ce4d288c909e20e3a20fccd119da16f42078d15083e34a42168d3d0872354c223856f08e6127a2decced09f9159e4778566895730d417682fb0955138620484e1023916ee21382888b732f5c36c8bd88b6b00b461845519b3a3682285c4e10a1511ee057855106ad04d623d8134884f109c49e89b0898733cc67a8099098516c6048809508d916862d089b48b57139408d45a7800a047a2d2c4c10c5e0532285c4090a15168629781ec8af726d4445857a862308c411589c2845b26b411681570441050e4d9831113c2050a2ceccf3035633d22cdc9b30882019c1834211842226da2ccc4411365084622082108ad726942b58a2d03b1148e62a825718a503fe29180ff08c22f3207fc0ff17c911865eb8bd9178a28245e143d18b1611820ebc1d707a2147a2cbc97f135d13562b184d48b2b26a43b984ce842326dc24482108b2723f452d89008b2316442c9811a8b1f26cc03383b5060d0cb62a0832c8b0f21f4530887e8b0b34a46e28d3d1b6a354c2b785328a2f2ec41e589a917c22f8c2598bc305dd0dde1bb85170b030e6c4d8457f876a129c13b4577857215da2bec7950b060cba035c9a90d6a18ac1ab406980d601a44d3457b8f9a11322bcc397138515de1c883868ad726942a485f70451100e613824718510ffe20183ff184e30a460f8c1314223042127c24f094a26e208ac8fb022a23fa222c23b12ba0cf221eccf319ea0bfc41589b083a3074422241a183a210f20c3c187034106060c08be48a4703fc5f344458a46111215ac5231b4d04be0978d4b1ac506be0df849702960c0415a41a7834e125c0d78cda8a4b069c66b4515834e3352097c12f0a49070e6b381c28887110c4db449192e612444d64443888626ca12bc25713521e044d240f784fa03da195c0110ad50226044832a89d326bc3cc84e8851b023c28a428b851626c4146893506e9150e374854305a511660b8845884c7098c4d842e9936e1224174451b8ff2146a15bc3d3056d0a9e28482a688af0f4422b45178a2e26d20b6c28f02d90f2e1fe83ca8aeb1f3c49a83348ae713b41b945718f9e26c22b7cd65038515b6215813481ef046c07b86370dc6159a2b5c195099515a64d484e5099d159e313835a8a37142428d4389876a0e2207cc0f9134915963e7845e887310e421e450d834a0aa401d84b317850d961b282f9136901ae035850d135515766e18dad08a1155e6a785558a4a35840974223803600544d680e9014e088a023c90b1b7d00965eb802517b1010e0218047040d130635c84c08aa71bc4377811a8aa3036408f43659a8a0d946a3412196a62d4409089a50a1e269a195c27d0f8e0e52193c3270656270a227c44f037d153e67a82ff100226c22a3ccc9100a331a2a2c61113490b3616689b28a7f26b460882fb092b306c61844738a461252074c22d01d10eae19b847d08e501ce1d5807306cd14f631588fa8a7726ac35a85398c6a0e7219ec9b90912076c1dc42e385c60b9215bc33d05160adc26542ed986e0bb46088c1a82df05bc4d34537897e12a408f42a78cb20a5a0e6c2a7136d07260e481cd138514d66a98dc51aca36d40e185338a463692298c15d027114be2a4811e881310244db445782fa115a147c28f0fa226c2296c79505d514ae033826e8a531dd42a6838e8a17136c001811c865323f45238902844326b411289e90441073e19489c281f709940b040b186ea02c407d811e838f2f5c5ec81c7039e047211cc5f70471133e4d4862f126e0ce2035c06b13650a9e15389b2891b269407c8188889b26d4267837883a7074c6db844d0a161232274c5830311127e0e9848c887313a421c41bf893e13a40df429f83a60a7a097c4e9025d0ff618083fc8567125c15941a1892e068217bc30102960bdc62441a7892e069a203c497080d06061808180829f0c040a7419182960c040c840ff860203fa0ddc14b092e0c040dd8d348307052c180849703050f7e180814b07bd0abe180814b055d067e0a58301092e067c68743c982960c041e443c78602052c1e3452782960c0417b8c4285530c040a582a8834b0c040a581a4833b0c040a5819c82830c040a58140855b0c040a582ad183906de00581b687ef074c1fb413183a604c21fdc1d307f50b060e982c08563074c1584445893e111221ec49f0879070e27481c283a313a46b581d08a4b127c6cb4523893e3662290c5890b16046a28fc15d06dd14760af82248a37160433884608a3300b461a4515934e024428380ba853726a414d84eb0d72145228bc37914b20dda1ccc9a907321456523827a8a27309c1258c28857f0afc16181188a23156c440450f96a617fc5a8450b9b8e36b46d845059b7a136c6df450382960c040d2803b05520c3c5e24501862e0c644e144ff83aa0a8418844fd99be26cc6808d0309f70bfc67384f9998e334227bccfd19fe0bfc66383f089c3102c4db41a38f8e23ea005c301034613dc5e184f309c2002a27bc181001513ce2598bae893f36441eb8d9286032dd404d8b7683a70c044d9414b893e052c1e281d2893f26a424f814b134a13d40e9449f9362074c029814a892f))) (q (q (ReplayFast.packedGroup 6 0xd661ac89a8890b12144dc424b8b1a092a2bec0970b6110ae2be89a681130214044432b801e0caa09ac42b0269159e34689ae88cf1b8c2b3414988ce26d2056c0ad029114fe34e853e87bf16d429f42b387be0aca09bc069026d14b64d685630a59011616180448d5f05cc0b881188a4f149c159404582e60112020c21d00820892356cc3107c51a7634e85b48d5715546a782f79a6234e2103cd31040d0a364d38091051905ae19b816a830f0bdc0c345298a522692347c6e10d1d1aa649a87cf11f50dce1b98a5f067d1a966988d3c88d315641c240bb934e08e423480ba8d47223c1bd469f80760f3a1f4c3dd0c9200ea1efc3df005a0fa22bbc3370aed145e28b86108c2f33fc30b469d8d0a30c234cc50706111a4e5a9812316a11a463c7868c8d1f1dd4346ca5103110cb6196811a8d1725fc4dc4689825a130a343ccc702c51a1617d8c128cdf19bc1594183853a060a341cb25134a2ec44d489a71676143c0df4681853a06fa33fc2b51b6919be32983e886032c945d8866f00760014180467d999226c44d98cdf05fe18ea33dcbb1135226ac5e284b30cd119e629f802d186119de0ce8b24859f137419f425f935a097c16741d39aa634942b78d3903a2155c0e944e19896171224ecdbd09c236fa09ac49d072e04d233ac195067916662cc89aa8ce72f843084671895a14da337cb25134a2ec44d4803b037e128414e42ab85562f62335ccfd0c2d197e618865e8cd30bbc01d466783be078408c46619a4a34e232fcce7188e061c668425b8de2096a29aca511261081e2238d3d0a69081610289fb040d153e01d8c06871f26942a786510ee20e3a32ec57905e919664d38b3b0a1e0ab232ac6470549194e01d83dc8ca333cc67a843d104e2712185c53f186200ec28981c684d70c2c135464f99a6339a326ccfd0c2e3492191ccf3064633d227bc4f70c2d17463e785d08c97125c00285368c932f5c5ec81c70256143229fcc070a7d14d629a849e8c0f061c6038c470a7f304429f8c1b0c0d191e623818689772c944d289a71676143c1ef42f585ea26c2249c9b1057215e428082f2826b095409a43c78976185a17ac2f513ba0bca186c3c70565037622385330926127a060c9a50a920424060830d01ba082a182c4ed060919166de80c71b7d0d6635a862b06b1190e4db84351365190631d83f48a87157c2a143f38f9e24d44b488fa8307060c0cf83f30c7f0bfc6634485890a18f623b83ae8c770fc41f94639870209dc1bb463189d617e41de435b8c6e0d6a035c9a90cb624dc035462984720ef2288c88f0a211586378856086a326a435c84eb04f50d1e1a383510759176e11d83ae87632f0c2ed89aa871b0ec41c683808c4703cc3e385208977337c4d989b119920bfc25d45678cd218dc2b345618ac20cb230fc2570311176e1e485da8c3b07e42a481088c1b160c2c6860c8c370e9c45d838088cf153423345f389ea17be46487cf06690b4e2a0855f05a5179e4bf89ae8bb700ec02b81be89ef337c4d98cd319ce13da12dc54104b515462bd85a08a471f1c079450d8d861b2408f4145828a075a24bcc27048e30a2146c239051a141c234ca3b06110dbe0a2836e876f027c05983b6883f26e419b846887f304ac08f433b87f209aa180c5ef0bcd0a9619d85f3083d074e2f982b50aa2074a0dfc5ef0bb614320cbc33b0bb617bc0cb414b8676176c2f78523037e125c0a58301054a35720b1c33b0be6058a30cc5f303a5140e2f785db0a05127e2f9849e87e70cec1f942f78bb617bc17b4429867610a213ac33b04e906462ed819083770cec2ed85ef0a4606ea0c1c5db0bde060a1efc5db0bde0f7a157c5db0bde0aba1e4c5db07910f1e2ed85ef078d149e2ed85ef0a4d0aa62ed85ef055106962ed81a48283176c0a0403b8bde00ea156c5ef0bb60ab20dbc5ef036d002e2f7800b17f6303a128c5f304a109ae2f9826a8c2f0cec68946158bde2fe2308c5ef17ed183e19d8d1482a70bd40a9807901d1119e4648466875b26e41d68a0d066118364d383b506f90dfe1bf89f3070d122e3a0848a808b01142e0460b86420df20cfc5ef0676176c66f819e8c1300b460840c789c204ac26d40c5818a031c47d460798662ff41ee46058486270a1f1c3e3030d180e04d84568c03015408e45f3936e38242488e0a8677342419d8d09106e342a19dc9b50676342a2f8cc2105d914ae29589b2849703e42c1849904ed05264d88149016a297c1b942478496091c08e41778ce605dc4d545ef97da07745f74519935a304c60f851883bb26bc37981dd135917b66e08d39035f36c46a781ae8bd714cc6da445b82f6116a2f4c3e90565014e1e280531351179e2ed830f1352071c090850c892b2ff40168c05092917961a2837c8bc726cc21d82bb060d17864d9843b05920c1a2efc8bf074e0e1a2eec5db134e2cec28781a4833b176c0ce89a48bb72c3c07c8b108b6b301c60d85b48bb3145467545d7936a23242a682868bab1fd43fc811a8ba7028c10145d1926a240a2e7c6e70dd2046a120c1d5048214020cec19d0282143c59e45cd8cea0d6a2e5c17d02fe07ea2e4c17b02f207ea2e3c9b9079a0cf22bcc38d0af116160c38c31188d06be2aa8da0830f148c0c341978a4606ba0b1c52307fe30840b18c35080e312c20b819704ea14542168ceb0872) (ReplayFast.packedGroup 6 0x30f426182ce843f232409489b3076a076c1cb84890f9e24d422284cb02aa1aa42bd832103f618842d0838100c213b426b83ed043d0bb64648521033a175417785410c1a03cc6028965088a0e3c1e983eb07c20f541908dad044236f46988381187a08ac11882cf8af21a1a142c273147a11d2050c9b700fe24d43e789af14a20284221853511da23bc4d288c90ac2046c27383d1103a0cd44d980f780d2110415c831d1356089c28d8498814326bc03f89b7014203dc2b089a483a7269c4d583b70d3102865d8814f01fe002c5fe8c0907fe26dc03f89b308822f0c5e689af13561e4c66f87f90fea154c49382cd187a25fc6fb89811ab625ec528897d126a0be42218dcd094a26a44d28b25119215840ce85d505de04a431b860d0b9a03841ce8c050136188403480a118420bb40fc84e1034e074c46489b30f9e03e412585830212269c2a4859f076a0e0426e83ed044d074e0c4861f0ee20b3c50581db1822306c0b186470a4a33ac20784fd08520a144d38b3b0d06143c296838d12da36b4669865119ce19ac30a842f03a60cdc26c8d9d07c210e46de8447093e37146da85330ade1a946a941d39a3634c40e942cf872e104c2a84285919226cc3e783b5044e0b3c16f84bf05090b3e29488c90a9216dc167452982120cdc13b832b064112fe06a838088270f7c08443ed85be0cfa1f3c9a51192139c29443df8476174a1cdc54b0ab60e1207bc7f90fea03dc2cc4397883e288c120439194460cc21c6c3dd0bd2144c34641238bd212fc289868d16a62d4414e8123000a125a1b5c77509d10c460a082ee85fb3404308407f80fe0bf40ed89ac861734c41fa42fd936e0bf422089b285fb2ec40a780ff00162c940ce83cb17860bbc3068c0b07fe26bc4d2897f14a2260403f84a5135237344d587931ab6077466489b113660ae417e8d1b06161dd4246839b0c450c2e4d982ff19be26ac6fb82f917fa076c6028c3d182234c461082ed183609442708163082e14543238cd103a50a160f0819503c2077c15f811903f60a1217ac33704d70e441bf407f80fe26ca12cc1fb03fd090619b825882c719e41858c310076001433841319b4636c46e382b10262066c135818e80ff2ec4592819d0796269466489b105f226dc6e684a5029e03fc00589a908820bfc4d58bc305de183460583ff02c6269c3418c0718420bb420382f505fa346c4d7897f0b061e646fb807f07c236b46ce8dbd06d6304c1ef85c50a2a104c13a8cdf062101fe4d484a505ea0bf468d8cc91762053c07f800b164a06741e589b708822f0c177860d18160ffc0b18683180e3084176840713620bfc4d28cdf082e09d44d7897f1bee356c219843f05f2373409a82411a62367403f81cb085a181432c84391862171428a8ceb1a02184469e8d530ade14cc30c8da10aaa353c69c8d250cd6339c6688c3d0c8d0dae17e8d1b13620bfc4d28cc905f2337c20b8275062216c434e43119ab60bfc2e2851519d63404308842f0872111c24f8dc51b6a14cc2b786a51aa50bf64d882b90aee0e4417e42f5930226ba0b1cbb1029e03fc0058b25033a0f2c4db844117860bbc3068c0b07fe26c415c8433087e269425289a9076a0fb46ad8577135e25fc6fb82f514460f4c1f583e107aa36b46ce8dbd06420e341cd83811a620e5c1888c3d1a3626ac4d882ff19920be46e6862317fa18146028cdf02c50c464d6831104410bd64bf89b1057233246e684cb05ea25fc6fb89b1076a15dc68d8d5b088226ac17f8433087e269466482f91b9a1e4c61e825106d603e42d88bfd048230146988d9d03963084176803b09c21a7428a86470826334413a85bd085a184421c8d3d1aa615bc29986191b4215546a78d391a4a19ac66f8ce686d730f44d883b50aee356c22089ab05720e6c69886231bee346c4d882ff086610fc66482f91b9a09046ce81cb0076301c61082ed09c214542098275085a10e434e864719a216f43088d3d1aa615bc29986191b4215546a78d391a4a19ac66f8ce685eb26b428c848903fe101c61e84e10a2a0f9c0ae836b05ea0c6c18a80e887cf30f44d883b50aee346c6ad82b905f20e341c08397135a34c42448c131bee10cc21f8cc904820c446ce81cb044200ec1f383df1b7a36b432a46238f2625a42a684670c4616c21f6c981135d074e6758d01085210b40e94285850a0fb40aa463d890618f2319c44501e50a7e47786ef0c4218cc2e6424193620ae409a82410a0219720e9cce70c2219ac69e81d284d709ac14f8dc30d67367422846b1998e0af234ecbfd180a0f3c33c447d9a7e354a0e5cbd703962f6215ec2bd0c2e337c1f8447797fa0abc2f486090a4d07ce0f281f2867b11f419e437b94720dea120c48308ee0ee20aec9ad06420574110423f848208fc280458980360146053805083e726b413281f28ac316242b04605984e30a412686048d1f0754113468d976226a42f4852709520aae1558bd6835f06bc6e046319b7a142c6df450d97ae14345ec460f83f60b821cdc9b107360bf430d42a59a620a9217ec2fd05e9132e1a084ca880b047c0fc8384834f10140d345c38b86069a203c405080d09462e18406833709440cd44298c1e10a230ac60f1a5518463078d288303060430a40ff81fe18522e2cc4d0b8918365f186108b6b03e430645b18d1e26ba2c6c6311349)) (q (ReplayFast.packedGroup 6 0x2694464892f08bd03be24f834502aa03bc4d68489136d03be49487950592127c12284bd068a05540fe8835106224dc33189a50ef2160c1d080f301de1f3442888490416076411c862b04c503be4d285830ef2158c19488fb0a7a189408d84e5077a0e6412485fb0bfa0444077890d0b0e045c4bd89c484c711ec4804245848a2692124c9a50ef218a2122c9b10f9e0a5a0e0c1c10239016602c897f137102a613280a8843f017401e407b911207e4277807a8013123c133800882ff0734108417d84f207e41bd41678f2a0622076c17f097501b612482450239016616484a302ce03b44db80590b9601b44d383cd09be0b64295416d83e2135a0b3c06d076a269a08ac3cd0c7903b602c806d134e26c449d828f134a2324278834900ce0ed419f8345040e09bc0d5862b0ef2198c05e869504c609f406c88fe8197077c22c40b789e619ca02cc4a300b102ce41589c480ef13ac1de80b30731016602c83cd136d0166164806d134e01644d2877900da269c14789b1119213c422f80bd00ed01ee05b827a80b30ed421d858f0a56016416b82d9043e05f420d40778876163c02c8388808f011c6de406d81960d241a2806d134a160c3bc858d12fe172c03b89b70196158c1a289a504b61e5425185cb126e0b242c187790b1a25fc14783cd0cc610dc1d08297097a0b6428e827d00f60efc46b82270a5601a4031830903f6115c04d83c3022a23fc47d811112ce134203dc563033211cc0764077935a01dc1e689b680ef076c251843b0592106c242828f136e0ba4222807700f611340b6888f03f20a5426d812d02ce103228ec12509ca07ec301833888e713341da822681db0d541948289047618ac1dc811f092203b21aac10d023e18ac23d429793622324497845e8197128c14b897f019626b40ed8209136d032e41789a51176160c3bc858d0f2a158c4db828f079a24dc0aa83a103fa12241aa80f30196154214bc297079a26da14bc297136d0e860ee8566852f25fc251815508760b2449b89a50b061de42c6828f0cc6122424889ad0f2a158c06d835501e6032c0fc83a1089a20c423983bf070e0b5c01e80690312154c497829688e7158c2c38795134a160c3bc828f0312154c27283bd047203bc4948328874324dc4d2828f136211cc46484f10a920cd408f825d12560ca206dc1dd0311032e31588f90196036c1d0402383fa008a0ccc06900ce06621aac35506920cc210ec9ad0912057c10e44d7935a122428e44bd884a09b203ac3cb0ce612f4306406f80de01d418944cb876a182a25fc44d0a7a07e225dc17d0231127e252897f1371126661885c488eb30146038bfd0cf61e4c2d840f7811e18b407b438b934a13b42fc838a87cf26942c583e6887f160c2d843ed833a0fb2219ca610bad109e680842888272c944d289a7167612ec28782fb8bd20bec23b43ed879619ca1f5c2ef02c50f8621384250ae20cd21dbc7cf10390eae254838f8a260aaa1c6c069044d0e262ea815902520c821a3c5210b610cf6261812b0b39058e5fe8c11135a183423c8162859f0b3c2d042938a921012135c5d5052507ae0f5826a85db07e436382da85a70b1426542cf8f921132091c9a7167a048a117c9ad0f261b8411742a583b60eaa05fc3e30d0a061a058c0bf0162039a146c08f0519070e6a781c2850b149467542739aa2070a118c6890b3908be4d686350e820a12115ca3d04e5087e1908388840f15243514123982226b45fe8bc317622c940ce82ef134a048c4d541d38a92223c436414582f20512091c30107ba048a0cdccdf1366334c15e8ce7198e0bfc335418f80c200da03fc64300fd049e0f1820881ef1b84245871281e708ec4ae833081c7066c0c740a18a8203ca03fc9b700fe26bc4bf80a101c6110c49a853514a20f5c47688ef136626b419e84450f9e24d44d288c901e6150408d84e707a20cd407b881c81c726dc05089ad00fe26bc4bf8981094a0b3449389b301c6049c4b486270d51049e2ea81270a86269c1da822f066e09dc1bf80d5032a0d1a071cbb1029e26dc03f89b308822f0c5e689ab0fea02844d68c13135e25fc6fb89811ab629442218dcd094a2ff40ed802d072e367410f89a716761e640a082ef0c1a125407180a1135a00b46098bb1029e2ff44db807f136611045e18bcd043e2cec0a082ef0c1a12544d784a512fe26040ed8397124e37dc6ad8dcd1762053c07f8c09183e30d400584010b8a069c4d984411356269c3cc8d1b1b3a337c17c89a50d06160c1ee83e30a4a33ac20784fd04ea1844217843903a611141f08dad1b7a081a0e9c8c90d52188411540e38baa16442af81d31762053c07f8c09183e30d400584010b8a069c4d38d1b0f9e0be44d286831192150416983dd0afa1d841f180e3017a149425a85471b5a0a92117c149134908ae1468550843f12944db807f135e25fc4c080a1135a076c1cb8d1b1b3a2ec40a780ff17fa302401689b308822f0c5e68433087e337c3fa82cd091237dc6ad897b12fa1f3c17c8dcd00160ed44d28b2505da04a403f89b3135e26041da89b7014226b424481db045a12944bf83971a3636745d8814f01fe2ff4604802d08822f0c5e68433142a10fc66f8927059a37dc6ad82f91b9a002c4d28b25033a0bbc3068c05043e0f4c1f583e1064236b41108dbd070234c4117822b0462) (q (ReplayFast.packedGroup 6 0x9e602783a1001e08341d4827908c611741be83970d050ea61908682874307840ca89b6873f2ff40ed8c05187a26b46088c1b0c8e192c618439b86420df425389b287332f343394397876a26ca1cac68303b619ec5d883cb135207743368045072a2f0c1f5439593521a0c4d2867b176201145e182ef06020a5c59e420f987a1382106c1db187a181a0d9c20f041a06ca1c8c9af0f2a159a183c909121e2712038c93900e1009e013830685d716e41754367978a26ac4d48bb106cd0e264d982a30b35086e09d821b0a5904262d785a9021103264d687950ac603221c2c4810ad9096612c89b886bf35141af8d4685bb1f2c08f41c58c56071210fc9b303aa110410f82dc86ab15241aa437b8bde26c21b5c9a70bfa234c197415182a2269a0fec1fd1a8d0d9e259816c86ab17dc447846886930a4c4b783ae868f139c2ba4333934e0efc2b1842a866319b44d582950cc626a2194c3cd05c90c9623f835a86473494118866a8617122c0fc839b023d0bae25b83f90331000e0108003028d0b9621282bb09bd0b7627f811c85b3002414a89a885a715541858d50859f26e41c88280855b04ec0af82ea85532324278893b076d06f60de839e849b26c4126837480a7014c4d8429b82ea10da109c19d04250a6628181bf13510a4e24889b6830300b425489ac811b025404680930525053e0c08bd701fe053c5d88baf140e2f62011c023135106ae0d589b0817f02fc0b641c7936a2324167417d8a2e11d20abc17d136904e615481c680ab26dc4d681570442015409c407b80f626ca03bc077136909261a389ae81ef025c07b40838106092208ac11513710a5e1b589ae852b0aec25e4241848226e213dc3971371081e10389b484f326044d7426f87aa078c28f422b935a08ac1d44117877e045a136c3d305a5099e41a8560828f051c6a2407580ea145a00cc019002a066202dc65b053101461168167135a014402d4193832626a2131c12d0041097e4b289671389084e1d88212828f351c1b2814684b726a43bf84ce849b28bc19942498ff204f41e841ab823e06ac1824245887e26ba0d4ca050351090e4d487790cae0a6a11ac53d046a240a11fc9b7032a0a841084213978626ac4d48baf061e19a20fec893113627120ecc9b7091214c20ddc9b3086a0a8c183414b8376113c0a581d785f234720e4c1c90101074e6028519184212aa0e7c2cd0fee09da01ac8cb0b0100c6018803506f9071e0ce83fd179a19cc60382ad0a7e05b20e2c4f112761a520e0c8c903a502fe15780be8337304c29340bd934a232405e419997ae2f640e389a9061e26ac0e281c0830f0b24125417f97fa26b4609802d037505b60ce83fd179a19cc177803b0d3a2ff415781870c120f8a0b3c015002e006402d415b877e0ed4235413f8baa022408d41278d66370a059c827016501c6278827a807b00f40388306822f0734183411183f6132a077c275085903b63a9838480db0c5418d806c818f06d40d940c1984e30a4126849704860c940e7409982ce269a036c06d047d01ee335819b0646026424b85e880ef12d430e8504801300244bf89b880b311bc4d8400993020022011c88d00f500264bf8009079a26da004c023136e00244d38059134a0b2424f892f0876172c20d8009134e0ed403380f90702186c07682dd044d016608b834106422694164849f125224bc2e5891b0cc601dc46489b1097a03041a08321025203543bc8345076a019c2b086670a3a046c3e38059072903064d6826503ae078c0b685c680ef26943bc82c9093e25f4494897b125e172c19b83451236198c033807701da12f40778341064204a44d287790b960cdc1a2856105c612340ee84570a3a031c1e1811b01b204443e383950faa030408f40ef935a0994109844501dd045e4d282c9093e00244d383b50702186c4d282c9093e24bc21d85cb08360ed403380ed05ba089a089c9b1119203b2077c06b0aa103b62b289b08047008c4db4077934a01dc275826d125e0f8202cc1cd0bc1008e00489a7093e26943bc82c9076a0df406980f90cc6016416984cb01da24a448d8129024e056c4d682e50312077437884550662115c11d809b11f60ce43e385aa801325fc00483cd136d002624f811701de24bc494843b059224dc4d28779097a198c01181db090a107c08983410b960d0c20d8421083a04fc21d82c90b96106c20e842103b6107c2428937134a1de42c1858d097a198c0ec8009136d04fe0fd813f0252026c19c84e502fe046c12d8009136d044e0ed8209136d008e21d82c9126e26943bc85830b1a12f433189ad0f2a036c20f81130b96106c0ec81fb018e06641df81fd004506662b187950b061de4164843b03320d544db8023063611ca089c9a50b061de44d6879501b6107c2c680f3097e15ec3e3811309ca154c0c4420b935a154c296417f82fe0222004c1db134a1de42c1858d00b21114244800902be12fc2bd825f0f9e044c1e2849283fb017418d826e83b30b242e585610ac61e5449b85830ef212f4331812500c607641df85e3039a022408d86ef0311076609281d90c5618940fc811b11061f1c0fe85db097d076619c8289078a0d542e084cc822726942c1877902260922063c2890136115c4db4023936e115c0ad809b078616ec05780d9018e07e41ae8367039a008a08bc9b10f9e) (ReplayFast.packedGroup 6 0xce60d83268027269c1da84a701a600ca008c01300220afc0f5410b8cd60912019c03302150136026802086c70a1412f432b9a8a0d8c6a342db99a20b6a0fbc54f06550136367804c813f027c0fb4373825a0bc21b7c15f0882010a1b6c12105e10da64d4862f04290d76320844e85b708bc16d41f7813a07da19ec67513710a864d680150b1106fe0df8bc313562cec4d28b250a1e0f241504333935a304c016866e8007000c6d0425f85fa13ec12f432b98360c9e016858486332ff414c40a9815226b2111ccd1044509a60348268862f26e4333827a862b077413d4313936e0db4511835c86231e5426a43078422194c09082aa817302e44d742a1934e2cec1e082a0860336f44888dbe85f716744d882ff13650bc626189b285df0abc11b42dd8b061dc434840c1833a03045d841bf978606fa16dc25f055f337c67342a18a9e015c10640cb9366004c00884a70195014e27a8052833b0674339860d08c2007a021c04313550a6e32986ac850308ec4af828085331a7c2c2821b04c700b413140038aaa000c6a74293934e2cec28783c884f3194c279821084d3019c07040b98ef202e2099c1331132225408f42639822194a130c9ad182600b460d849882830504339860d08c20c420dfc1bf179a18340608bb1062105260a489b4836f26a45d7830f07d90366106854f17620c3c06c8bae82931f3c4b48433029102f60db80bc8393085c10c83ff0a32072203ec4c700f906460df819084bf340c30842459a06185211bcd03085100be292802e845f149467642298a2a00ba111c51519d9088661985c4843730cc323414f829e302a005c14f001503fe07f8c08843303fc605421781fe002a109c299079d084614c83dc841b0a64603419d833a0f2a0fec19d07f905060a083ca8273085c4d740bf827202fa07bc17901ed07a64c089ae81eb0ed4199408581ea2692041c085010502f61ff80bc839313842e140bd817a170a0e0c9ad182600b420041bf82820ff20d8c3cd053506a64d787950489064e15781928337088c10f419385f6066a0bec403000505de1b989b082c7048434982f10539013e4d5844102be013c1328067035105864d385090f32054200ccdbd1b7e244c2048bd717b20064175864513521b2406cc4b31355033606680d9051102c606880b082af07bc0e0414d8c2e337c1f841478bd200642dc864a809f26ac0338441009d041e4db82a3042103de1ed836e81eb134c11440e98ea208cc4d640a7935224dc0a6405180960722021c1a902c1003e12b89af0eea003c4db849f136626b44dc81db091208b44c083b5026a0ae40b380a700860ed40808061020e0b8407a81fa8087089c18a80f703aa014407483af0086098413482210a020f9410c41059372122424f81db048103de4d684891366076c18c8317062a08dc1348050801f26bc61e849f136634c407b89ad13721dd40ed8c1300ea12543be8771164a06741fe80ff1816146400583ff130225f40828dcd125e246c0a389b5001e0b241ed841907b20c84088806100f9003e0078145136d003e0ab800f04b226da0abc2c90642132c08885c900c201f20a3c2c91372107c19b83db07b2132a082c9ad1372076c08285c5034e03ec66f8cc70a2a33ac32384fd0852334467389b1136626b44dc81db1bee0be421689b7091208b413d8d9d1a3624d43e784390c2234f46a9856f0a6618646d085551a9e34e4692866b19e633d421e833d104e0b6c12f8307089a240c1eb82d4820b26d413d89b681f7337c4d9802f082e18fc28a40f79ab626044d740a793660414053868e81eb26b424481b080eb01d45d88779135d01d603a819d1649033e2ba89b0819726cc1da8388818326ac5e1830f073102f60e984e080fb26c401b85f3134901e607a80cf05ba240a037c21307b900ae4d889a509e21de408980bd0ba9001e0598007064d009e015802680bf098c0a3404d83fa351201dc3d5019500be2078cdf19d500360068b3b0282145c106868280530cac4db400d936e00344d9401f833a0bba006cc3d0c8e26bc00f804d001a2ec44d481dd03b607844d68c1100be0ed425389a5164a067428b83cb041a19ec0bb87930b2e127c01d802901f20ea40fd817d0b62187c151826d06fe055460d8163090e30c41778c2718522f0c0f4806708820c4c03780c1048e01f4017819280772c940ce867b17620f2c0f0804d094e0ed40ed89a904ee0e042f2837d09c607ec0b98395178626c417789b50076058c25084ad0f9e055a02fc981135d007e00f867680731dd42a6896901ed007e5d88517041a19ec00f8bc305de00e459e83008073145c106867b1762007c5e182ef007626bc2568019073e19b40ee82971349007e4d2821b003e0354333803900260e2425389b2803f086c28b89af041a19ec0ed89ad130219b4608800d176226a40ee8c3d0c8e127c0ef81e101f626c4592827903f60cdc1a289b300be26d422084a7003e23241178bfd073e3014047809118360a7461881bf092e2cf4150807884f307844c0849f03be0df425389b281f70114307407981f601e4189422f936a2ec44d482970a9a08bc59e857d0d01086e1da89b2842f1e4c233824881f70da41ae82930435013e4d5815f01f500364d783a1001e0034231845d009e09e428b81411676260410b839a84f30e8413c82cb1365))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe43fa8553136a099c11f89ab0baa18dc14f879304561fdc6ad82f90cda23243e7893512f625f449080e1073a36b404e80df05da01e41a28d3100ee0f3a03cc9b1136a23241678159047612340c0828700f216dc1384007822611c45d8801f07b208a42ec819f04ea0f944d88935136a0dec27387cf049a2324238823f13560ed41e682c9022a0d1c1a285c9040e137c0588423047625941dc8487019a259c4a18007059210d41da8227028601841f780f703f503364d5893503ce033429c41e789ba047c13480eb03ce04fa1a3c9b1136a1f3c49a80f3068d0f966e689811ab636b41f083451a6201dc6ce80dc82ef00ec4da89b1126a099c11f817306f60f84029834303f6129c35785c082e726d4133832100ce0ed44d888c90f9e0b343fb85d50222179414f81730b82081c029817687c326c44da87cf126a0b3c11d834781a20d1c2e8417789ba05da1efc9b704f625fc4d74181936a223c1f04097998e33446738bfd164a025c4d240bf8d5a060405f433f80a60cfa0e5cbfd138618140e5866e837306e44d541d7860a075c06e4305998e26c416d830501b9071635a81c486eb026c1ef4347936226d446487cf126a11c41ba81f901fa14bc143423f9362232447688ef023617541a341b9837201740d640918122027405d408f811e024411f80ba837f26944d3850f16762c946028141037d0f8e5d8819117fa0f141b343a9894a0ea44d489b1134a26dc4d782150c4a09ec01589b487c3152414343a992fe26ba0a3cbfd175e304410889ad1352051c23b436d80d202ea1b0cb2516760a4c13c434f934a160c3bc858c802f0cdc1a7837e802b005400b821e845726b408d85530c6e08aa118c9b301960cdc16484ca814b2ff45d7819d180a26a40f981a50149066615c8045022102962c2851317fa0a642c28181014905f65fe866b09ee0ea4325830c8297331c4d88cdf13662ff42278d451a8e0d941b0889d033208c40be814a80372cec66f89b30826006a03dccdf043612e403d426397fa1a7c13142f181fe085a15ec06900790a6e4d58bfd03fa03fc06081d31822301460d89ad13522f0c5d8801f07b2337c2ec83ab19a2339c1f082ae833f070414d82fc812f0af43358097033e11da04bccc719a2339c04b429d876a0c8413b418383ba076c296412d859e16d406d40978d6219ac1b6819280372ff459289a50c76006c04b812d0806060a090ccd119be339c090419f825a025c14e401b97fa18ec00d83a905e2125c0cf43d185fa097c00d83a9092e16121b9cb2507a22692090cbfd164a2694335807b012e01bc14e812106e5067e090819e85272c9414989a487572ff40608c05178626ac4d48bb1003e0eaa1f0c07b07ba19aa177c42705de0bfc27c429b97fa006c1d48097092e192414d43c388a615721b7c61d023d0d766e283c2860f155c0018da102ca36c40d7836f07520d7202bc65300ae0c1a1eec01b012e0fa21e8c9a71676143c03742638932098c11042ab967a0a641e28b5316a204842a282aa85eb0f4417a43db83f2071a1c7c4a105f50bd65e1838f135500464dc801105e90c1e59289a5060e194a1ecc4990a26126411084a90556194a183c4a104220c1c04a829c871f104c1c785e8817f2ff45e189ab0d5a0e3c05f43d1830217a21e7cd9d01b90f161d583c50712015c0f943cb9b5a112a1e2c327075505f600e817c8757304460d89ad0b0a0eac14c40c183fa03020a7c14f0a310e7e6e6839e8263112c09843c38bda05921bec37d03390ac66e682b085830b0c6e282c0834723b40d143059a8a0d941824165858205920d7c64500be06ba1e0cd9d095d059616e81648733367419142e99a62070424d856f03a234941cc4073936e057c24482e900e618021cccd9d064734c46d68d39067615bc2f5844b0646000e6d689b71b8a371c6de8dbf096a36c4205800286fb13cc1cc432386020df20b2c2c301c505060a084f302c90c1616d8cd1064a339c21c84470602038c16182b11b8a17ac2b7849b060a351c69c889d06450376216849b087203721cfc3011b8a0df607182b1058504be6a7812e86df11446e142b5856a11221b1c2b51b6d0cee69f8d54864b34f421843059a7a355210bc21707fd0c066fb83f685bb37dc1fd42c39bee0cea11fc3051361022e1b789aa810f021c0458324842726044d741bf837e269a106c2dd135d07ce0c8821281ef077c07b41c186c626ca0c8c19d041901c603889a880230b0c0084165832219ca08cc275085d013601086cd0099031e03389ad04ca26dc06389ad02be07ca063c23f135a26dc083815f091211040b881e3018d041e4db8195020e046205bc06306dd002e00581c0808f011c1808165073d00ce0fe8bcd016e0f241be8032876f2cf41e440a5896e16e405242af855e09121d8cb530c262d42074c04706022712008c011062d007661480e9184d006e00e801b05e1025e04a809705f50ea600a801705e10e864bf89b8816f02dc0ce40a58b4e066204ec0a5013a0cfa1cfcdbd1b7e011c2828911098903762b78df701b90c4618889a687370f240fb439786fa306a063c041018d0e56034813b0d4206b21c4c69f064d0c161828a5b071105360a68d24871302942b94305814a0c120fbcc1303ee26b21bec20d09e6153a15fc1dd0acd09662a7826083d726e41e684a304b1) (ReplayFast.packedGroup 6 0x32c088817300f902164da82f9134a26c446489af007a346c49a8d9d19be0274251800703b630444d68c3d1ab6331c4d3801b0826160c3ca892f082202140478dad0bd6112c698830680fb0c8403e409989461de40048663136a08c40c38098813b26bc4bf89b8812f07340a14007800e26e44bf89ae812326a43128214800b269c3ca8583000a08e405d80f50579021e07c81ce810b26c44da88c9106625743e780e701a202440fc407987ea052a003c9b7000e26bc252807912fe09ea03cc9a5029226c202cc9b1126a25a44d888c90f9e033c02c83f30ba2093427380fd0f9e25a4313862d02ae047a027c9b10f9e25a44d288c90a9a24d4027823f11f6034431381f90baa21b406784e703dd013e4d889a509da02b40424007894a001a01ec9b1136a23243e783d7047e26dc1338541106a18cc4d6403788220b4a013c2f70675003e6988324800f26cc4d289b1004e26d446487cf000e26dc05089b7000e26941d489af004e25fc4d889b511921f3c49a8079076a025c166800f076a1224220815f04ca019c065817701520a8426b821d007a1abc0da81b2801f028c1a28341040e003c1e6814503d61724222832100c200dc06884dd067d003e4d289b1136a23243e782071a622ff459280c1180a2f0c61e87f71ab61fe43fa804f1a3600b46e680871a362c940fe8bfd05e2331c61e825101fe03040e984e1045209d460289b119be1fdc6ad804f1b3a26944da88c9005a160c490800f0ff21fd433689b504ce027408d85070505003e609800f18360e2c03b85851b5a0c12043cb3d016216141558c1b003e304c5d885530056189404340b1964a07f45fe82f1198e094407f80c103a61384114827505f234c42168cdf134a02c46638cd119ce0be4133811b053e0bec33582e88163304c09082e8812f26bc00389b7075201e402783b5134a009c4bf8d9d136226d446487cf1a3624d459281fd17fa0bc407f8cc7022611c412683e117620d141a18341033a34c410380b100ee30140e9823b187a101c2e3833d09c237344c082cb01aa01841148d5b1b5a337c03e84dd04ea0c1435784a1012e0a62050c3d7047e111416a80a0814705640ff809b81a603540ca40979786007a03cc079012e24bc6e6409797fa06fc4d289b1135e025c01389a700f2160c3cc828d01360d1404e8c131836001c0168c3d0b0a34c44da8d1b198e2c940fe82f101fe17c42038261045209d4464807719be26046ad897f1b3a36b4182409b934a26bc4d38583012e1e6414689b100f21fe401389b5136e001c24488c90f9e24d4232818101a217442a8811f03f207bc12e8287018a16dc2b3409780f224bc0138d1b198e2c940fe8bfd05e203fc1d481bf0be2101c59d89a5134e143c5e283c9135612cc131822904ea26d417c8007187a0e2416d842f136201e466f8cd119ce26dc220803b135e26046ad848912fe23243e789351b9a025c232818101a20bec33582e8812f26c44da89811ab6346c6638cd10966337c3fc82f917fa0d141a1834103f61abc031809b06661ac41744079998e2c940fe8bfd05e203fc1d481bf0be2101c4d789b1004e26d44d389811ab626942c1850f167626dc003897f1b3a0be446487cf1a3600b449a811308e209341f08bb1068a07cc69880b100ee126411d896512ce08a42e382751b9a14d4216810f19be25f426880790f3205446d686a70d360c145e18bd902d901e666f89a502262ec459289ab178a0d9c2598c3d012e0ba2013c9b7135e25fc13d400793660f7c4d289b1136a23243e789af136e0ea44d6897f000e030c1a2820706820d0c133893500f200ec22081fb0d5e129c09280630136093403e8371004e13740e6829f027d01e666f8007134e26bc4d883df136a26046ad89a51b5a26b4133823f0ac60be46638b2503fa2ff417880ff075206fc2f884071822306c3ca85830a1e2cec4db897f11921f3c68d893513562f0c1b9828d0526088411485d9033e09d42178079068a34c41038077093615bc0e88447013a044c1268bb1017e334467380a319be331c6688ce71a6226d417c89b10f9e346c5fe83cd1b3a02c42f5823b0692132429b850d061a05f4330830681473734174866b071e05f203cc9ad134e1e542c1828d1362146c4da8267047e158c46487cf126a0b3c1f0823b0fea17540c085d101a218dc03c409b936226d446487cf040e269c3ca85830ac60dac133823f126a1fd42ea8553027a0a7c30f809103f20f6c08f846d013a08ec4b2896701460814101809b05121734086890704ba04ec46b89c5021216dc0d6874d0379030e4da89ad04ce08fc4d385630f2a160c4d888c90f9e24d416783e104761fd43fc85d50302174435480d10186024403c409d936a23243e782070a3619b413387950b061fd42ea8553053e187c1ad83db06ea11b203cc1f907b6047c105828704ba21e42d4832e800f26941d489af136e26b41ef897f000e032c0bb4007998e2c940fe8bfd05e203fc06081d3080e30446028c1b135e26b44d587930cda2f0c66f89a5075226dc1ef897f136226d44648d1b04ce0be411f8007134a0f7c4da89ad135e099c11f8cc7164a07f45fe82f101fe03040e984071822301460d89ab0cda2f0c66f83a9136e25fc4d88d1b0fea1fe42ea85530c6e09fc5d8801f07b208a42ec819f04ea24bc6e689ad1362)) (q (ReplayFast.packedGroup 6 0xdf46028b3b05260032014c9a70126025428883550962045c38a836c803726a43bf801a80430504060401b8cca15a2001c0031365004e1b28556800f26ac4db80b7020d000e00d84a50036001c01089a5136226bc001814900260f9c0d48267134e09f402783b5010e0162010c1db1359006e34589ae802726bc24f89b5000e006c010801303ca078c0f4857f13e603541908337094e179c1c389b7032a09b41a683ac8027008400d89af002619b44d280030eea26d400381dd135a1e4c4c0848d076a09dc16582c50ccd00861d089ae803726bc009866d134a000c3ba800703ba13a44d3401799a2339c33582e8802726bc00189b1134a0da4003802103b626dc0038021134a26bc00189b5135a006c00b81a9002606142d8824b058a0b2c33340139356110403380430092004c065829c802f000c4d289a7035226b400b8021874226ba00dc981135d005e0ed8006801f0bd459289a5134e2cec2878210801b0c6425980a4800726bc4c089b7134a000c00789b5000e02740ed89af135a337c663803d001a19b400381dd004e00aa006c00d19a2339c5d8801b0b2e0be468d84a518222c940fe8bfd05e230f41288d5b01fe005c6e680371a6200845e180c1180a074c1078c1b045209d4216801f00520ba201bc0171b9a2694001800f136a001c04e81db135e26b466f81dd0f26165c33682f91a3612946088b2503fa2ff41788cc7187a09446ad80ff134e2cec287858309d201d405c8c0503a6083c5d8800d183608a416d821104ea10bc03d82e880532ff433583dd00f5009e31b827e8043077c0f089b3094e26c449a89b503b626b403380cb0d5e05cc03e8666803726c44d289a9012200aa00bc007013a077c0f089a50006003c4da81db135e26b44d984a70cda26c449a82670f2624bc491811306f626a402984e7002e0ed400d89b3000206ec08d863704d1006e333845b0642063a00bc9a5001e26d40018007013a24bc0ee81db135a26bc3c985971a6226c449a87cf049a0dec4d981df03c2129c4be897b0cda12944d3858309d208346d685ad01ea05440348227016636744b6801a801f027425289b7013a0cdc00381db135a26bc0018793182207840ef8a0b164a07f45fe82f1198e30f41288d5b01fe269433685971366129c163812d0ef226a45d8800d033a33440e9820f045e08a417780211b9a00dc265837f07a600a4065839302aa005c1a58d9d17860a6c24384831a3a351400f800f1a62337c4d98dad05d2075c01384f6806f00846e689b3164a07f45fe82f1198e30f412880ff134a26bc001866d000e02740ed89ad0f26165c19b8a0b03be0784253812d0ef22ec40ce81d3041e08a40068cd1045e0bbc6088c05183626a43b8824b19be25f44bd8d5b134e2cec2ee856300ae0dac6d6807b01d20abc6ce8d3103ad009e14881ca804326944d780030cda001c0ee809d03b626b43c98597066e282c0ef81e11366129c0968771049625f44bd89b1126a0f34497892309b234c46ce8021136610d44d88935066e26b411883b50996035c2ef802905460a3c1458143066a208c05981ab0b5a16dc44c855b01d900866d6801b93662c940fe8bfd05e2331c61e825101fe26944d78779176206740e98007013a083c114800d19a208bc17781db1822301460d89a90ee226b400187931ab607744d38b3b0bba0a342b181830192015c010836b004e01ec21680e90d421a5c157843917862f6424d8447003615bc69385eb06b9009e0a880bb0b6616b40784003936e26ac003809d03b626b40f081df135e26944d984a70882009c001858f019607343338125094a0c8403383b5136226d43e78267119224d42f2813f040e0a7c04884dd02e60932001cb2503fa2ff41788cc7187a09444d58bc506fa001c04e80ff03a6083c11480271a3609d44da82f919be17644d981db1822301460d83d1085e269400189af1b9a26b46ad81dd134e143c2c1839106c21de46d6807b13522ec469284b308fa006c2b7841103a2155c33f84a505f204c42278d3107e9009e04e84a5000e02740ef81e11366129c4d5802701960a72013c9af000e02740ef81e11366129c4d2824b198e26ac59281fd178a0df45fe80ff03a6083c66f85d9000637341788c3d04a208a40ed8c11180a306c4d68d5b03ba269c287839106c21de410d807b13522ec466882ef055e12cc00d8d27004e25fc4d74027804e003c2b781d10731000e4d989b7013a128c00382d1164a07f45fe82f1198e30f412889ab178a0df407f81d3041e08a40ed8c11180a306c4d681df1ab626bc0ee89b1134a337c2ec809913522ec400684b302ea007c66882ef1b3a24d43298ce700f6091404289b1013a128c4d2800703ba26bc0ef81db135a26ac1688099135224d40d88175079a10ec50583370462061c26c89a70f2a158c0c18391019224bc15683a504ae00140dc8247000634741bd85ad01ea0c241c3839506a6063410040039ab6331c4d58b2503fa2f141be8007013a2ff407f81d3041e26944d78cdf0bb230f40ed8c11180a306c0ee81df135a02644d484b31762007c329807b001a33446738245094608c400d8d27004e15bc4d3850f1b3a0bc4128822905de003c21c8b3b082200dc6d083630796000c03c897f135d01e60b28d3100f20f0a042c9b51a360be4692842f08fa10e42b7808500ce) (ReplayFast.packedGroup 6 0x10c02c8981000626cc0658199001605c4171812905720ed400489a50eea1b844da854d0ace092407c88310c36005e4da89690a450026004897f135d002602c800900ce008c61e8003136e010c02c803b00ce01dc6e6800b001226bc3c989a5136a099c5288d5b13660ae41da816705fe337c68d8017199223243e7801f0ef213c40e28087040e018407c848d077a1bbc2ea82a909ba02d40348055010603ac09f401f936a346c66f800313660bfc02c89b702ce019c6ad8043135e01dc6e6803b002e332400f81df010a0d141a0832100e9007e00189b70086016401d8bc3164a2ec400f89a5136a346c0058cdf13660bfc0b380671ab626bc03b8dcd002e332446482f91a6207f45fe80ff018202f420b8275085a074c2708c0500121e4c4be897b05720ed46d68045136a0be46988d1b19be000c4d982ff164a07f45fe80ff018202f420b8275085a074c2708d5b008626dc1a285e500f20dfc1d582df05d2089c27b81010245011603a80f9008a12b41d8829903820ba427b8193167a158c2fc8507071636742fa877100fe0372022c9b70086034c06a819517862c945d8801f134a26d468d8cdf000626cc17f8167135e005c66488c917fa0304602806b06320eac250804480d7000c4db81670c8a2c944da82f91a62346c66f89b305fe07f45fe80ff018202f420b827503a613846d681c11b3a0372011c06b135e26a449b865b134a13c41ac89b51192002c4bd897d04ce090c3bc8091010e008c0e3805500e217544b28253103e0aa2035c9af164a07f45fe80ff036e074c60289a9061e356c00189b702ce26d468d89a5048630f432282f91a62337c00189b305fe2c940fe8bfd05e23324203841704ea10b45d780431b5a26dc27085d905fa126c2b781d1088e01ec6e6806b1786007c14c83c71a4a34e42ab867f1b8a05946ce81ae80f7176417e8d3100f501864d2800b136a099c00189b305720ed402c8043136e0b841c0834105be089c03480610106044413e812904d604fc2218096810f269400589b504ce000c4d982b9076a016402189b7068a20c42da837f010a0b7c09482270baa04da042c2b906fe132c173826c80ff234c0744075934a002c4da8267000626cc15c83b500b2010c4db82e107020b7c173822700fe01a40308143010607ec0e68129027d005e17c8d31164a07f45fe80ff018202f420b827503a613846028bc3134a01d42ec801705fa01ec1d8834f076d01ee6d686451b3a037201dc9b3019600ea033c981135d002600189b305720ed459281fd17fa03fc02c89b505f20bfc66f800b1a36010c4db89a513562f1403380cb06fa089c60281d3063a00ec4d48baf003e26bc4c082670012356c6e68c3d017a138420b8275002e332415480910ba9005e698842d1b5a176400b82fd0632006403d403b807626bc4c0819880fb36b46d18db11b8e049c0b2407b9b3a037203bc9b305720f3421a82e502f617240bc837f02220a8c13682d7028501d60fe8bfd01fe03040e984e10bb20bf45e18bb1003e34c405e841704ea10b46028dad002e0c6400c83ce80d70f3416c4059894a010a02ac36f1369009e013811a80a71b844da854d0ef225a43178713007224dc13386630b2a15a40c5827d0236122c0fc827f0f9a0a1c38e85a30b61013e4da81f912d215ec084830a8017002c4d7403783de00da024c57b136a36fc25a807703f210141bc85af11ee0ce201bc5210659002e00589b2805726a44da893712d200aa005c00b135a26dc0018043076a0ae424481db006d01164da844505aa1542005c00b1356269412180451352195c1da800305721de44da8043136e26b424480490a9a05244b481db00d6260426781f900f218e4029837906ee15ec06980d5051e047c0ca82f30256013a024cd1b164a002c5d7819d135226ac18781fd043214645e1801f04b2085c0d389ad1826153c60d8c3d064e00bc13a89a5008a0ed400182b9136a010c4db81db12fe260403c80491b9a0162027c05503a9012612189b513521de403581f9135a076c1da89b709120f3410485c7088a0d0401e8551089a0e9c30d828f064205740ec81f102a610541374045894a010a005c0430006002c02280c68017010c4d681db135a0124001897f13020ed461e804f00ea373415c897b12fa0bfc4da89a50292332459280c11786053c27082f91a36337c2ec82fd000626dc0b38d1b164a03040fe81c91786053c2708cc9045209d46ad8043135a12244da8dad134a002c6988d9d167a03742c18047093a0c7c15081030c3501e616a809b0bc901d60018043136e076c02b404f964a03045e1814f09c207f40e48043136e000c02489811ab625fc4d689b505f212246098d1b17fa076c016822d180a015c6ce8c1b1b9a16140178275009d016660989b505f2356c5fe89ad005a26dc021848903b608b46ce804f9a6210b468d89b51b5a26dc0018b25134a337c0b382e9038213dc06e85e9096a0064322865302c6007c02783c880172c940608bc3029e002c664840709c208a413a842f1ab6010c4db89ad091236b44d281db045a3674698843901ba0c8c25a80191a4a058c1cd83c680af0ca42e48208809f2ec41a78b3c80931294021c9b912fe26ba01ec9b51352090c3bc8657038a0f6a01bc22d033500ae4da854d02d20d440f6400d97fa26ac59281fd178a))) (q (q (ReplayFast.packedGroup 6 0xe5a000c00112fe26ba000c003136600144db8043079a012c00489a7134a000400b89ab135e1b8403b40018002107c15b807903c20072000c9b500960014012801713560be468d89a50012337c4d389af0f2a160c2b1836b051a34c45e18293136e010c1e689b300060cc461e8d5b05fe2c940fe850f1676008410c8dad17fa00440e980bd09c2105c14281c100a6126c2b781d10032077450581db03c2036c05c8c110efa26a45d8800f0652002c327897d0b920004326804709b2367469c8447030617ac18386371992146c01b4019800626cc4d28009002e012c00289b700860f344d78331057610d401389af1356269c2c1879501721bbc4da8267051a248c49789290a760a9c00c81f903de1f1c044844d0faa08ec08f83490051009e00189b305fe269400480171356012c002802519be2c9459d89a70a1e30f45e18293002207f4010821917fa074c2708285136a0be469880bd082e014c68d81c10936356c2b781d1135e1e542c1828d136e010c1e68dad13522ec419480570b923044079800f1b3a193c2f5864d089634e41838557199212bc46487cf00d60604071850500e9007600589a8802f26bc00189b3000a26dc02183cd009600244d389a5052a0b644d48079136900164db8005009600244d389a500f200244d389a5035226bc2c189b30f2a26dc021804b000a000c15b80250aee056c1df83110a0a09ec0ed8c11062e03d42ff856300ca0ecc6988d5b187a2c940fe850f1676008410c8bfd03a6138405e82ff1b5a26a45d8806f034a00e4017805119be0a14029802700122cec59289a5134e143c0d280170bd2007400740278c9e042c24d856f03a2111c02c80e30586019c6ce85ea804b26044d740058012269c4d280050b0626ba00cc553004d001603f8d5b0012269c4d289b5008600946988345000a1e7c146856306d6006449b8cdf05f2346c025800313660bfc59281fd0a1e2cec01082191b5a26bc61e81a90172099c5fe897d12f61bbc0e980bd008e138420b80ef006a26bc4bd897d04ce269c3cf80b90ac60dac2fb835502c21d4c3a587190aa609f44e285111282039402d4035806a34c459281fd134a00244d3850f1676008410c8bfd017a105c07781d309c236b428d8cc90bb20bf424d856f03a2111c02c80e30586019c6ce85ea806b154c13e87c7006a25940228cc90bb20bf424d856f03a2111c02c80e30586019c6ce85ea803b010c0018135003901164d7865b134a232411e826b1282164a01ac235089900964d28009134e00143cf828d003226d400189b30572012c4db807f006a01144d28009134e00143cf828d1366012c4da801900fe356c2b1836b0006346c17f8b2503fa143c59d8021043236b44188d3103522ff40e98cdf05f21e7c4d78c3d0172138405e897d12f6154c07d80470a3603bc6ce8cc90049011649b89b50cb626bc05c8779025a08ec2bd84c1023e18ac0d1869509ca154a01ac003057226942b5815b0069009621c85d9004900664d28009134e00642c189ae806b00d41c34019934a00244d9804b000a000c4d389b500fe34c46ad879f051a2c940fe850f1676008410c8bb1008a069466f82f91a360bfc10b8dad187a06a42708039034e03ec0e080ef0936017c2b781d10032111c02c80e30586019c6ce85ea8033000c15c89a50012269c2878b3b136e2c9400c85050c8a11dc0ad8015178500ee2ec82fd09360684223805901c60b0c03385eb0ade070c6ad8d391302193461f865e800b00144d7402585fa01c2002c9a5001226cc4da897d19be26046ad89a70b06158c3ca836b007626a41a7877912f634c400182b905f22c940fe850f1676008410c8baf008a26dc4d58441178a346c02582ff042e36b461e81a90ace13845fe800d034e00bc077805f0326051c25b80250e361cac002896502662434175403b935e000c00489a7134a26d469889ab00fe356c17c8563178a0a4c592850f167600840fe8219096600ec68d804b13660bfc10b8dad0f2a160c4be897b06d630f40d484e1001a069c01780ef19be017c0e0807b09362ec42b7834f03a2011c223805901c60b0c0338d9d0bd5011e2b1804701d214143a5808c80bf018417e849b0ade0744327864d1a72155c33f844b00b201a407140138c9a004a028c35f0656017c18d805080971294021401d936e110400182b90012269c4d28c27003a100c289806d000a087c08e81b501ea017402585ff010101ee4d58bc500f501a616183c100d101fe4c089ae80f712cc23b401197fa00440524079935e1e542c187790cc60c540c440778012269c4d289af0cda0a5a03acdc1058101c6223849b00b215bc07185eb00ce0b0a009cd39067615bc2f583cb00b2038c161806700d218c400984ae80df0e8c12a838480d7371c16e40699b8e0ac2033cdc505610186669822e80b337341804055846e0c92029c4270859013e213842e808b06442f8403b8a9e17c2008c011078900e61f189a8804725fc4d7401f86c20dca00bc27900dd004601080d8801326bc4bf80088017116c1944009935e00244db800300162604008400b894a010a004c9af002e002c00489a51352198c4da803904b6014c2758831009d005e4d78043136626041da80030572016400580090dc2007c4d58793134a1dd4336848d0bca26d430d89b50a9a005c09c401f936e) (ReplayFast.packedGroup 5 0x8640008519187a13842ec82fd136a0be4698849a802715bc00a81d1088e016407182c30026019a00ac00313660ae400489b7134a36f46df84b50a0a191448980bb02b60c6c1c640139b3a17aa008c8d71389003e4d489370cb61692006c00b000e00144db8043000226b424489a50012269c4d787990b0619b43ba82bf049e0902005c97f135d001e00384a50085001e0218001135a076c00389b7091209044da82f91a3636744d28009134e26bc2c180050f320a345fe802d187a002c4c089ae8017356c698800118262c944d28009134e143c59d802108f207f410c85190932085c0d380fb19be16140e081190872000c4d982ff1b5a26dc24d805f0ade17a42f58373089600441cf400792fe26ba002c001135a010c0ed8043094a00044d68b2500122cec4d289a70a1e26ac6098bc50526001461e832703fa008410c851909c2337c142800313660bfc0038185039200bc00789af001a1dd42c1800b1ab636b44db8013000226b44db800f008612241204013936a346c0a482f90a9a0bf408c8cc90972193423e856f03a2004c225805901c60b0c0338dbd1b7e12d40088913013e02ea009cd5b0d5619fa008c00313660ae44d285050c8a056c00a4007936e010c00089ad091226ac0af8041044a2c944d28009134e143c59d802103fa30f40e482190a3213846098bc50526001400884b3064e00bc00789af001a1dd42c1800b1ab6000c4d98cdf05fe1104045828500c6017403983d5032a36742df8d31000e24dc31784a5002d001e5d882b30c9e042c02a8439094a26ac4db89ad0116018c0fd82b905fe356c6d6800702d600fc68d8012802f26ac4db89ad0116018c220815f09120894020805d00e60f540fd819507ae0ae410e80310502001c1818901007e142c1894011801e26bc4d2800d0eea00244d38583136e26a400d89370c5e198c00881850ace093c2e7827b0df6068c4da4011801a30f45e289ab00122cec5928001182626944d3850f135a26a401989af06d2332466f84b903fa008410c851909c2088c00189b305fe042c4db8043043a02ac0af8489044a072401789370cc61dd431780af06ae003c14980051b5a00b40fa82331b3a34c402a84a512f604144be82cf136a346c02683450a9a25a4024803a801f25fc4d7400d80861294011800f136a00244d382f91a362c940fe89a50a1e2cec01082190002146461e84e1001a304c5e28bfd003e26b401685e9039200bc0058dad000601846ad89b319be0bfc12f81191a62017a007c043094a010c4db8001135e26b40ed800e800f26dc4d689ab02be122400385bf0705003e4bf827a801726044d740058042)) (q (ReplayFast.packedGroup 3 0x1c0ed83af047607fc1a28bc305261e6417f85831a36304c6d6805713522ebc1218d31061e005417c857b007a03bc0fb82b3001633240e0864f0cfa05345fe817f09361044016819704e604bc6ce81d10bd60ad403e400b9352196c4da89a70efe18bc007825b0056029c2ac85f706aa233446285a301be1aec1dd801102dd001e4bf89ae800b001c0028001164a07f44d28009134e143c59d80210432146410b8dad000626cc66f82ff001600344da8d1b02920be46648407082e084c6ad89af0f32160c3368775049e0a3461e84e10bb20bf4027801300060bfc68d89a50292332459281fd0012269c2878b3b0042) (q (ReplayFast.packedGroup 1 0xa94021800509462c940fe89a50012269c2878b3b004208640008519187a13840e489af136e010c00283cd136a000c4d982d9135603ec66f89ad0912) (ReplayFast.packedGroup 0 0x50086128c0028043000226dc1e689ad0912))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800086000804000000000000000000000000010084000000420000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800086000804000000000000000000000000010084000000420000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800086000804000000000000000000000000010084000000420000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 58, 86, 91, 100, 206, 215, 229, 230, 235, 251] 0x800086000804000000000000000000000000010084000000420000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
