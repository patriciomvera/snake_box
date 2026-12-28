import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4c859)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10d197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xe618c29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107147) (leaf 0x73066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45588d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c578a7)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb7d68236)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023045c8a1)) (.fork (leaf 0xd619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda19422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d459895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5d64234)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ba36c668cb)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee37c6b897)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11d88a)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba13425845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6584b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c22844e891) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a175) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a824))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e478881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4d62234)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc558a7) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3346588d)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2844e895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e195) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10914b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c52865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e234467851)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6d66234)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842e859) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c45788f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae15429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x6a054)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x108159) (leaf 0xbbd702de)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f81f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb4561234)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x109147) (leaf 0x7506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbd5732e4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10114b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce19c23827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1622bc568ab)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16626c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb6565234)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x104a07) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbf57723a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba354668c5)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x102169) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4781f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394718a5)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10c175) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb5563234)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x15626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1a233c668cb)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be35c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11d80a)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec578ab)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1b23542c855)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4d897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x134838))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x13224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc52895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d436865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x101147) (leaf 0x72064)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c56d42c190421fca15fc52715c90ade56889cb0c8a19aa15ac14f053e218447940838106184456e427d860209f2159cad50b6e1d8439042b182f61252155c7770ef60a1a153c6e30ea10a961e283c102990a8e3d5829e854323bc5d188f2853f23fc47c814e853b16dc47f88d2853719bc56842998aa6148a14bc9db13c62bc214ac55715b10a1e4bb8286852727144de8af0851b0dd41bb8142851704944a0828792f6053a140c67315a109fe3aa827b15c213fc269427d85fa050a13dc75b17221d52097c12f0262053213ccad90aaa0264114426f954614aa136c5550a4509a648d891d0295099e291824d86e20dbc0a1412595ba24f4092894084930d941b18142848f3dfc7c741b5836a376a122c1b51bb1090e0da8dd6847f06d46ea416d82da33ba11dc16d19d908e60b68cea846f05b4674423582da339a0c2c18519c108ce0c28cde845f061466e422d830a336a113c18519b1061e0c38cc2844b061c6604223830e32fa110c187197908260c38cba8407002c65941fd8322316a0fdc19118b107e60c88c5683ef064462a41f5830630e20c4c189185107ce0c48c268317062c60d4193831630620bfcc0b032605fc5fe41f183262fe20f1c9b1175626d20eec2f909a5076e3ad8b750eb107661b6814283ab1b843ac41d38eba1b4c38f41d18d561ab457841c395be214c5238a1a8383214c5238888837b054c30289230bf106ee6f6886f1bdd06d66e780011ba1069e66286db198d066e6188c33031b183c56b409d813a2b620c3ccb702aa32e20c2ccd519ae05f63728ad902fa2b820c0ccc51652331a0b8ccf119e605be0d3870315a905b6671815919c9043e6518ca118ea2c8c63b40879916043a005c00b193a322c0b5800b031e064464e80871896316c636800b0322060c64e8087193e320c6428c7518ee31a462c819b189105ae62f8b2118c1021e6458c41162a310a005c1b5010e064462e818f189e063461f8189185e05bc0b68171030206140b5800b1f1a3e2c5df400b80162f320b5c16b17b506160c28be4830306045f9417182e2300a0b6c16d182505be0c38c20810f06440c781830312062c6388c7318c2316c6258c4d188630ec6148c1b037605fc0b78bfb17fa2fdc5f5808717d106ee6058c070d0106d60c8818f0306321c6448c7518ee06546368c5b189a066e61c8c31161e30ca0cacc7718ea317c58e8c608327064c5f3815117d1064e0b78bea832331440ab8c52831f060c0c68c3c8307063c0c8818302fe05bc6068c0f180e2fec5fe8bf717d602145f44191831630720c7c189185506360c6818b030e307a0c6c1891859062e60a8003182d062661181531849061e0b68183182105b60b8816d180105c60c0817117e106060c2818117c506160c281871f163e245de418780162f2a0c2c16b17b1060e0b6817f17fd05b60b8816d17dd05c60c0817117c106060c081831f123e1c5dd418380162f220c0c16b17ad05fe0b6816f17d905b60b8816d17bd05c60b8817f1f0e3e145dc417f80162f1a0b8c16b17a905be0b68bdd02de05c47c18f81176905c60058bc282df05ac5e8416d82da05bc7c28f83176d05be0058bc482db2f4c0b5cacd179d002e5648bc0801300245b4800a82d300245b3800a82cf00245b2800a82bf00245b1800a82bb00245ad800a800f00245a0800a800b0014580800682b3001457f800682af001457e80068007001457d80068003000457c800282ab000457b800282a7000457a800282a300045798002829f2b3c5658aec829b2b345648aea82972b2c5678ae882872b245668ae682832aec005413f955e002a09eca8f001504ee4fc800a827327dc005412d93ea002a095c887000d04a64418006824f2204003412590fe001a091c87d000d048643c8006823f21dc003411d90ea001a08dc8410005046641e8002822b20ec00141139072000a088c83700050436419800a821720c40054109905e002a07dc6f9000d03e637b800681ef1bd400340f58de6001a079c6f1000d03c6377800681df1bb400340ed8dd6001a075c6e9000d03a6373800681cf18d400340e58c66001a071c631000d0386317800681bf18b400340dd8c56001a06dc629000d034e3128006819b188c00340cb8bee000a064c5f5000503062f98002817b17c400140b18bde000a057c5eb000502b62f480028157179c00340a98bca001a053c5e3000d02962f080068147177c00340a18bba001a04fc5db000d023e2eb8006811b1754003408b8b42000a044c59f0005021e2ce8002810b166c0014081800e1664002407b800e165c0024079800e16540024077800e164c0024075800e16440024073800e163c002407180061634000406f8006162c000406d80061624000406b8006161c00040698006161400040678006160c0004065801215e4005406185da001202dc2e900090166151800080af0a7c0004055853a0002028c2950011012e0c88004806f0634002403583120012019c151000100c60568004805f02a4002402d81420012015c09f000900a601a8000804f00c4000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x135e3fc8ada89531fcc56d42238fde2b6a0fcc0090aed062e56f8a6f08120f82027c04f0b7e2b5205dc223017632ac6568ca31942043c0c580bb1956328465186a283172b4409b8c8b192231ec0c5816b98be195c63040bb895207e4645816b03f2322c26b84a90176062c63e8c6303ee11240cd81f30326115c0f88bf5160e2fda26bc1f9191612a45688c7718f602ec0c5416b98ea31ec0b5818a8177317c05d8c60899f2b6c3f88b970fe9071e0e38ad48993271c32281e2898f0c141858142831f2b842ae8ae102f6063a262cad11002183414d44c3935e2ea44da44c19a4a1d9469344bf93d2223447944bd82a2223c2e785a889771d740ea44b984f603ac3b0814e896726144c68af088af115c60441f983f2325220fc41f1ea512ae20f8f50895307e464b419b833630d2224c4491889129656c809b051e08a21a6ce3f069a3902251cae309c211e426844a19d2225f47494111936204441f2449f8ee6081c0a78497800a0532249cdb503ea36ca246cd871ac635aa244ce3f12023902243c98715e103f656880ff163203f2242c8210fdd11fe0008359087d11f632987ee88f32a1427f8ae088eb0b6424e447382f6126a231c4fd08b510ee14f843b029d11860bc8ad888b713445a584c888b325e44ba8af08833247c1dfc29915c90d465688107160a040a144c505033a1352101c5b1119d07d64128adb05122b620d5cadb04d609720cac219042e050a0c8c49715c1063e2838418830f05442d4418595ae1ea45c787a483071b443d04181924624840a5416d87860efc57740d99c7e0d44720408793662ebc4d7400b830211640b681850312334c0c381f50356002c0c1818f032232cc6508cb518be06540438c6118be328c6508c311866036432f8ad0810f30e4626808718c2328c6218676810f316c6248c5918de320c0438c98835706ac6348203021e31fa0fac203021e07d46418c9b001632d222cc17119f906066888d0f08b233fc0c08d0088b306246678233047608960b88cfa8313089422c81f9193606240fa8c8488b332c40fc8c95191632bc6518b25194107e60c48c8118fe06540c5c17f18c906260bf81ab18d505fe0fc845908b606240c5845702fd116e0cd8c3688b311246234457980a174c60344559b82001c6e144539bf600146fe44519c122264705444f9d8227cc761444d889a2b7c7938a711e49113679283a91e4d107e5728f4f083e3d320fecf6f02d23dc20fdcf7700123de20fac1ab18de07f4224818f189506ae0fd81ab033607d20d5c4491891066e6188ad71866066c0418ad082e333c40d58cf102e22b6c3848cf283572b5467981ab15c506ee6f781bb15c20b6c6f6422984522b62225c6d90f411126620809d1885111e2d6866a888b224c4e585af119d110e0ab814c8883272c2dc8891119d10fe1688305055110f637087568877214446b44398f4e2b5a21bc6d90f4d10d60be809d045110ce78484ab1e1502ae3aa80eb0156053a218cadf14362e7c50e442f81b60394347442d884e1eb4171442b92762b72214c79f15ad03ae3a880eb0ea9109e3d887b5053d10966bb8d790f722b5a1b4ce911d260d4c4c78adc83b30da40ec41dd95c613ec0ee441f8a76102456f441d8a522b9220cc2d90929103e56a81a509d20722206c71b15a905be0b7870915b5102e07480f10ea510265508ad6880f1a4406983ff8d3a053a1fccae309d2068426543f58ce22b421f9c4db09ce2bba1f7c915122e053a069c69101a61a321f2c93d15b90f8e29c852e87c3285c56f43df8d6e1ae457843dd949229145218a47029e1ac41edc6b315e10f667848a4b1e150f4e14383b30797262c4c8814e875b26dc5c489b88757043409d8af08753138c57143a595c613445a684ca86430d6c190438393ba279c57842eb9122052a020cf550abe3d5a01fc37306d618e41aa403d853e234201dcd2b1a8100964f489ba804700f456a803f00762b440208023004a0ba417582d507061b4c56b43a395b61bfc3fc438395a22b5417582e907050e76571839b89f60dda1ccc94515b90e4e543837e871f21b454182c6871b2b8c1c3c4fd06ed0e0e56889cb15a2223431c88d10cda1a6c14f425d84ba2b6a191c32315a90dfe57184c886ef132457143759e72057c79d436d967a09721b3cadb05060bc21aac88d136d0d4e74883c71d250d2e7848f0b14aa295c0a74349829e21444a242e985d22b8a1a3ce631cf10576766815d1d9d0cee7ac833a868b215c56f433f96a614aa181c3031ec50cee1818f60863b0c7456e4337948a290c57843358c7219b2199c82110520bc456c43318a7214b2196ca3b15c10c9e3498b710d290aee15d885b15bd0c8e07b80f30e2d0bee17d8ad4864314e4293431f8f021b1218ec39f16860e8218dc75f0ec62bc218ccf0909523c2a18bca8b09910c5647a8b7511e50c264678ba711990c0e7ae81671ebd0bee07480eb0e2d0bde4e582ee85eb228c45888ee85c30b8456842f38c7e19aa178cadb041e096a177c63905db27a44d942eb901a2b5a174ca7709950b9e07180f3029d0b963a88b930ea50b8e47d88fd15e10b863358b7f0cd10b7e4378ae085bb2b5416a86cd0da6052c0a78891108a233a16acad50e322e4c38b42cd90ce23aa163c8ed174e23aa162cad1100e0ada12fc25f15b50a2e1458adc84b7)) (q (ReplayFast.packedGroup 6 0x189e0d081428c4b027404d868c823f105c05c83ec815723ac477811f0155188e38387050295158e07280e70ac518862d881868a132b840bd855d031e23cc47782db0a12125230fcadd0c0a2a7c309461b8ca62b44400869b0c0e272c14d461595be2a7c42b85568c272b7442b85c28c232b44304869b0535183e0a7829f10c623d22ffcadf09fe144442986d7029d049e288812707c117ee4fe89ff029517e642685588bef06c40ce8ad50ffe05bc26b45f589be17ba2f8c9fd0be117ce5238a49029d11d630b84748a5b2134296418d831a2b422f8c84f0a5917be2658b370a2917b6156851e8bd70b5c28f433186622b922f4c529041e2b622f3cae50aaa15b42f2c2150426050a29dc81d0ffa14ea0f5c1e703d60a922f1c1750a3517860e28b31038d177e0f381eb029914fe141826b03320992204c4090a7e2b7a022c045036600e22eec64b09b1176e20289d715b91766186830f0285175e43385588bab3a7474f83531d0a399c73845c395ba270c1f245bf95b61bfc3ff84ee8b77137c0ee45a995a2041c58681008b4f2b842ae8179092916967368e868b47391472d45699c3638ba116ce1b1c6907ce0f9822c893f35f46c944939afa3662229cd531acd11466a98d6c846b08d46a0417182e23472226cd051a3911260b88d16883f341468b437586ea114c6bf437586ea11446b4437586ea11346aa4375846a11246a14235844e08d4696422782e2089c68c4171841205c4683431f8ed607fc24f42c38e1627fc0aa86e30da20c7a123c569058505fe0bf8492833705fc648819b06ea32a2104c17f0412091c6494245848a107a227c44f083d16867838f168b3f3c1478b459d9e0e3c522cdcf051e2916667718ef48b2f3b8c77945959d6208fa2c9ce8f1d4516467468ea28b1f3a3c750458d9d1a3a822c5ce631cf5162671d8e508b0f38f472845859c7a394a2c1c1bb1c4d06d66cf81b48b0336840da457f9ae636222becd751b1515ee6a48d5e8017002c69c44ab801634da249cc91041105fe249817f18cd124e6318c7c83f73d9c0fd423b9eca07ea119cf671ed508967b28f6a817702ec69041f18176347a005c0bb0016348a0c4c1f11a1102ee2498225047608cc05d818919a1124e0f88d0c88af07c468541fb9ed207ea181cf5b0605107e7a4841e88ab3d1425542459e460912227cf210489090e78e8242847f3afc11f42399d7a08e20aecebb02ba113c763415d82ba3b4a0ddcdeb037508de6f48236845f379c117422d9bc608b20dacdb1036908866d7822083ef36b40fb41f39b5207ca229cd6508a33544226cd3f089334a411acd15044f05c46814209994e066a0b8c37502e208d41138cc9194a08220b8c17119e90dd6647824798c631e20c9cbf7032507f65fa819283f7091c0fd81fd1ee907ee0fd8f7c848f091c1ba81fd1ee50dd60fd8f7a848b091479b844d1e5909161ba8f408487090c79a844d1e55090e1ba8f3e847f08fc2278eca847f057476b42398472113c764423982ba3b520ddc239047e06ec6fc423f88a6381a11cc4511c2908de11b8239037637da11cc4531c0908de2288e12845f08bc11b81bb1be908de2298e02845f1144708422d845a08bc0dd8df2845f114c700422d88a2383a0dac1b5045a124c6df422d88aa3732110c2450442124c6de422188aa372a0fbc24303ee124c6dd41f788aa37220f9c23f03e6124c6dc41f388aa371a0f8c1f1047202ec666822e83e305c467c419b833608dc11682211995066e0b88cf6832707dc224819b03e6064c0f884568af31b7456b45779e5e11e4798426795ca1544133457595ca1554133415b82aa06bc0ba815a890f3a447498369090d14b6000889510d2210a23ecadb034a06aa23ac1530bfe17e221ec75d087910fe56d882108f90f7e570855108e90f76000843e812b05540b0815a80fb054c059809500f90c8657285390a590abe1908ae48133054c04c807c8553290c52283df07b906b600082af055105de0aa81ad02ee056a0e9c1d315a90dce572837304d9070600281c085330a64572445b8ed607fc6518ca10d521a8c24f814515a100c622d8ae2805f19643c181bc805700bc01583b4805b00b401883b48ae70eec58983b48ae326c45c389b88adf2b5c3d48b7b0f4d14ae2958ae48adb148c572456b8a5a2b9224ac49515c1159e3d28ad68acb1e8c56b4563800e20d22b0c72115a91566000884282bf057c548455794322b7a2a6ca3715c1152e0b38ab08a9300144444547946a2b822a2ca3d15c105a60b485708207040c56845438cd62b422a0c66915a114f63368ad08a771fd456d45298fe22b6a293c94315b9148649f8adc8a3f0004154451d92822b7223dc47b15bd146e0aa815a873f0e7c56e43a187422b7228cc1590df5041e0838ad081ff03fc568410182022b42082c10515a100e60a880388903120456f449d893a2b8224dc49b15c1126624c8ae0839f073c56a41c983922b520e2c1c515a9072e0e58ad4839b073456a44d189a22b8a265c4cb15c513362668ae28a2f0554362422b84562b62118c23115b114562698ae28a27286c56f4511943a2b7a287c71d15a9143638f8ad48a171c6456a44ff943e2b7a278c169157900260048ac289df1fdc56d44eb8f422b5a271ca1515bd13762928ae484c3098456d426384c62b6a26cc1530bf1) (q (ReplayFast.packedGroup 6 0x19144e589b0903322442fc48178cc21e7a404c1f510122b62407c6ff0581202604d8228900b1bfc28642c595a216e4162410195a21ffc4028ad500920402342cad5039605960b2857915bd19be46b86850252053a326c64d0cdd08461088ad88ff72b94107826c83ff349469381ff040e05323fcc42107ff026c1d841c98d360ffa01ac1c7006a07223fbc88d139626ca3fac5d10d211ef6099813515dd1df61ac82d70bd91dde56a84df15be1b64539850a8a4b2b9429c8524880b0fdc202888d075904de0878209026e322a39cc64f0e0e1734310472b95060a9c3bb82c683172b7c426818a8def27a432989ae8583194c16046bb82b2053a224cadd0efa14820fec44903fa1ce2224cadf03fa3c0c2d087bd0d7508d631b84d6834f069c6898ad10e5631dc224803b0f5208d2360c1fd0dee3b647278e611c921b022cac1fd0d75115e37b859482bb1bdc0ae4375834e115a0f9c6f503e508be37a822e8327069c0c983751b3108de37a82368b071bd42c141f1834e07c20c4c1a7031105c60c981a702e102ee0d380ba8fe7064c0d384488fe3064c0d383751b251fbe0d381930469089e0d38193044d08260d381930411043e0d38193021d15ee005857a889f07f4227424583fa0912121c1fd0485166676c85988b2f3b642cb42398dee08e211fc6f71d6608fa3f4ced91dbd1f6676c8ee08c7b18f4320814a8577216415d8adc83b3050c0ec87d785ae0ec2242c48515b51f560b78ad5034a2b8a3e8c1b70372050a203c48d1a9a355a03bc0770b8a101a3d9c7b70f66053a16fca8506ed0b6e16d82de8f9b14845cd851c8f972b542b08b8d08191f26571850503660dda3bfc9c70efd1f162e88a8311d5020e0418ad68d47328c3518ca08f872b7473483530e5d1efe56d81b10506098a3decf111e260f6477c8efc8f77203428547b99e121e7c78547b58326069c11384c100751ec627481a509951eb64f089ba869b0d3437cce331c2e387a258c88b111e052a255ca4b09622b82005c1a709561be468985770f5a002a37cc1f1001515de0f78cfe834f33142bb8cc5198e1be40d38ad68df3059456a457795be15e466341fd8aee2b8a0c9c1930e562b442de81fc8deb1bd437c8adc8def3adc75a86f713b22b423d6c1890175194632885cb0c411ea62608d008f4f2b8416c84fb09291e9656e860b0f47264421540c9819202f434647a195ca1544198479f94c629840a7402d91e203ac14f402b805600b4083463b8c762b7a3cec2cf078215ca09bcca3026e32823cdc3f707d91e6656f86d7109a0f823cbc64d0ca2052a377c6ef15b9017e02f8795808600e2340cad10d3a16d4340879396ee14f2340c68115a11e2656e88590eff18341f2477d96f20e623bdc4fd09a91de653883a885ab2b5453786d905a90ea61d48ade8247234409188ce81e713ac0798566808f011c01c477790d2052a3bac75d0dc21d4a353c0ed0ea51a9635386a515e11ba606686e88edf2b8c0d2875b89c2132a376c29f0dd91b0672f8e771d121b023a7c29f029e214c46b47498c1610ea375c6eb11ad1d1e23c88ee869f0d3c0a647458aa614ba0e9cad50eba1b4c0e98b6f0ac11b2e56d82830d951d0e3ae814e8e733c0c2d086bb1e223c4c18c8ef71df9033606e80cd0d1d1cbe738819b9d0a3a620bfcad70aca2e2c2b3410f82fe043c0cd446988d2126a396c26b02822b5a395c1fd009e064a392ce1f1c651c8669287791a4d1c7e7848a631e1507be69281ef1a4d1c7674883d71d2518ce02486328e37157416c83b116b20ef238cceeb1df91c5e69287731a4d0f2e74883cb1d251c5607380df0a3908361cc80e107c9082e105820d02851c4e4778ba111e11c462e388ee8e131b340a5470395b609ac0cc825e8dfb2dd415a46fb9a4a1dac69346f99bba0aec6ef46f79d6a176c75b46f59bba21646ef46f390ae2882378cd770f6635e2363c6c70a2d1b062c985d50b2a3ab42cb82390d811bbe42888d702520e62376c14f08762144375cb6f11a91ba6217851c8dcf215c372c6d71492138a0a0c6d915a90426084814115e10526041860d01fd05166518ca1028a05240a640f581ea10e236ec16f15a91b3e7448e9c8d9706c412d46c989f61452362c28505e11b0e14f814f10c223d2051c50b01461432360c59b1dc21aec35fceef0d7b3c0478846bb889e090c1818455044a0cec11d46b98dfa1c040a545ef8bde2b8a35ac8d11736234a359c60509b119a657184fd0cd11ab62e8838e8d57182c4a340e981d215ba350cad10b6a234433180a916ee0fd234fc60109b11a5e56d825b166609822d5c5ab030d1a2e34b8b7d0d211a2642b8685919e029446b434995ba0a2c143860b06911a062da869d07e919fe57181a50cef2b8c27083a48ce72b7442b8a9f07c9199e3338ae28ce316e453788ce8cdf187426c466d95a227542dc866b95a2183440685428cd32b8c0d883768ccf06c4282837688132a8c2048adc8ccb2b7430586128cc702a4052853c8cc313ac06f84388cbf2b4434d8607053517fe56f85f30bfd142615085088cbb1ffc1d146558ada155456c40bf817e030c0a14647842a084c2ec463b8dae298c27146358ffe1bfc3fd463395aa072459381ce870f06741c3463188f213ec475462f8e1e0694111462d8b5e061a315c70d0e16052a314c70f0995) (ReplayFast.packedGroup 6 0x89a09bc16b041204da325cd591ad6242a108c2110c962b6a4b6c5d113da23da4b5c9e911ed238604d88e092d308e471b496795ba2754306842a92cb14e42928b3f0ad5258e3c087830295258656e842b175e14824aec94f15c5082610486a292a32b744e183988ca3224c328494f834a151627484cc865b0cb45d28544929b06bc0d9828c929706a40d0828c8d770f444c586ba9293013c02688d487ff15741ff47f985b215743fc494595b62004267494381360eca4a0c6db127f07dc6c08d968deb0d640a1409186b602421d9c3b116a20eca048c2a50f3a0edc048814c812b05e404a41f78dea07da0f9c6f503e5088637a82208b031bd42c041b58dea06d2240cadf0a72120220ac35707620ed420a816c927b18e44e589ba8d771aec0a6474789f61d1a49dc2c90a3d24e61db83b513e60b6c47a45a19dee2b8411b8f0103fa168477585951dce0f64788493793d202aa29bc53702d10afe12682be92670b6c16b82d10f8a2b82497cad1009216a21afc35f124a2b72496cadb0e1610fa093c12701f6053a495cad113aa16e42a1491f853e10ec2db86b4895f038449b89350cdd12ae25784ab0299245e2e5862c852b0a542a9854c922b1ecc56b49138dc21d9c3ac47bf95c613a40d284ca8d972b6c3df8b1b0d95240e4848bb3120521ee44b887a92231bc456b490f8ba22084075490d9c7e243c720490b9b06353422948df95c61bfc46f8628905712ac4154909927224dc2714907912e173c4754903927224dc1f0454795c2151c5d9854c869f270c44683ac81b338fc72080d9069d23be57186c9166a0e72474c56116de14320b2c16515ad239e4e188dc91cb17243b08754852f1d7c3b18296905712bc415468d8c3a1a32471cae309d206941d248e1850a08a246fc4e915a920e6570817b107123764f08354806f2b840b9803691b71ff440d84ee87df38fc1f78e408a0f2b8428382b0902b2b4440a8b6b0c21234e04d841707611ade572886115ae068c29c849a8d631ac435b834a8deb369413b8da281771bd405d88cd1a3502ee05d8d32919b34946938b3b1a25231672b8e5506be249456e462d8c8218b2460cadf0db2215c45fc4e317660f8245ec7d50c522b6a357c0a7029d1aa635486af029d1e163c28ad915ca154c1b0852285632b842a982b0916f224c2d5464f8352017a2abcad10802013407e451195be155c5ce85108c971e1456b41ed8c96193c0a541e983da07a457746038c061362453c1b104c92296680844d15aa34bc69881ef1a26107a1b6cadb018a09ac12fcadb06da097a421c35b10d6210c56e46c58d8a2b6a44dcad50eba1b542864877909a19c240acad10c121a6c1fa481195b6097458f82628fb32a542a5457d8afa358c6b740dd8a7a03742a14599991605ac08745978152027c34a423f847e1662117c23f0b2d07de0fb822e83e307c469946f5817634d22ccc7d90b3108de3ec8ef0837708dc37a81bb1c511db611b8e24847308dc71140d79d5e08e206ac0d501ad121e1a98add07961dc43b6848684ef204456b881504ee2b42408cad510222b5a324c5d90c9104c603a8876820b2b4409880b302091dde4ea889a89930dac264410190020402380c4e90eed08d656d882104691946380865084e309ac138872d0a1901de03a807680bf02d402f48a3951614523d8c7b115c5228613582710e5a142a1c3c38715c5197632e8ada8cab2b943c286548a7714ec56d45dd8f0618142ee452d93fa14b2022c301008917d657182ff0be9134e23c84d288e72b842a98472913f0bf43be464d92521932423c5b1108d12b67848f0b086612b2422c84515b51f363e68adc8a2f1e0436687050a2d22763c186170bfa17722f8c9210be116ee2dd8ae2857b0aec56482bc889b0dd4226480b86b20ef219bc3370552202c14d489b8c1a221a444c5b511a9221e42b8a9f128d221636684ea8c9322644e189b6818f26dc1d6825f0c92031c568488395c609f4440c4df099521fe756823890fb17443a8487790ee2b7a43dc5cf015521e60fa825a81af035c0a148778be61b5c2ab43ed88360fb222bc4570b2d21d611387ef007607bc68947e99d3205763f48ea902b921ce52d8f0a8e871d843a141e390d6078c4e1886490e30c641a58ae090df38fc5a78e4090d724941ad8adc90cb0d6c56e42eb91260baa430cae509ba2d54295485f93d221762e888ee90b727a43464409938e26ea0d1c40915ad067e0cf81a3028513261ad8add124a132242ccd6b1b011eee56a85b90f751dfe06a85d8826f2b4463b81368d7f090c3ec86be89371dfc56e405b892a016c24d47538dc22a0c3a98b970ead2126493892902950f8e1ad855507c521161318b1b04b50cae568880d10890ab6156832a895b12b457748478e0212f2422cad1139616e429e4843938e26c2160c2c115b51b6e6bb87b31af1081605985a8840308041028aee82cb059436d8ad4816702cc05a814290833a7441fcf111d5a3c0411c883d8fb23bba41dc09b105d13c64018a6b09e120e657084fd092920de57084fd093512be2578a4b15c120d632d8659029520ce3ff84ea8af32b7c2bc84e290630b6c2b9482f876e2d141da482d81360eda0c6c8010c1a150a041c083031920ae3cf8003029920a64c5814e806f00dc0c8482781da1d5a412c86b0ab1207e4f0838e903b)))) (q (q (ReplayFast.packedGroup 6 0x1c5456e403f939600fa49cc82f127117a610885e893232a7456d498b93222b7248dc98b15b912162428ada8baf246c2eb4a1f943e2b42252c4a515b125fe107897e907320e4570496592ca2b924fcc77913f1253e4a78ae29207240c56f49178e1a245a364c6c915c50d16274877909c20d14184413180f204c2188c8990621284e5098adc81f703ec5684739911e1ce20f9caa103e5244e4f685d112da243c40dc0d3053d1eb64e187ac8d53206c48945c194a2152a2d5c5c10b5503b66518ca10d520512074c0ed01d11fc656889d5031a16bc4b1418383062b5a358c7f103e5124e553800887b73604249434b9e123c2c5298f0b06961ac452683da83ef358c3254193832607da0c6c18d15a12ade29c8249141d2ac629c88608f5f23fc2e488f6884b35dc6bc84250f5d2abe2c68e8908ae3a7443f8aad9dee2b8456f8ee507b21af2555c32d15530a1c3bb445180761142551c9e1120d2a866a687f0866f0cdc56841cd8b961d42068cadb041e03420cdc19b01ad072e0e68b03039522964528a169437392c50d4a9d8c6e1212342c5df0d092a6670f83d495230a7c42f4a4b94262d5c3bb4985807600144c281fe812f108404b498b90a2262c4a849918c1626443e644ed834614e41f243fd9496179a0b4c4ed0a6a0ff413a8168896f068c29c8a0a896b2b941b5856c81b3056406c449f9c663a74724887f093d110e7848f0b069612dc25a8442951f2a7c56f46a9800a1aa2546c27704b9109e63a8ad11a022b5464586a302d5065e0cb84268e5f2b941b585e68a872b94107856c893f08fc0208a1b0e5e0572120cd631b02242c2a186da847b07cc24f8d771af21b6c120823d092d2a2e11b8f008e2f21a43e245438e2e00ea050c0a10a852a1e16d83b28d83010c56843d59c6629da1e6ce911d260f341ea8aee8b3338ac24486c080bf166409b805f18e91aee6cd822087af0f5c35d4a858bd6050a3ebc551028609343eb4a7f9a5e285a04bc371012d29de7248a1a94eb107c01d4a71809e013446742019d223a4c51a83d5079a080204bc09707611ad64ea86b494db00ec6ac4a6b904221f2533c03b08a51aee4c886ba94c738cc7428a5b9c92286c73846c19c661b0252bce850fd129566cb81f6949f00ec6ac8d6a94970b4428f46bd8b3620f435e85948d6b0a7c35a45e38b6a2342255cf0909563c2a02ec36f0bd5011602e80b50089109e10985e28547109c151445588aa050a45bc5c1116d05860d1887509ba058414645dd8c3a1772242c821090a2e6425445a38ad2168a08ec121023a0e6238acad70c161c540bf4a4592f61f32411cae506c22592225cad7153e112a384cd770e1235e2028c25b00a20972004c823001123864708ad894870dac1fd811e84db0dac13647af8f5e2bc2520cadb12c62512215c8570855210e1b5884287232b543b085b308190dee1bd8391141d28fe14c8ae093df344c4f74a3d93d226da050c0a1053528ee3068183953e060a51cc1950ad927be3f989ee8baf213c2eb4a138c1a284a51bc5bd13aa215c4674a358e3a05341e8ce9107a23a4a4f7c03b0f5205aa3d1c9ef00111dae3b587528c1318243d14a298ed61dcc0a74827885203dc4134a2393ca26ea4eccd771b011d564278962814f023c05387548d6b1ad42da843a85c3275456b860d05c216d407989d113b2214450e8121128d284620584290d4f03dc35340539422053a011c02300a500fe4f4803e943f190c2d78542943b23c45b988f4939f256c4e749cd909e126a22ac24d07b90cee22a833a918b14c429a8aee90eb068c54f847a8b4318e44f289b6808301042d0416b939a05ac43a41fd808207f2360c8c500821b020d3c16b139a069a3dac9cd02d61ed22cac0410b29168e46285a2832705ac4e681928b1723142c54347918a0d1a0b8c16b02e11fce0b587f28fe305ac4e687f08fdf05ac4e687ee844f05ac113410f82d6043a01dc9cd007515ee4e6857a801727340058d491ac10c0e02083028677010419d4a1b918a397a50cc9cd1a8d285e4e68d44942b23147304a1393aa19ca508c8630c1e2dcc478442d8b9a23aa151c42d05460b8a029c0530071283e572856b167e1372506c637039219d2505c12505cd0cb657086e114920cb2503c211041e133a502c1610a3512ae25581570f3d20264b1865c88c3118440448398aba20e24fdc257018a27a4572855113f615b456e835f069d280e2e880d30155124e24981f6940327a41a749fb95ca15441ad856c93f3068c237885709fd27de16b83b493eb27a43fa49df81a624da4edc85712a121be4378e2a8083010456c448d9ae212324eccad711f223fc14f89d38c0e274617380fb85362db414040f581f603d2384c24115b116b62d6870885cf13ac17385668bc705842f149cf95ba24644e3851c939b34ec1088d3c938b2b8c27485ee880f358c6b7840693832b941b585550ad926f656d84a9104126e61688142936b20f478049a3912a225c0a5498195ca1554157429385260e623c3cad70f0e2602313c1a90c4d267e24f81f2933b09dc07f408b936e022c2a1499b9506218c44b85cf11e1266643188f087730ee458b83ba931f35dc11e8d78930b09044c0cd4d1af2355c42c40d195b60a14068869692ff0a140d2826b016e09922acc14b10921562252c555094908260b58c8b0d46) (q (ReplayFast.packedGroup 6 0xa7c50e481b90360e941ee81a90bcd206e2aa8adf15ae12041a7809b13e60edc1d882db12ca223448d898b029e120e14f8958823b2b6456a809915be138456b811d06d60d3c4f4411d88f213ec24089c30906105c1ff811d08e9120e1a789f3105a04741ff409584260252240c8211035047624184811316047240dc88d0ca627a442f85d11035251e4118ade9207068c507472f921e18a4186830f0e5d0db6222829f06d922de44c84ca90332b5c568860d13aa2b7c32a88010c6e13ac34084c502ca12dc23d463395aa28d4100863290271b5c271447586d611d23cdc5af0bf51ab64f686ac8e8b2a7c222471390da27b43e241939ac6064a35ac22103751aae2e880d283db2084385862b03da1a32055c9ed0ba202ac2ee8819058d02ae41089ed0ba202aa316c5cf0c591a4e31384ca8c230b6c43688d28a6f0a7c0294475882e20b2222c60b14890db638989c308e9030e21780cd0f9902fe106866f073102660618ae30132223427e8ae11386215c56a8ad7153e2b644aa844506d619541b680bf061a0c3c2f3444595aa270c4468955069e27a2012c65300490db654f888d1386215c332860b0d5614bc44380e501b6039c32989e90d26159c3e089ba85c30a7c170860e817f067426580bf0ef21384372829e85c3171c15040d19d32035a061cae30132141427e8ae115aa11e40688ad715b22b4431c8a9f0a5a22344e18857018620043f882e081870674568863915b60d9c141820f07d6098c26582770c22030a19bc2ff13890346568888d138628f2061ca9f0ef213a427086e50d6902fe0ce84cb138a111204cc9c315c611e456a80d115b214dc5708ad7153e240c1b6833715c6034456c8903169a02641b084130f36030c23f85e681332b8c56b853715c22b540688ad912062a7c4e18857130a187c339866506d6020c3a283dd0352068405f8143042a026219bc88d14a6204c45b8ae10a5a2a7c4e1885715962784302802f071e251c2e48336916f14bc410885f13d2174447f80d30c1e26ec4ef86d70d4e1f1c3ef8438902714b4161861f0cca18ac0a588b71026243a297c55506c20fdc20b811f105a191c29749df904227a44ef452f871614ba4cdc02f0cbd073641081cc86db2b6c0d2836c92072b8c56c80d113862b544468955075a27a2409c29f1336053a3a2ca9f1386215c40987450da20baa3a2c3a50cee1de448143ef8eda38da06cc0d907dd14de56c80d113862b8c23c8ad509f6223456b8a9f0a6e2554508836b0caa2aac55683f706d6105c08f882d0c8e0e2c3a24aad8ca6208442f85d113d226ec47c88ff01a602ac55a8ab3029e1f1c5634aab938622344aa836b0caa2a7c23c8665023a1b5c32988210ba227a448789bb0d4e1f1c21c4a1195aa2b8c4e180d115b222344aa834f13d10476446829f13d204724f5c24d0fae01f610a807c92b31724478495595b60694135825f06da2b4a29bcad7153e2b8c27d888d15b203444e1885708f22b544f085370d561b0c2ee85d1121e18c440cc8670c551d1e306880101e514de56d81a504d6097c1b6865711cd09d613a8536823b13ec3a383150b9204740a74813874a19dc3bc84e90dca19ba355c97b0d551b0e14f86c30b921c4a34bc0f7029d11d62e4834881fb010c07e40d193862b8c23c8ad101a2191423a8ad7153e284c3bb8a4b0c1a200456184c5031a0d842da8ad914761a5c5688645100211e427d8785111a0b8234bcae10d2e2b843bb8aab066e00bc2fd46978aaa1a5c09081290cbe00bc04e888d12711a5e17386548cbf17ec40c814a8a8f08bc556447595a2270c4468a3c888b1de446b433795c20a1c4aa89590a8d04e61a38a19155d03465718ad108f22b5456d81a515d6223456b8a9f0eee18340688ad115ae284c1b08adb15b2083c1df40d181a22d34186830f07d6065431c825d0d2e09dc0fa80fb01ca2842068cae115a22b5c3bb8ae3111a2b5456d89c310ae04e456a80d115b104e656886390c1a2a7c0d287bf09961dbc3bc844511ae1b94337813901ca036c32f8327102627ac19b84e309fe1e3423a85fa9423217c2e88a11053d20b62aa882c95a7195c5694aeb95a22baa576c14b0bf61b441f04aeb9386223451ec63914792ba60d1886095cf195c569c9e9136d2b2e43689e105862b2a567c7df0add151e3708546959b084c14c4acb920e052a564c215053108ee07b8286844b089411d43fd849a0ff2556c0d715592b1e36b89d9854610e2120c24113b12b16053814e8ed309cc2d447678ece1da45784ac395a227542d7818c9583122c2b64a3b95ae1e044008a3a957f04dc63b8abd900208d255dc10f083d2ae671b8ab79c9a2862486c36b12192a6614683be94372a64738418395ae1e040c1490d8aa215b22b4ca77143624342b486db133d2a861ad816d076d294e1618a52953b27841a74a538be220d2514ce8b1d3908b6116848914ed28560aa8834930b270c4a8890b96f6149a120cd6315b209044c2890a8f671ecc214482b9e1220ac78545819a4a28a469345198dae14620bbc21702ed06ee2c081ba836b06d40dd45838b02160a181c1b50b0508ce1818232844b0c0c112458b942a162a528ca151ced286650a8e7483e307c450c40bb81762862110cd9d0441285e6988a168abf157c56c49d193a22b4213fc77904fd293655b8ae48e2b) (ReplayFast.packedGroup 6 0x2b92222c44515b924364868ae48e8b1d1456e49db818a2b4a19bc33715c5124e540849286cb276c56e433f95ca0cfc2b6422384462b6a03fc36500fd0f761b783dc923b2a4c56e464f8616193a2eec91d0bb928d651a88a4802f006c00b81fe969b008400e81fe80b3016424a43b9854a0ee24c2c98515b92d2e571830f061a0fa42f348db91b62b6a2a3ce8914ee151a505c0a114152cd65718377166a14522f0c5e115a92d260d18612967b201c59e45479dca151a5a3cad712c62cb42754b4595a2201c050452995b61ffc32a85288abf08442af856c96872c544b3838c93df27bc53a4b2f8ba20b922a3ce7d0baa1f0c2a3449d8fa20dda24ccae1093a2cbc24c478d8f1e1e3407d4b41833a2b52254c65313d2021a111c4a91732088a29eca6f15aa2b8c3138b308537200429e829b0b6a181c2f941ad85ae06b259ecad50dfe226a0d7cae3035e00c259dcae309be17ba03fc07f00f9150e572836b0a8504a6090812911d92cde44c8a3c96673c44780883d10fe0d4c74e444b88962b5a539c015001e09342aa83b0875329cc1d44b318ef2132a596c1a3141d2cae56d863712892ca653f84c111492c9e0d2870f15b522f645e84ca952322345484a759a262b5467f84c114e92c96263839c904b21344124b238cfe2b52340cad113961a024b6ca8312d92bbe16d886d07690ede4f989e1076d0b364f082cc806b2b4401a812f0b5111b6263846c8ed32b4405a804315de1ef43b44b2193ba26ca21fcadb0c5610fa149c4590525155e13b87ff1002155c56a4b1f911a247a58ec17d04512c6e568860d138e0a6a1acc35905ae15ca58cc55d07792c5e09b83751a3629fc0fb4b1595c20b5c41c43ff85ae0ffa582cf1104862c123bfcae3033a13843bf4b1395aa1bfc0e94b118b7229bc3914b0f8f061362409c70f06ed03d656f8ad701ea204a586c08300fe1f32585c2a30acd175e25885d68b3338ac3b68598911323fc4444b0983ee08820e5c1cb15a92c1e57184fd09a1168e70b85a2960b091419d8224960721ac2a8856a8c3f2b74491861e8bf321a42fc41ff83fe130456a4b01876e27cc4754aff90da27b4475447188e22b7a2a0cad113aa16e42a047ad911a1eb257ec1b1099924f6175893c95f7270c175857095f32b84239855308ba14aa54ecad90a9e1cba511c919144526ae48c8a9c91830d1c2c6451b802200544d5450d833a177c0f2446d8c9e050a225c60508950ff63ff86d90a19015657280550a0a2b5c56c818f0aaa0ff418583050bce0dc4126896702ea084c268851b10c209bc236877911810ff657285050f920ddc0d783fc8407080c05f4af7923227945314a9392322a4c4bc89da95d722644e183ac906f1de428a4471953e11c234acad70da6143407b856e8d1f1834225405580aa2b92238cadf14de2302235c695170a1a3a1bfcae102f620da02ac37f08d62b64185805508e206bc12685e688e3179c1d2824d08e22baa235cad715be2a7c53788c1031e2b621bfc50515ae0aec57b8af90a2a11ac1bf81b3035e093457d481b8362206c2fb4afb941e2b6257ccadf0dbe2a7c36c88be95ef063c56c423b8ade1434051823a8987279432984c295eb05bc1bf4af395a2183416248858f022212485c349050e242a575c21302b5259e0d98966958f3c64121487390e63c22561c65b0cb2197a55fcadf0daa2924289467185d619c255ccae10aa21e9a101cbaf1246060417582028a8b06742a24aad953e2bb226ec39506fa1372555c6d509c5298e4e182eb136d29166ab885914a90a262748288946b11342608a7e857f155415f46df94e61452363c6df0d8d28460b78376935714143e4837712cf06bc0a1495984722ae22ccce371cfa1662320cad10c822b0a420cad113aa210223cc47915c525565d68966928f39342c5491b826e0bbc63b45999c2e122470f8e4d0b161662467c857119d216e4d589a90445210650f81808b4738ac24485a290372e24277481985fe290a3b8c2870ee211623d7c63d12891dfe18684ca8e07174442d42799c3e298a100cad5146a0804024c049038908ce17f88de83f708cc0fd41619096170a055cad501322b7c27080ab0bde22640ce827915a2275456c81970e062b7c2708ad113aa17bc44c8a3d15be065c2708ad70bde0c3c323828d02c22062381cadb06ce1dfc51e427995aa02ac04c8adf09c217bc0f0870303be2b640cb87af0c8e09e42ec47af869e27a2381c19d15b621143818219042e195c4f486488e8f166c73885951d1621021b6cabf15b5047610a8213110502ae08e8ad501562b6c0d289c301322b7c27084cb11322b644aa8ad1007d04760558adb0ff62b62055c0ab15aa026408e8adf09c22a741f4894b099502ae56a8099023a02ac1b68adf09c211e43a38b4d0c52243a3a3cae10d590db604c8adf08f22b5c08e8ad9120602ac57089c3111a2a744f0886d0f5e208c1a440ab89f611e44468ad715b20db403c80aa8e5f08442b6436d89f62a744468ad7120611e44a3836c823b047456c8ad501321d1c56f84e108f21cba3a3c34f13d10406080814c8a5f1d1c56b411d95b20474481836b069e27a208ec09915aa047456c852f06d60d3c4f4452f95be138423c881b15be138429783a507ba06a42f3452f95c2155456f84e115ae11e4240888d103211d4308852f1316))) (q (ReplayFast.packedGroup 6 0xa7c2f1874e978b0d841984bc395ba06045094bc183020262523cadf10a6291c27f48d195b2358c1078d4d1b1a2912444c88911fe16d446847298e7e1ca46898d2710b10aa6154829a96d32da456d4409923210225dfc5e515b1216668d8a7e843b2b646b1821d10b12c8e56b87c505862a0c434814b10ba29660578a58951306041a74a5d8d762da46c6421f843e358c42ccd7710b12966151818489ff13fc56f49f1842a2b624ebc1f714aa2b641078d8c926b0bf428f480f901e2b6a497c4790db90e665a5811e81ff2b741cc89d701fd18461b5861087770eec1da89f30c4a2b6245fc6ff16450cd656881c9066921f645f8ade840f0dfc24c819102fa21f20b6c5d113e22a24163404989c2081c024414782da0a941398147125d18ce56a83cd04e618ca43ec47910f9239e56d882107451e8657285e504d91e2656e891907311bc66b78d848a47296452e8af0834f31dc09b83751a26346c5948ad11b0207dc378898f01da069a12ccae115b609641af8ad887ab38ac24483d487d72b941ad87a086bf2b941078baa84b32b9456d825915ca0dac3fd8ad884b309641078ad884b32b744e18ae1111a2b94291835f15cd095e32b891911cd094e5688add0f1219b405540c784ae031c3898ad8849f019c56b880112c6180436b84ea818f22341f58adf04b2095c129824f018e2b621dcc357077104e670b82390271031e43081a306e62d54063861306ca24d456e4675938e183433a4bbd91320be43e2495d92ba2b8a201c40315c5151e7348e7d1c2e122470f8e4d1c6628642a34bb183922ec209ccee51c56122471b85890271257617c895c8807141417c840291c32b642aa88e09777148c5724baf95ca148c4928bae97730ce419e83b2976f0cfc56e49e795ba2b5c56889e7054d2ed65728551067d2d5657287fb16aa0cfa2f0c1650bc1281619f856d15ba24941a7471384da2b920f6c5c71409079e4f288210e261c0c2e88897112a18740f681e7029519c640089cb0dfe1b642dc82c516220374300874310a619c25d8c80101f52ebe5718abd07392eb64e588dc97372e6c56a409f813e23d22a7cad90a9e2b44062825715ca26ac56e8555067d2eae5728553067d2a6654c8ae48a9f153c12b8ae50aaa0cfa2a7c3eb15be2b5c56e8a9f1426215c4aa45018a02153a59ecb3d15a92d860a582eb16c12ea6429814e971f1b54588454f8a9e07e227fc4ff171e144a5d2c6d90e4526ce4e589b2832735340c94ba38ef217fa5cbc61d0d3d04e672681388c97358c32549df931e03b224bc98f092e1b6a292c5d113bd0fae5cb83eb0a492e864258962972f095c5cb8ab115b903ee30380fa973f11e42684b9d95aa188c3ddca6f0db21eea5cbcb970a4a226412b8657138626c41b98ad8972f149444c82570fce21845588ad703462b744e18b9704ae0dcc56c4b9793b60a9a558cab115c922ce45988b10a151dee26f877a8a4b2e5c56e825715ca0d6c292464d8c021932176c88d05d92e5e5cb876f15aa2bcc56b4b9b8b72142a442c88515ad22064408ae2972f095c0628a01124a15b4572855515b12e5616d8498972711e459a4b9185f2237a5c6ca6f09c52e2e56a87ff05a92b1656b87ff0895243e4878ac4970f027404d8b859042194c3814b83829612c4316431f9a4e34946bb8d790e121edc18f46dd966a1b741bb48d1973a23425c0c2db097d1a4606986910152053a5bfc6d916a5129656c8175094915a67198a770ad23902001c70900052df644c82ff0ded2c16780859d160907662ae81d893670bac4d94b7b841a0e644c4814e87bf2b8427d83de96f30d6c15283bc8a4715442914b77950628fa5bac65313d2034a217c5d1085d1506568866d101a18345bf854096e72b8c26f8514829b2b542dc82d480071b6c56c8003131e05325b8c06705d618823b0c5c50ec209ea5b6cae3098e199a5b5cae3098e0dda5b4c20f15b115660a588670ab12d9e10883be96cb1de423c84d096c71de41d24b61909220925afc5d10e551e762a8835b0f3909a61348aa896bb0c3c0114b5b834615aa4f7c4e904fa27ba46acb9d11a92cce2708b06940b23fc150490582862812388c8ff0e2116564e188ce88930d84596423195c60c1c47740ff8a42112404180fe835707d4118419f95b6067c0d5428980aa0a2456a45939ce23a2c2c984570b362ccc2ca456994ee15a44828e3e8e0f05741a98e988c431c1c3104b5985b210841de4b5784fa2cea4f3ca3b03011fde3228ab513ce1fda5a9cad50c46142a3e4cae306161f225a8cae309fa13425a7cae30806015456a4a0b929a0e32153cadd15a219144e388010c1a282c26241e78ba22a0c15341e5851e018c0f241cb8c0203ea0b1cad502c6079c0e54b3995c20b642d34b178426085426349ef833a1dea3dac13713dd05ae3da816b15a92bf62dc88070ce911ae07280db08d52be64f9833d058d07c60f88d25017606246808cff1672349a149c29315b9080e1018adc95db2be4572490b92162b72575caed15bd1fbe3f78b168d2b1a5456a448380ea120a15fc2bf15c91ebe3d78ada95a72b941b0856c8bf327f42fc482593fa2092566cafd15c5146e28d8ae2957b0c1c57547ad92321eb2316c70d0c59151655e8ada88071514571428985f20a2213ac40304e92b265648ae48dcb1b9456f4a93959a) (q (ReplayFast.packedGroup 6 0x23a435a41c38c6e2b9440085e915c60bfc08f81c309be2b9446c826d15b1070e31b85b9023e2b9457182ff1396200456f84710db22b741b0869b15c6047c17f8adf0db216e440086070c02070c2fd87bf0d811a6e57e869b038620044fe87bf0d822d1c56c45e995c21bfc2f4890c924f06940d88a7491b3095426541c395be291c37f87431749044e56f8a6f0db2070c2dc88010226236455f8825053d236644888d8904b181c50643fb9122249c412437995ca2064571411f8c8a2b9408f8d8d06f202ec0c48b411a010de64748ac4823f20045a088a51322133c087870b0f06322c57189e9136624f41fd837905fe047a5a0c6ff132122be45782a0966f2b543ff8b7e886315f42184ac5836a2b1435d425f84d6097a582c6bb036910c621881b4958b35742034aa7821e0dd2540cd5d1ab21232474c00b1aba15f2335c055168116b65688ad7101a183433585ad09d5176e4748ad482072b442ed8102899b13a42664a7985c62bc453c88f494871bfc387867715a9239654188e50976053a2b0cad715aa1ffc369856f01ee1582482c29f11aa178a1fbc62712090e661fb839894731d644104a3784fa17ba4f8c2e3070623d24efc2bb0155275e56d862b0a8910ae44c82ff136d081654f842a803f27941d6401d95a2007c00e812f0409263e20681650ef211ea4c3ce7d0f8525b632988e692773b9441e81fd02ba3a94224491b809e013428548d9939616e446c44ef89de2e2426b491194722b92358c99f0d6224444ef49178b962084345409f813e23aa3b9c88d0d85037656885b901b912ae6928d27002e1dcc2554915941e2b62469cae506d615aa43acad70aca13ac40182a290d721ac572449d893a2b8a41cc015001a1e8241bc9631589141e57181b907390b4e57082d30a0d183e14f82a11506172430747f795c606745a841fd9dca3bac0fe435593d20d523dac2db10d220e23d1cad10c0e0b123c9cad10c8a06321fac79307e91c26108854515ad185656f86d10c2909262828055035e092456e46c195aa01ac0338a6f0b622d4a130c2770ffe098230bc0811229174e74889871d2510de56b880d086d161e41e8b048b0b208455a8aa715021e8a2c0cadd0b0202aa0fcc29103f1160615d83e48ae7224c48b425f834a097a266c6270999142668984c110b110c620386ba824f049c21844978ffe20043608ad480731e5401c8a3715a1109e5a58a428683174c1a082c6868717941df421d85fe2cda0a2c1a310c105063da84528123031c4f4400f802a003c133407795be20dc59a814110f9018e39d85e480bf21b45418906807716142c3886f1c6d009e2a8809080332b5c5718019004e322c08788a513ae2da441084271a022b644688911131e1c24076805f02d631dc31b89e900ed00660138c8b021e22944eb84271a022b5400c801b002e051401d816b083e31dc689819d043a084456c88d1041e08546bb8d791222151443a87b70e7e2a4202fcad9092e2342013c50915b2017c63b8137043a2b544f88ad115c611b439d84c7004e2b8421082d10b02344c03185050686223448085728b0322942c089d68ae721b44b6450980be31dc09b88a5004e2b845418ad711a235dc6bc89110f6e2a4224ac5d115061c2c31589e910d2268c475405f804e2b8456a821115b2083c10a821315ae2b6c4698ad9041e2b6c56b8213042a009c5708ad5042215143878ae3092a2c5c5b585051a26160402f87f7028512562e8821115b2083c56d8ad70a8a2cac4f48ab5156615cc434862b0c02185c24a888d0546142230bc9e90ba22a0c108820f15b62b5c31b88210a8a21a4431862b0c02125435381c90d32185c54848d393ae22945e3813706da31d457188d30fee11b2469c20f15b62b5c1088b2b13d215cc434862b0c022ad455984950546223442e450d8a1a2b8a43acae30a0a2daa3fbc0010e761934315473b8842026c1688a728b032b5c6808ad5114a107c468831f007515ce2e88a83058d143613e850c892b083c56b8adb042220042b381a3007e283a164c67515b90186164893b00c215ca013cad9041e2b6c56b80271a022b54108870f06da22944eb88d1063e00ec20f8d13033a2b8a115c137083d016e1158526804f2b5c56a849511de125402d813718ee2b641078adb100218dc0138d0103122b5410889e9111a1c44571837710ba13f447c8d130db6281c68d88d1156a2acc53f84cb054616042708607030a2b7a286cadb026e31dc46f8544892b016c56c8027026e31dc1078adb100212544f488990aa608444e58ae30c8e246c51e87f7156621ac5ad885d0546159c21c86070c1a0a7c56e86d712ca2b7a24acb1715c50a3e57184e916a1016e6808ad5114a275c02d8d13083e00ec56b831f11a108ae15d8874843f0bf41808bbe80b7016c56c421d801a00545df421b86d6234a02dcae3041e363452a88a51a9a355c10f8ad7051e05ec2a9802711a208ac6bc89110f6e016c58b8a9080b70e1c56a40598c8a2512013cd0115aa2b64107855315ae35346c68a55004e2b642a98ad9041e363452a8d4d15ae084c10a847904222f1c1b6873b11a2355c6bb8d79122208745b587b715060a7c5c08494804f22944eb88d11aae35dc18f8709043a086c01d841f1a262b8c1c384791506016c02c850d004e17925e3cd0103122294394836c8bc7) (ReplayFast.packedGroup 6 0x13ac3ff8adb041e2b62285c50b15c5146e57182fd060221ac1a18ad88a1713a434942498bae052a120c9e91265031e3298524808f031c6c682491a26002c28580471a02062468d824114fe0c7c6b1857f036a1aec3788d4d0175090606382491a2636342868d4d086103161618bc2808f0924689800b018e36340238249018e2b6437f87ff15ca031457182f91a26142c4778ae10a12192c1ba8c8b18ee15cc1d488210ec2193c1cc878312c6146c2dc87ff1396193403c82408c9b1bfc1cc85730db229bc2fd884d0be628840a2451b95be19dc0d08574808f1434023450b9b1a2b5467f84c10312216430b424995b22b8c57280c508062b5467f864d021e322c022824905f214145a78add16762b7c53786d90ffe146c03f8143165a0b4c508887d1186142a087c10f14fe285c4668aba8c9b03142018cff0312031c6c684f11a9a10c2325caa71a36285c2848d01157515ee56e8857153e255450944318af610c230bc45309e2011e2be8407160900e60238038828f051c5684171954e05c2308ce4f143117e67278a508b17393c2c545f59c9a294201dc76d007517a63b68e38847308e401d45c7847238e2110cd83044115666c18a5483e307c46ad450d83e23572005c1f1001502ee05d8d5a89e302ec6ae44538176002a0b5c16b08a511360b58d58826f04dc2264375826e0dd2087c10f089913363388ad085370a6c56841938fde064a261c4cd15c50d0e1a18ae48963155430844a596ae2b8a153c2a715ad120e5bd8adc884f268c2ac441f90122b6a1facb2515c5035606a8ae687c71a3c56b4205840a2b721d4c96d15b50e661078708849f01bc127426d84da2b921abc35707310de654d84f086db01a45b8434180e6120a164cae50aaa08541b8841c850711e41a0426587ea2b4212ac0cf16b907de23c8af883af222c2fc411f911e18b2089c0750c2d031606380c51712223408f811315c2211c1bc41138226031c6c681d703ee02ec0f881891a260cdc67f41f791d235740da84070d75075e0628b890226031c6c68d4d1aae075c05d81f683af23a46ae81b5091a1aea08fc113018e36346808189017623a46ae81b5080e1aea089c0c7018a2b941328b89156a2acc44683e3018a09945c480c715ca0db43ff80c504ca2b8c5c480c7022603145718ae5018e2e241418045033a0a3c5708ad9023e2b64571804500fe271417e827d0bca129208fcadd08e204741d4411399fe28d409b81d718ee21ac2dc841f0b7226544358ae315ca2e2414187ff023e044c0b7881b15b219f412a82c8883f2b8427e81af006205bc56c8701159228da1b6c5090dfe0dd456c813703ae0db463b886b132a08440898a3e87c7229409b81d718ee21ac4cb857310020f8c4528ad915922a4c5b3850c87c72b8438b896313ae2b64491855515ba0c845918ade8753065c2ba411f95ca2e24141888d13d2047c09b81d718ee21ac4ca8ad904aa2b74238811d06e509564f4888d12ca2b7c36c8a6f165a21f412a88ae82271ce44f482110f02258c56c8a8902362b741f1811286f327a43ff896d0e2e258a141c88d191627a4087811e84cb031c0628ad904ca0a0c3c187810fc612c44d0811e8507099445287ff12d90996572810f084e322a12ac5b90e7220042e3867b15fa19d4303860115ba259456f8a6f0bf617fa0fbc18906ea34040eb886b104219745b38ad8823f0dd457188a5146a1424410884719fe0674404828f0e2e2b82063c11f13d2031a08fc255023e33fc0c480bb15aa07dc28488e9018a1f3c3f587db04ca31dc09b8a7515022c240dd426593d2174457182f9111a2c4c56a89cb0b721c0412086c9053e228c57088f710c6239212ac88d023e03143e781f716262b5467f81890a122b8c05d87eb0fb6099453a813718ee17444f489cb0b72090449b860f15c2069c12a81b9036e099a132c8e915022c240dd424180f620920fbcae315ca07dc59d85f506020bf40ca89e9140a155456c41f7823e031457181b115aa1f3c3f58adf0db229bc28588a9117607dc57182f90ccd07de0d3885e83af04dc63b89cb06a9034e069890e823f1ec40628ae3034a047c3f587ed15ca226417c81a70a4a25fc56c41a788f200c20ccc64d16c1047e572811f041e2b6208fc19904d609941418ad8818b069c0fb80c515ca2b6410781d70a7d031608f8c77026e0dd405d8cff146a35744748ad50ffe07dc0d382410fc21f9456c8d63080e1ad43c38379018a0bb21bcc8c9118e142a062cae303621e1c1418211018a17d417f88a71a9a2b7c174838d1142355c57088c31ad621f46c0878b1af1090656a88210ca618d2012c88d1386060401241f7823e31dc09b81f7114a1ffc37f82c083ef363408f8c77026e0dd405d88e91aba06d420386ba834f047c63b813706ea02ec6898d1b165223a46ae81a71b1a06d420386ba83af27a406341a7823e31dc09b83750176344c68d8b291aba23a46a68d57080e1ad456c81f714ea069c572897f15c5069e64581a71ac635aa08fc11f1396191417641c39092130a08fcae515c6070c08f88190481047e0e18ae3023e2b54135804d081e13a417f81d71599090668081890176322c08788a51aba23a4689841f15aa358c20386b5048235ac6a68d5683872b8c17f811f06f2322c08783750176070c1d482e90bde249c2848a810c96))))) (q (q (q (ReplayFast.packedGroup 6 0x9342f38ad8829b019c4d1842c826728b40588adb14622b8c0f181510286019c4fe8ad7112602bc59a8305085902c64fe89ff01621e5c0048ae3146228b45d9813315ca002405680bd15b2083c1af88610346184a099c5fb02a2078c099815115ca2b8c44c8377036e2b641078574826704cc572855115c60dc4435835b06de093456e81950fa22ba4295803109a21de423783650c26215c5318579095e2424341868702ee102a099c7fb15b102c657180b1061e0c343d08ad8815f2b5453780ae816328c45728009035602c459a848b091e2cd404e861d06d607dc1d840b1826607e42458ad5001206ac05680b115ca0dac0a6413395b604cc56c41f995aa2b941b58ae50dbe145400481ab015a02c40a9855111a6053456b81a308de2b6c36c81f901bd06ae5718ae5001202745188a2d0bf606ac27d848b091e2a8c48389f306d60ec20d5cb35035507e615d887c835706ac56d8ad715aa1b642fd87ff0d81078e27d89e9120d06ae0998ad8829b15ac56b81a30db220ca09ac63d100e111a099cae5041e09b2078c3fd15a903862598742811313c4203405d95b61c34242400981122b8c5728a3313fe28b44fe879700121544070800913fa27fc02e879713d22264078886b138626da078c89915ca28c400489fd13fe1e5c4f48ae3145a2eec1088ad7037a17ec2e688eb162e2b62070cb350dba14541bb8ad50ef203845dd856b04222b5c0d1846f037a1b642fd887d02a20aec2f585e715b103861b783710fa2259c5358ada80132b7407080091709038656d835f15b10176099805d15ba02245718ae5146628b456b8a9f15b203c456c8ae301c103c636e851506ee29ac0d9894d141e0d0c23780f082672b6c572836b0ff62b62078c077057617aa02ec08915c62b941b08ad90532191c59a8ad515c628cc56b8ae506c22b6436c8965165a022451686dd06ee1b7c53581b3068621f415d805c81c30c3c1868ae50bca1c4a065c80d029900265728551019617ec070800915b62b941078ad881c30cfc30f8ad681bf017424e40cb95ca002456d80891766225c065820f15b1032e0a88ae50aa22b8c56d856d067e2184133886b15ba068c0db84d1006220443bc846f0b2a0d9430985af12121cb45684009819600245da8add15ca2b8c5dd83710aa214ac0078089146628b42378ad709a200bc387896701be17ea065c009176a2b8c5dd886b01962b942a8852b0346184c1b280e115ba215c48689fd13fe20d40f18a0513260dc4007888d01122ecc0788ad50c4e13443bc868908761b9456b40f195ba215c5378aab0405032e0048089146628b45da803101962b7438780df0bf600bc56b40e7884607e206fcae50aa205442e7826708c21d42065cae315ca003c5dd803106e2259a059c0df01ce2582057c5b1166d00d64f989e1004d007642b89c311ad002610889fd13fe20d45728a31145e28b456c855315ae026c057802f15ba0d6c00489e11252136434f89730106038456883c7080a2d641cf831d0742068c15d8357111a2374060831511621b92004cae504222b6410780af15ae00bc56e800903560d6c3fc8e2b0f3a39f41a98e691a9a3634109821513fa27fc41a8f1915c63d0c244801d145a28c45178ad915ca2b5c0178add06b61fe4446879d15c62ecc55a8ab3141e2cb429989e906b62b5c47a82a3019609dc40087fd0ffe125c56882e315aa02cc2a586270b5200d41e38133026a0fcc211882c8197032c56b401d899e1ebc13b87ff092e2b4463b801d15aa340400c80b306ea04dc0ff8627006a02ec53f84e109d2101c2188ee51c2e29742c48e1f07de0d1c7198ab70b1a29dc74489870baa035c117883d03fa05741ab8ea480132b941ad87f901362b5c2a989fd13fe20d45188a2f145a2ecc16b888d14e60d644f983c711ea23f40048ab515662cb4151854b13e21ff4065c185087217f436b860e801323d447d84cf0012200c3fe8a7905461f62057cad901362b9456b8213042a28c451685fb02a206ac12680af13fa026c572855315c628c45178a2d13c22b2c1ee842116b21c6c4b9891915ba0e1450740af8ff2098a04cc9e1125226ba044cae309f613f4248848b15ca28c45198a2d176602bc0658ac1067e14ac56e81a310ae2494486800f06e222344e1861312a20d0410680990e9e02242fd861f15ad0266245833f15ca2b0456e892515c613ec29e8a0914de026415e824706260c440a885fb0c3e2b5a044c5cf02a20c2404485b10eae2b5407883f71211032e57184fb0d5a032c56d8ae309f6123c2458ae5146228b44468ad9042a2e1c1098ad704c617ec30f83b313e61f120fbc5d103ed098e0a8890713e61f5a065cae5041e2b62060c9e10ee502be4f48ae314622ef451880af15c613ec4ff8a2d13fa241c2fd8153018220d446f8b8515ae00bc5878add010617f43be85570a16223406541ab8bca2b62065c1d30c1d03065718a2d146213ec24580af120e17ec0a9849115ca2ecc56d87b115aa146c1ad836f15ba1f44598888115b62b5c36c8a9f0c0a138c42a80cb0896030447083270e0619e40d581f511da098c2cb82770f65112e56b86b30896195c546451b95b61fec56c44eb8c7e180a065c20f15b102be28d8ae3091613ec5728a3113fe28b4483886b0bf606045608b5b02a6032c0578add15ae1df42858ad50db2) (q (ReplayFast.packedGroup 6 0x20bc1dd809d05b6266a098ce69156e04c45648a9307e904c678c849f1d4a0c1c1bb400595a22b94322894515b215543c18781042220041758843083a068c0b08ad10c8a25141088ae315ca2b642aa87810f060bac421841d0346272c56a819d10020abc0498adf04ca0b042b986810c3618ac2fd85f3109a14445d181310f1e072415b80050b7a1a12132cadf0f062b443c6829b04ca1e6c288416195ba18343f8884102c1180e56f8ad115ba284c3068557108117fe4358a12873f2b4431b8079073d175673e85d48bf311bc2b545d58baa07e474445f59cfa16442c68e8906a6399c22841f98bea07e42fc448786d2174c24345fd90e60c74578440580760f141a384048bd70b8c49c45699ac638ac73e841314ce387c2b48e330bf23a242ea45e1810e196c54445379aee35e408987b70a6d177e51d8bc289530a7c4cc814e890f1d9c24343c59c560fbc254409381260f1441745d995de2c022ebc2a111e227cc54341139af2044c6bb44a989122ada24fcee51cfa0d4c55743798032058c3198e1f093d01b6544834f0be201b4581846f094d09e654f8a890952270c00e88570c761b4455a874910e904e678c8f43064204e20fece1704f105764e4837880833d0c56e898702ba08dc0fe80408b9b18642fe8b0e83fb0fac0fe45bf89e2101c52e45af9e123c2c43987b914be1a922d4c34708a2163c22b87468b4f21fc7a186bc85a70b4c2f245a1872a2f02076cb4d01d9165e63b822b15a2299c358459380aa2b543358676851319ac42b8a9f16c61b9433589c310ae0dcc144888d16c602fa00fc919003d026632c80988b0f1de45a84549853e15222bfc91915510c1656a8cff0e420c122acc0190b31155e56f89ff0c2907a60b7819d03d1153e046814e8357346c0d544839002120a2a5ca4713a2181c2ff439f80f60e7a206ca690819150e23c850511e914fe107854f0a7d0aa65598ab5139619141544525900221dc241c6230905148603f846c8a3721ac4b244139ac6104a289cb3b094a0bf418083710bcd13b659d888d05fa0c0424585e689b32b543998804844329b4110423d94ce08f2134ca3b0a5e09a20c6c8cb031912ce18383b8843f25a410f8e16894f2b7c42b8aac8443358c6b584a704410d361f7834c88a3387c259441394da104a09fca6d08a1023e09f8af0811b023c04644cf8aa215aa259c5e9057912be2fd884d0a25129e6a68a66892f2b74734859283d307a456a446395c6118a0f4c6d903d112462f28574891f2b8c3ad448b90d626dc1b58ae489071b6458844618f92179a22fcae50aa215aa046c08d050106be57084a702e6154c0c840f38c0a03ca0bfcad7153e06140bf81af0ac9116e41087f4826b01a40358134889b2cac4108c770b7e340409b42479a26322c5688c750d461fcc123443b95ae06e40b7835115ca2b7c0dc8adb035205440b78ab3156a2e24226843b15c9113656d8ad710422b744e18adb15aa1ffc0ad865d083e2b6410888911242212c2aa871310c2261413789b709da04b4225c78f0567176c15984830635111e3c787910b8510ee56f8ad906b625921a6cab7069a1842216ca7b0eb1104e6b581cc880b3a242c78e9d08ae21fc2c343fd92320d221fbc92114810fce16d8314879f27cc20b834e8793128473e8e8486a32b6c329848483432b8c0d0867682c72b54270816282072b441a881070206013c46743b995c6141459a43a38a72283a1d0cb8d15bd056e56a87ff1625003600685e502b50e7e5d88ad0807b037401e4393860206cc3bd435d924a15b21acc35d0de905be0b78b2715a9034e2e880d30fe9005600a8ada848f29b46938d251916116c123431d9e12297c7854313928e07e42c54311826e1424680430985b215742108942860b2aec53342cb81362d62164cd130c950af655b861103f321bc71940918122083c5724091812219fc3288ad481232b5c4c08add15ca194c45f83730aaa09bc04880df0ff60dbc1b887d106660af456b81f913022b741b987830f021f9c57d42bd857a270c33f83a515aa1de43ff80550c6a1d8438a8695156a2acc0a788510dde04944c2848311322244302898306360e4c0a586e314710af617c888084bb09dc3ff825c84c707d4410825a83f32b942aa854282ef272c2d040df81be2b6c3298ae105b205dc27d8b3915ca07e41858b170ae907e656d8821166a1b2456a8ad708ba1974108886081bf2b8427d82d902ee2ce40fc845d08be13ec57282c901bd082e107898081bf131c06f41f995c20b6427d8515060a0c2c10581f8848f29b43d4844c840711642a541f98b4e15d20fbc86b177507a656a8a6f1735078e57185d9071904de09b8a7f142e233411541cd9a9a15646b18a66835f09dc2f041ab94fe15dc087401b8826006c16583b8832b299c2bb816a82ef2b8427d8498826729bc37940b18bbe0f241e781e8815b2b7454f8520812f2b8c27e81ae802b201c1d140138aa20b6404b401192f21d9c3b8400980122b8c57280110bf602b405e8ad90aa2004c00a8b17176a2d2429540158022004c57184fb016227f44ff879715b6208459a8ad5083e2b5a009ca3113d222343e2401193d2004c0588adb00ce27f43158a2d13fe28c40a6801515ca28cc0588adb15c600440a881cd12ce04cc2f28ad882672ed45d78adc802704cc009815115ca) (ReplayFast.packedGroup 6 0x84c10a8b2d1a9a387c05d857d06060104571819d07e9010671583d5091227a42c483470b1a115c78c804110fe17544b486bb080e2f1c09b844d0ba221741638c77156a1ed440089d70c022c2a044cae500062b8c56a819d15b20dac41c8ac903c50216571819d1665011e57286471381011645588b109fd0016439831d0705000e56c8d0103122b8c56a819d010a000c56e80051a9a02ec0238ae102622b7c1a98e6907b23b9477b8f431b1a39f404481391d4a3c640228c8b021e101c6ab86bb080a069c6b18d6b127e044c240404595ca0d6c02289c505fa179a09ccad500060cda044cad50806000e09885d1010a00140018ad915ba0d4c73e8e691b1a385c680818908a6353405d857d06062b942aa835b15c23d0c4f4888d054223fc47c86db01122b8444689e9054223fc47c86db15ba0d4c73e8e69091238ac6c68e170312114c05d857d060616241a3858d06ae322c08784071aae1aec4b48d631ad624fc78c854681133a946b186f10d7604e2043cab302b9000e70b8ae3000a2b9456a808515ba2b8409885d106b639a468081891e86363456c8555010e358c6a68c8b0176043c21880891aae1aec6b58239068e055c752888d1e32127c2288019127e20845c38b7702262dd4417829f078225ac431800282af12cc57140b189ce09d2043c55506b620ec39d81eb0a0a0674290817503c902160988ae115c62b54002808509d2021c2e880b115be17c44f4865315aa013454f8857138622341a782ed0542248c55a8ab3117223fc45d88f9094e0a8c372814f030e182c3ef817e81632b54571808505fe2712043c08508062b52042c13115c2001456c81b3010a02c40d9888d13d204c456f8ae10be22b641ec8ee51dee34040c48b4b1d4a280449180870ba20a8447f88f90db6077a058cab3156a270c446865313d2122c572855515be215c54f8ae315aa067403b86550bde2cc416f850309ce00743728a7110fa0b84151816502ae182c0c282770f82073c2e88625016217620efc4891c56363470b845309e215f418185891e323d0c6b180890d7616646a68a44810f340409b82c3170631da042c1b302622b8456c8ad515be17c44e189e90ca622344dd8923010e2d2c2458ae50aaa215c54f8ae3033a283c2b685ef16620b7c1a286e510fa2bac17086d102a20534042860b0bca0b6c258851f08d60e5410241b395c62b9456c855502622b840b1c50515be215c54f8ae500ee2c5c19f8288826304c45728add06b6259456c413195c62b545728ad9032e144c5728ad90aaa358c5718ad5033a00140b184e115c234040c484531b1a39f470b81b31c56122445b80d7173e353473380bb0afa0c0c2c4834702622b8c5728ad915aa06744e08647091d04c67528a0113d23c64268886b06ba283c38884f70a06006429a85370c661bc42c686bb02620f1474441b38b262b8a098cae515aa06747a1856d0ad614d41bc40d795ca0d6c190407195063be2017cf1900810016017800515c22b942a880d700e22bcc1088bb680e301c457040d795c62b845728463012e06cc1268ad9162a0d0a038cae515a22bcc16287a3139616e44468add0c020d6c1f5845f15be068c482843701ee1492017cd8d000a00bc56f8ee500e2122463a837508a6340409b84f10afa2b845728ad515c606741478e17060638ac2c48ad11396161c322888d0d420e3478c8f431df2186c01f87b9177600642df859915b22d2c7524071831e2b62017cae315aa06740028b3315c10016572800515a200bc06b85d100e20b1206bc801101d00be56c813115e62b72002cad10c8a20040ef80d7000a077c56f82c315a236340f085d1005e18040f7402f9ac631d4680813715c62b646a68d571ad60dd404486bb170e155430b8ad5033a2a0c56886450ba23c645598ab515be38ac40089cb0912223415482b7014216242eb88bb11f2250401741e1800a2b443228801128a1e0c0f040d795ba271c58d860d0142035a0f7c9a315062e0c434852d132e23aa0f0c9bd0929077e63a8d01026e2b8c56a819d15a23d0c002864506ea20046c684e115b2022430b8555170e1aec0988add138e2c6c30680a103de2ad455980d91e3222343fb848f09a20d2c70b862d1dee2d2c0ef81e1018a08e475282291dce15620f7c645128a132432a413186b614e4507407195a218043038adf0c8a0cac537836d026217ec03887810e0a291c36386af090505861f1813512c504c656f86d915a21914537836d055212bc0a540d995b213b44f440d795a22b7430689cb15be180c10280e50be500be7728adf15a219142e88f4306b60d4c4468489139638ac4008e7d1c2e22244b489470b1a387c7198a770baa08bc56c8555005e151c3e180090b0e035c49d872f0a9500be56f888d15a2191440086410c1a17c42ab80d90fe2052c0c2802f054602741db82a081b32b44400860d14762104525400595a22b94571800500aa2b741ad8ad90aaa19142dc832115be0b0c2668403171500165688f4315ca2b8c2828c7506ea114c4008d8d15aa34040f7819d026e13c42be80050806174433b8e1715be0aa418182c30c060d6c56c80890aaa1aec0498239104215cc30d80d902622b545688ae5000a2004571819d0cee2b7c1548ad90c060d6c39d8460826308242098e1f0bd20c4c0988ad10c8a200430688411496))) (q (ReplayFast.packedGroup 6 0x258c31181ea84532b74572835b15ca2b640068adf15ba14e4507421f8aee2162099c1870449043e0878577026508262c686cf08ae169a0f7c18f1e2207bc11241df831e21fc0ef822483df090c0c341df8d7e061a0bfceeb03bd058e5718ae109fa05fc5728ae315c20c3418781ef02c60d0a0bfc17f0a2907e671584890b1107be57084fd15ca191c576417f95c62b8427e8ae508e605fc22e8a0e83d72b5434a8b6f0ac1079611b859c83c320f42ce41df907a3c0a0e7ce8b1d3d0706744859083673a2474f41a788a615f2005c00b0af9063e7a1844e83173d0c12241879e860cea0c2c82f0bb100464ba801082af055c56f40af978a2b92033c4cf15c9008603380ae8037008400d417f94162b8a09ac13515a105ee2778ada82eb248c27540e78ab6039a0b8c34d078904e616d8190801b0034571413382e229fa051c3470b1d02660c589628083385c020400d801a026425980030d5a2b64006809915c22d2c1c3400d95b202640018ad50ffe1b6436080a3153e177402a89ed001a17ec43681330492145c2e88a25058d00365728ae109fa0ac416d800315aa01544f685d1058e04e44a68a0b08c6003209ccae10272057414c40a395ba026456c80d90145058e4a68b0682bb191c49740a395ca057404c8add15aa1ffc36c86c114de2b6400184490ba221f4426885312c610e433080a311320c1c4f681ed02c60a82051c0a3125e1b742828aff13da21b45d388ec8147176c051869682bb026456c815d01b22b720aecadd01322b645728ae10f0a13f456a8a6f0db21ffc22484390cc2057457083610aa6191c2b6415d9422176c05180f7175205720b1c2b5115a0c8a0aecae109fa1b642248473102e0e820abc85514c2138a09ccad514de1ffc36c80a315c213f415882db153e11cc42b800316ce198434a823b02721e7c2a4400d953e2b8427e84730aa605ec53788571132191c187830d053a10640ab8361051a1d14006879f08d215e20abc29915c104e605186610d2a053a04ccae30006057404c8ae515b217440ce881f0cee0ee458b855502c502660ae809915b22b8427e819d00062b942018b33071a161c0ab889915ba11cc54f88571232270c31d80be8133194c446800313c205740ba809902722b9456c8ae109fa000c29f82b104460b6c3a5874d058d05d600189ab15ba22344f084891c562b8427e8ef902ba06740438ea5156a17445728f431e322ccc147838d1dca385c4108ad9175614fc1588d4d0422363432e82db1a02006418a82c70312387c39f8bc701760f5426b84310b7e087c0fc87fd0b12251c24b831d05c5040e13b810282c72b8c0b18bb682cb272c2f1401f9386007a0aecad50ffe1b64001815d02ca1bfc2ed873102fe2b543ff86d90d820b0c1fd896302e905fe37f8ae300aa2b7456c8ae106be0d420bac8350c6905965718ad50ffe1b64537800313c2223457286ff09b20e3c2ed8ae10e6a13f447582db05622b620aecae315aa1ffc36c86c114de000c5c486ff09b2176c3b287350e6205940bf82c307f6052c4b1841f02a62b642fb815d15c614140f2817516d905fe571805515ba055c56c416593c226ac446838f15ba0b34570841f06be2b620aec9e50d19055e5728ae117561f24169414d8da2159209cc62b0e7a1cfc16641318c8a26ac5d6851b15b9049e56889c70f2503ce2448e2b12d2251c77c8adf06323b9c7a18e1f07aa07e424b84a10b520fac73340d995ca0d841d1408981122192001cae500062b643fd835b01122b7204bc4df0ef20212036c86311f20702034c873063a07442d740479c2e38ac2448958800701a40238add00062b941ad8ad916ce1ffc1d4404780d22b645718ae50006011c036836f06e2025a036cae300da2b7c54f86d909fa1ffc5498ac916ce09f44f7856f0cc21bfc36f80a3024e00245a1404780062b8c56c8ae500d215443ff808916ce240c06c8ae500d22b640448ac908be2b645718ae500d2154427e8047162a0dfc4b3845d09a1036656f84710db229bc42b837f0cc218ec042409792ce118a036cae5072601b404b824c81130dac4928a0080db2a4c564806d068502164e18b1e80db09f40d6406995b20214044806d15c2000c5728add06b6155432980688113000c3ff83a8810b000c036847115c101b6572806d15b2155406b8add15c6194c4e180d880db194c572800315c201b42388add06b62b642aa87ff00d20ea2036cad915c2011e0018ae50aaa035c56e87390ffe223432989c313d2122c32a890300da2ad4559808515662ad45718ae50aaa035c56e89c3111a1ffc02389a90bde1c543bc84e1163e1b4c34a80f30ade188c57a82a310d2150a042ca0115121b34442856f12620a8c375406d9386194c44689e909161ce42948705004901a656f8a6f0db21ffc10887810f06107417581a310fa21344b186230c4216c439987228083387c1ea400395c6000c02084fd15c62b540ce803080832b8c57280031a0206242298ad51b1a39f470b8ad9010a2b7c77280891d4a223404380410112194c5718ad515ca000c446819d15b2021456f85870aa200742ca89c3014a2d440348ae315aa2b940018ad9010a15440b1818e80d327a4502848b141e084409889e9001201b44fc80691456289c0a64131962a0dfc2f2815104f1010656e8e6906a62ed41ad82110032) (q (ReplayFast.packedGroup 6 0x17d42ea805315ba39a4738819b047e00bc568807b04222b5c049802300a62b74572836b00f62b645688ad70036024c00180231c2e38ac2448c7506ea087c2df84f1034e101c2c1823912d2251c40082810032010401e82c30dae047c3228a071352075c5c18601168d00be752802e807f2b7c06b8add0a5e240c01f4053953e14ba004c009165a144201ec36b12d2387c2ea85f50e3e2cfc1088ef906623b94117859b0e3e3c640ef8b2d1e2214bc4da8e691ce2066a011cae500f6008c4468ad9041e014a011cae518ea0dd456b80930006087c27881a700362b4403d8e1700462b740678ae300462b5c049807b15ca2b641078ad10422191c01e8adf09c218a42a240cf9d4a2bcc00c811f091238ac203858314ba3c642c482d301e500f608f82d28047006c2448e2b18ea0dd456b80930006087c27881a71c2e01ec5728ad9041e36341818589080e29744b4894715a20d6c77c8ae1100208441f58adf1dca00f457083eb15be2b5c049807b15ca2b641078ad1100208441cf82350e1e2b8c3238b31004500f675289cb0c8a2234444803d00323c640ce8b2d00e61ee2029c09315a218dc00d8a8315a22b5c049880100f608441cf823501f6287402988690d3a072c315409380f62b6c572820f15b1015638e87e8804722340b2401b8046006c56b8ad515e62b9403d8adb041e2b62011cae500aa006c56b802315a2200430689d500f608440498ae30cee13840d48ad9162e179428a8645058a246426280a1096e02ac02b8a0e8127015400d8ad70046190456888010c1a275403d821115be19140508a9f04d1015602a8ad715a201ec1088ae3012619dc0b785448127008c56b8ad1100201ec108864515c62b9400d860d13aa02843208adf153e2b6458b8b3f11de27444f3818315c20d6c0c08777078e048441781750cbd015603d8ae5041e2b62011c07b15b62b641078ae480372b8c15e8adb003601540118ae515a22b542dc8ad710022b7403d89cb0f460aa437f8ad9162e084c526815108760ba41c882dc80ab006c15e8adb15be008e5688ad50b722b5c40089cb056e0aa45ce401b95ca2b7403d8ad9042a006c4b283630489006e15e807b15ca006c56c8ad115b6191456b8b1711de2b8456f82b080372b9456e807b00360d6c4b28ad88037006c58b8ad880372b9456b82bd15b6000c568880100f619144778ef715c22b741a98e7d1cd2363470b8c7506ea087c27881a706060d6c20386bb04720d1c2c6816b1a263c6456f8ee507b20b0c15584cd1a0200641158e1f08a201541048e851d4a39c41168ad91ac62cfc031801b012635340d480cf004607fc11e416b80f62b9415e821115ae2b6c0018ad1100218dc47380191c2e39a46c68c7506ea087c2788247091a1aec2288add034e0c0c11c8347051a08d40b786771a020d4c78c816b11de2c5c56c416b95a22b5c70b8c7506ea000c10f84f1048e123435d84511c3e1a8c6458d131cfa01547428e71045a358c0f98d4d02d50af6572807b041e2b62121ce7d06a61b3a0b5cc7515a2322c351816a83bf090c0ef42b794de2134220407b80f62b92129c6d70d4e10e2062c55d098e05e43d3407b95ae094c062807b15a2218455882df03462b7449286550a5d01ee56b8adf04a62b4415e8ae100f60d6c2b6855515b1031612982b715ae0b840624245848a2b8a170cb8915a22004558886115ba068c3368ad505c22b8c33b81a115b206a42ba42e1911a0b7c49281f7132e195457080730c1d0b7e5588add0c8221840d18ad10d6e2e8415342d38bbe2b72155cad1139616d416982aa818b2b7c1298ad115ae0af4570807b15b2155419f407b95a22b7432080c480e72b44039807b13a50ac6161857305610b4e15482ea84a72b5c568825315aa2b6456d86390cda2b745aa425395c62b6c56b8ad1034a272c16984e115b218e42688b550aaa0dcc56e826f04a50b4e56d8ad115ae2b7c56c8b5506e6284a160ca950ecd0af65dd8bb50bfd07ce4cf831f03e503ee56888f9053e072407d42b795a20adc44689cb05dd0156772805515bd0ade4e08ad8856b0d4c068419b9cfa0d4c0cd42ab85562b42158c3fb10922d844b18b96855716d4350866311a9032e0658ad485532b4430082f2853b1eec56a429b8b4a1c1a147c35314510a361a9858e8513182456e40558d9e034402a42818eba1b5437f8b1080ab08bc02a42798b8e0af20bac09d02e909d62088aa084cb3a142448a5a817702ec0d34249931e176a122c6270ced08ee06e8880846f0c6c2068af083ab0f2c24381d480ab2b8477b8054846708cc571422995061dd2091c1b706ed03761b887d0807b2b4440386ff0b7229bc06e803d02461d0c5c740a981520a0210fc3750621050e0a1835913ed07ae0068ae303d62b62079ce2b12d212244a38ae115be0c647738ef901e606720f7c919121507460e8814e83db087c09b41eb95b6083c36541df831604ca02ac9b507b201520cec3ef1c3e17d4719845714ee166c2ea81de80ab166c0f7400d95ca003456f8ae300aa2b54270819d000608a4446801f0efe132c18787a115b101560068adf04522b8c56c8055000617744f286531232223400f89c30e721eb40b1882310da07b41b58b4b120617bc1a484e1156a2acc3ff891903d61b4c3ff897912ea29e415587ab159e176a0f5c9851096) (ReplayFast.packedGroup 6 0x2b4430680090a1600c418085810bca09ba067cad115ae18340048ad51002271c32280a1170e13142aa8ae309d20054481872f0a5e159c071856d042608545038a0f04fa1454099801515a2271c3228ad7098a200430680a105ce218c2b380e30a5e2a0c51d80cf076e241c2d089e682672b7c25b8997134a183a067c38b019d043e5688ad70c1a271c56c855515aa2b8c0048adb034a083c087898106e609bc2c08030821f2b5c56f8a9f15c62b6c568860d138e2b54004813306b6249410e810e82672b6c56c87fa821f16044a7403b88ae21fc01d400b8152002a05dc1f1001502b6286800a8153066c28640a5832a1432049c569038100ee4da81e100750236392808b827e0732039c9e30925017e0458adc80b7005425d854f0971014604688ed014a02a201fc9e100bd00be244816280472b74145828700b5005656b803f005e008c5718ad915ca2b840048ad110022eac1088213042a09f400a403f80462b841af8ad8805f008c5708ad906be2b6a011cae1001200bc5728ad915ae008c56d80af015900ee0c6818b026500be5688add138e008c56d8ae115ca2b6401d802315b6208401789e915a22b744e3863715c600242748ad70c1a200454f80d9007e2b6c491886b0caa275a01fc073083e2b4456e89c715ca2b8c004821d0b02145201dcad50dfe201c1d4839903ee2ba40498ad6805f0674011cadd15c22b945718ad90aa60024568820f077e14ac49281a30c72271c10e802f15aa19a40f48ad115ba271c5728ae115c62b6410783bf124a002410e802309f6141c087826680472b4405d8add15ca2b845718ad9041e0efc2a9852b03462b5c30680230c722b840078371139e1f445c2870304b221e2011c0bb15a22b9456e8ae115c62b6410783bf124a154c29581a303c6271c004821d0cd22b5c3068125005e2b5440686391636072440a802313d2399c63a83750d46322c01f84f1080e33fc11384c10442344c0c983c5034e06ec01d8ea51df239f40078371035605943e8849d1dca2cc426584f309f2070459e84e50d9e096402883cc83d32b7c56b84df16e618344068b1b117a11e409281c90ba21b4c41341e395ca2b64107826c83bf2ce4126414186a605020e0c87f047e166c0ba81c10449072e38c818e833b2b844868ad704220672067cadd029e215406741c1936a06340c341ad86de06b20d5c1f71776003c215823a833b00245688adb0466151202ac82b00aa1c620cdc37503da087a0cac2c9154e06aa0c7cf13158d062e788818a831b3c4456341839c4217a20bacf19031d05ae4a381c082cb0d1c0e04163928e16320a0c58b0b1d04de536848c826308dc56a4015802a2b6a091c25315ad04863e5824880a7014c56b40c5818a2b82087c12315c501ae0ca8140804301ac01040fb886207e2070c395015502ee00480bb15c22b945718ad91756084c10a827d01e62b4456b80e1019503ce5718adf110210ec52640e195b22b9405d8ae115c62eac0048213042a09f444f803c81bb21244f089a3135d009e6938b4d0e4e009a01ac551086609d425640278aa200d401382a5084220c447540d995ba2a7c49089cc819f2b744e38961051220a205dcae515c22b6405d8adb050a083c5718259001e0a6406e82f081772b5c56e8ad915c22b9400480ad042202bc54f864113cd02be5718215042609f456f811d0876179412681ac815b2b4456e812715c22b9456c855300120dcc13788c30935024e5688add0c1a0f9409a87548117213c056407b80122b444ea818c807b2b8c2748627099500565718ad10c6e00244108015046a1c3c01e8ad480e72b44321808a80831d7c3b180e0807f043c10f403d89d2132a011cad11e123c2c38f87b914c2008a017cae300122b443d889c70439008e2d9833480372b4440685b913960aa2004cae30046006c56c807b15ca00bc5688ad7012608440ad8009026203643238add0a5e240c4a5848e80132a0c08f8adf0af61b5c524835b00122cb4196824f0bf5006e5718ad100f62b5c049802315b200bc572815b167e084400d8131015e13843238add099601cc297401b9e322b94568807b15ae006c049802315b200bc37d8ef9091238ac1078d8d1c2e31d41ba8d4d01760c0c2c481131002084456f8ee50af60a0438f80531a02006473481371c3e01041a38e710b7e00f46b182791a260a34147822b045e299c2cd899f03be168c01f40739296240a01fcf110b4a0ad44da403d807a058c098403d95c23be41098215022620041088adf1dca15ec38f805303d239a4023828d11a20104738828f045e166c78c81e303be3a9441f402f81262b5c01e8add007e2b4403d8ad70126008c5718ae515b200f456e89ab0c8e15ec56f848f09c2252c4518903005d00fe5798ad4807b00f403d8ad915ca2cfc568801b01260d6c011833115be15ac0d18ad71002084444c89cb0c8a2784017888900e61bf201ec07b15b22b9459f8ad106b60cc456b856b03462b7c0658b3508f200be0118ad115ae024c400801b00f6084432280730181008e0498ad700462b540178ad115ae008c0658adf15ca14e41ad8914805f2bcc56e402381262b4403d821115ca008c56c8b3f007e01ec572801b0912385c63a837515ae024c001821f09e2069c01184070b0616fc11c8e2b12d2251c568880104220a0400c8e1f0082)))) (q (q (ReplayFast.packedGroup 6 0x2b941078bbb03ee0dc404280e9012d033e56e89c3153e19943058997134e081457280db01ca25fc19340bf81aa2b54572855515ca083c57181a50ada21ac5b1808481172b6404540ad93d21aaa04bcb651521022e572820f0aaa0d6c2b6406795ca154403385f908ee071a042cadd10ae270c54f888d017d0076571867716c61b9431d83de8017002c56c806b010a29bc36c8ae5041e00740458ad9003a11c40568adc81172b845d58add153e215c31d84e301de26ac57180ed04b22b94570820f0532003c1b883af0fa212641318479165d007656c806b003a0212005cad901da02143ae8ae300d629bc36c8e171a262b94056820f15ba399c30f8a9f1386215c00e8ee510fa18ec27183e115c203bc14c800f03ee0dc43e88a13111a276c12e8c77043e02a4005808b0fb61fac0ed408b95ca2b8c1078ae105320dc400787d11df239f438f84c11d4a363c0cf86c5060633fc44d8c8b15761ae42e889e91a9a04dc04581190d76033c3188e91074e126200ecae3015a2b744e18a9f0c3e2b942aa820f14de1b6407680970ada14ac1b8836f08ce11bc44681330fa2007412e84d108f2043c55987e7156a2762087c9c315c62234099820f0aaa0d74537810f05e2226c0fa86b90ba227a40eb82e511d605f409c40e995c22b8c062839a810b2b640428125010a2b64572820f00d603a2092cae5041e01ac0928ae5041e2d52092cadd153e11c433281f715c1044e42485cd16c103a64c0814506e61992042cad900d629bc056808515b9025e5728ae30ada21841b8836f08de025a05bc9c307f902b6572820f16a9025e3e883a4812729bc36c847d05aa143c0b7825c80eb00845b0406b824a2b64035807515aa04d457140759c2e025c0768adf024a2b640358ae3026a056c6c78d1319fe062428480ad06061434250807500f221c437d8ee71d4a2b941078093191602dc5728ae3024a01ac48c8097138603b444689db0ba22a0c114843d02de0cca05bcabb15c23be409b8bab0d76399c6a682390116114405180df038238ac51484891435024e0ad80b7012501ae57180ed15b2049456f8113012e0494076875d00d61f3c3ed87e70fd603a2035c09715b20494773806b15bd044e56a81a5021e1fac0488ae512fe223425180c6821f270c12f888d026503a607481da81270a1410786c504c205bc0e9406b9b1e39f403a807910e203b437d81131386385c7528d1315ca083c1058d4d06e61fec73381f101760dc41b783030fa221140fa828519160b24203888d13b6174451e86bb04be08a463b82391ac633fc0358ef901be08ac087859707b6011c0c18165012504d64d5825704bd025e5718ad9012e2b943fd8088812f04944e18ad9111a04cc09a8ad9024a025c56f413584be2b52099c9db10d61fea04bc88d13862b94107820b0aaa1fec1b9826f06e20dbc4ed87d104b61b140fa89e90ba21ba404b891f0dda0e945b287108223087c08840cf8472033a092cadf15ba2b641058ae4823b39f41a98a56822331dc0bb410f8592344c56a8cff09822aec52740ed83d62b92071ca290792073a035cc8b19fe2aec182806a81ab2a0c548406b9916299c076806a813f2a0c0a885cf06b20612047cae5013e023c1058ad8819f230422880e2813f2b4456b8009019e2b7c47180ca80a3000c4f0801510da2b4404f80510c02268a067c003002a1ab2047c009011e2b5c56e88e30a822b52047c0150d5a000e0018ae4805f38ac1f7802e811b39f44b48ab702ca115c2cd817503f6061c0c689b510fe1b3c0d9871d07a23a140ff808d14b5000e56b808f00062b6c067800901aa086410b84a481ab033c5588ad7011e000c56d80cf15c606c456889e90c722b645688add138e2b8c004837308562202067c08f15ae000c56d80cf06b62b643fd40cf819e2b5c00a847115b9033e067855515b1033e56b808f00062b6c56c8ae303620d9c087820f15c6002456a84e903622b440cb820b111a2b744e3860d04de0dcc06782fd01a9043e56b808f00062b6c56c810f041e0cfa087cae315ae023c0018adb15b22b44107800915ba271c087889905fe28f4492856c821f2b6456b808f00062b4456d820f15c606c40048ad509d22b744e3860d15be2a7c06740e38d9e0702067c4d506e61602047cad715a2033c4068ae3002a002456c8555021e2b6c322813315be035c56e89c70c1a2c6c5a28135011e0844109811d087617941268001141e240c2d684b7017a06f2047cadd0dfe155456b89c106e609bc07181250a3a258c072813b0222053c5598ab50fa61b4c25d842914f6042c047413395a2043c56c80cf15b61bfc1cc80cf021e2b642aa8adb067e2b5c568880d15ba03644e3860d02c1043e56c810f06b61fea087cad7019e2b742a040e390c20d7425b40cf819e2b745718ad90aaa0d6c5688ad501c60024274856d0426085413e86290731038e56d80cf15ba0d6c56c820f0aaa15b2067cad715a2271c06780e306e20dbc1ad8925021d038e07180cf15b204cc0048ae315a22e441cc413395b215542b6410f95c62b54313800905f22b4430684c30cee2a3c2c040e3819e2b4456b860d138e2b54571800915b6038c1ad89250cfe2b7c54f858112b9038e56d8ad90ff5033e56889c715b2155456b80cf06e20dbc1ad892501c5033e0878ad9019d038e5718ad50c4e) (q (ReplayFast.packedGroup 6 0x4de0058adb0e1a1c2c0e1412180162b6c0068d131a9a07c41ad855502c636340908c77043e101c35d800b1b1a2b6c0068d1315c2353405d81b503f2058c027855506ae26ac73489e1111a122471580871df23a941ad807f01ae2ed4397810f1dca05ec70b87ff0ffa25a400c872500760d443298ab5026d060e56f8539141d048656d88010e5e05ea070c0e101560df450740cd903e1724393873710da2784446870b0e1a21240668ac30b9a0484307417d852214020bbc91914c505ce26e80aa82cf22344f0886d062a23ec541803f00e62b7c16181131092183c46e86a90dae22c44558a79152a21f2087c10f06c600f2090c5f30a3104161618b60809f058c0058adb15aa056c37f87ff02f608443c0878305d61554090809b0aaa002c56d8ad50dfe058c3ff817b0f061e04108898102ce0d6c56f841d17160a74010817700ea013c0a5842115c22ae400082d9059605cc0bc8b7907020e24082412195ba270c48c84b5075a254c4c2884b106a052c1118ab315ba270c56a85ab0b62024c05b82bb03462a5c14b812082ef27841758ad50ffe1bfc01086d91092052c1d6886711660c520b3c7830f02208c3c28adf00ea2b820b1c00b15b620820afc3dd0bca093415f815f08a905862aa8add1232068412685e707ba0b4415d83bd12fa26120afc07d03462c32068c22f01a1055e50785e708fe0b441c2880a8293068452641458df2296a08fc88d15b6047c32283f71039050644689bf164104fe04d89ea827706a404d813b01ce134426d8768827711e427984f90ed2059c1e185ea827313ec5d58b17166904de44689e1063a17f417189bf062a257c4db41359296123a099c857123222344f0891d12a20b8c1498975002229f4532815f0a461b0a087cbab042601342748401007a09f415685ed12020fca053c5c5014e1a2a078c451021d003e1ad8add153e2b5436c882110d61bfc57183df14de055c078800f0e85033e0058211019d043e39286cf14b621fc742810e82572b8477c83190255043e3f4810e8253278456d86451482225420440d18b360344094403d95c62eac01e83010bc901ce55a8072821f08fc54581e5021d04ae2cd8129936a043e0ba810e819f033c0bd4125970e0cf419c83b0821f06340c3822481ff2b6c32987ff0caa239a077cae116722a12076ca93159209f4074cac90a15039639280e481b72b9404d8555105e0e2c20e403b956e296c0a0828f0075034e0b7817a819f002c56d8820819b00fc2fd8426818f174449b40919042280a035c88d14fa23f442f400b80162b64572836b0ff5017e56f812316ca03d2025c65303cd00de5708173006e064402581c480631a940e8400f93d2174406680ad085e017c3cb400b95b22b94005835b041e15542b6400b95ca2b64107806b001603b4571800f15aa25fc27481a5012207743d88373006222645be847901d102465708a8315c203b40358ae315b22b940078ad512fe002c026826b081e20843298ae311c61efc06785d10ed5003e00580c700d62b8c17c8add15b20244007847115c1003e5728ae3041e0a6427d800f06e21272063cad915ca031c2a9820f15c62b741b9829901de1b6403587ff01da1bfc54f800b13f6003c1b887d1006211e406d8b85021e194c41085d113d229ac3bc80d3086a246c42a8129049603fa06dc20f11c205f453540c7818e2b742388ae0818f03b403586ff15b2002c06d80ef15ba2b842f880ed00162b8c57284df150601ac16186ff15b21fec1b783710fa2132c44c80c712fe008441b814a81df2b945718ad9041e01ac00580ed15be0dcc0928adf15b2002c03580ed0dfe036c077412595aa25fc3b7867f034a2264329882113d22df425187eb1405043e0638b8514d6226421a82510995036e5728ae30b76154c107829909be030c06d83710fa2132c441889902f2238406340ef81da002c5718ae515be137c5708a8300d61bfc56c820f012215543fd836f06e22e1c3e884cb1132031c1428b1d14d5036e5728ae309be11e445180310602036a074c7eb018d01ae0358ae2816f02dc56e40e59cfa399c13281b281b706dc126891081ab296c0c3811d0395033e2e889e911322ef442f88630d21030e17e81ac80d72234035409383de2b72035c06b15ba2b64572820f16a901ae57289c315b2083c0618ae515b2083c0358adf10ae2a7c4e1800b08e21b645378ae10742154c1af835d06ca0834339812b0e860964049804f117616dc3cf80bf05f20e740ee87d5065209c40a440c395aa097c1b989da817f217c2e88479172a12fa035cad900d6002c572820f09be0e940dc81b70ae901ae0768ae515b2083c1b989c313b6097c00589e90ba22b54572820f06e6137c4c085550ff609bc1b783710fa21b14199825d09a2030c23c885f15220b9445c88bb05f5002e572800b00d62b7456c820f0aaa0d744e1888d0ae101ae56c806a812f2a0c240408b8bba2bda042c2c30ae60662035cae5041e2d52005c00b15aa2b64035808b15b20214572408b95ba025c4e1808100f22b8c0d280ed15ca083c4bf8555111a27a4541808b04be098c5c487eb121e116a04bcae115ca270c571820f03ee0d54500865704bd022e4ed886b0ad902161ad87fa80d7002c56a8ae315b201ac04580cf010a01ac0058ad515b22b8c04580cf017d02165708ae3034a) (ReplayFast.packedGroup 6 0x1f4009817b00162b6c0448e2b00162b6c0068d13100231dc054821f02c62e2432e803b09122b84733809b1cfa36345dd8ac91526353400c840701f61aec1e283ef02d600ac05a87d7022d00ae0b1800b15b62e2432e803b15c22eec00c8a931592200413b8adf153e215c77284891df2399c4e1809b0aaa39f4015888d0136155410d8b4b082e26840ec82db05ae2cd429e81a9050600e2015cea508ae026416b83b50f4a015452d87251c2e013427482fd126a00ac01b8061064a04bc080409995be2a7c42b8ee51cce0d0c07681511c2e1c9452d80550c161994059814d0301004e5708013018a23ba03ec00b06a101ce10080f080cf2b241a186270086019a02ac0e31d0a21fc4da859f02ea08940c3818d00aa063a016c03b01be002c56d800d02c60014010804f09c222342aa821b08ea2d2c16d898b114600b42e8404f95c2270c2aa8adb15aa056c3ff817b04221e043c1826d06a22e245598ab503ee2814137884713ba052c425844b0b850086002803b013615540b1800b15b60d6c1ab804f0042259456f82c3111a0d6c2aa8a0f067e0e2c10983b7013e2a22027cadb010e200c56f817b04220aba010cae10016058c01d800500422234058835b00fe026c2aa8adb009e2ad4507872f152614cc1c5817b105a050c40087fd082204ea027c00b000a0d5c446835b0136155456d807304221e04027841c80e7002c0b1803b06ae008408f8ae106b601fc2aa817b04ee026c5078a9306f60e2c1cb80fd028500861ad855515b62b5401087ff15c205ec5b3404f87160edc2f04005911a2b741ad855502c6002c0028021009e035c0028adf07b2002c56d8ee502c600ec2aa8add06b600841ab8ea500fe39a4006848900e62e24689835b0aaa35340f88e2b06a639f46c68adb0e5e0cfc0bd865d0426200400c8c77043e101c35d80fb02e22304121845710fe07840ba8225030e06344da817f1dee047452d87251c2e09f444f80e880e7002c1a8404f86b6026c2aa864f0842055a010cadb15aa1ffc0bd82110f06260420e8adf00421b642fd8098800b2b741ad80050a72283a002c00b15b600340b1803b0aaa2b741ad83571d4a2b8418484891a9a013c68981f11c563be41a9807f1cd239f46c68adf1dca021c0398b890e5e2ed432e817b003220043fe8c77043e101c35d80fb02e22304121845710fe26d42cf8175044a061c0c6818f000a015c38c407380160d4202bc10f028a0472027cadb15aa1ffc32a817a8077002c56d805700fa2b7c521804f00762b7403e8adf00162b6c02b870f0d5a002c56d8ae1012a26aa02bc00b15b600340b1804f007601f456f80a3016e01cc2708add1232270c0778b891566068405c88991126224428a8963083e05ec05587fd019a1b8c17581530c0a11b42c08057120502e60058adb001a058c027803b00fa2b7c05180b715ba02e4327891913860eb44f980f881df002c56d800d02c6013c01d807d15be028c05b807315ba088c32c865b01fe2244175896302aa1b8c0bd88db100603dc027864f00762b7448c80ee819b2b7448c8b93166a1d6406680aa81ff00ec56e80b900162b6c00681630446028c4e1891900fa2b7c02780b7075a013c327803b15ba24640058adb12a6261415d884b142a057a07cc09b02c103de22c8011085903be4c282bb02bd02e60058adb001a058c027803b00fa2b7c05180b700e62b7448c89c301720c1c20d8169008e2cd41f6817d120613d41f880ef156626b45078531118a1ef4003827301fe160405580830c1a0aec083898514e2252409e845881df002c1a840b790da22344f08a8311ea23f447d8adb15ba26ac40f85c900e6011c48180b70dc21aa40ed80f901ee03bc56d8aa50abe0b8c401817a81df15340778ab3040629e2077c86d111a278454188f511fa2b6c56e89ab103e1724039809512962d9c481817b11b602dc40182e308b20a8c55285c0814701f456f80df0145033615d80111309028e027807d15be138401d8add1232058c0058adb001a22344d58b4b06d6228c4818445018d01f601d8add1232270c027800b15b6187c42b898512ae254c066803b15ba246442b898512a6255c04d855512fa270c33980830c3e002c56d82c3020a028c56182eb02a210840bb848b107201f44dc83bc819b0334387870b0c560bac00083ad0f422d2c05c87950506204a066c55500762b7448c8857130a25f40278ae1019a193c16584fb03bd033601d8add1232215c4c2895312ae026c2aa897d138619cc04187450af6058c0058adb111a26ac1e78315169602e41b58b19053e01f439782d7059e056429e817b025e040a04ac095091e0c3c3238a98814700fc082404787d204d201dc04700162b6c006803b06ae0d6c04d8555009e028c210864f02ad028e16183fb106a021c039803f111a27844368849062a0eb445582a301ae03340b340478aaa035c56f403b86b600ec570835b0aaa01fc027864f018a13ec16580ef070a283a01dc18300162b6c043800d1a262b846a681f11df20d5c75283530aaa01fc0278d8d1c56122444689e1135639a4090870d0e161bfc4248d0102220eb420380fb137e272c35d8c77045604dc55a80d7176a043c77280191c2e011c1f787250146296c01d8457051e12ac439887f084a26d42cf8175044a061c0c787190536168c4cf8d6314cd))) (q (ReplayFast.packedGroup 6 0x2b740058adb001a000441086530cba2b540588adf000a02242aa8e69010e3b9405685d113ea27a44468c8b0592008455a8b2d067e01a410a8019004e3a945a58b3508f202440038a9080432b6c41086530cba2b5456f8087170a027405685d113d2223411180170a76008404485550ba227a45a5892f0c522a4416384db02b20b6c20a83b3076a01941f3814680431bdc1768141019210fc08a811b02da0c540228523053d001e3e38122800b2b6c0448555010e208432980ad13ea2e144f4888d00d618744ad897112de05b418a8655165a23ec151829f000a1b5c21c87fd0212148c3ec40058ba2223456d86531042088c02e892d087e0374166815d15a500060058adb00761554002870d0e16000410887830fbe1f7417580210056001c4e18181136209b2003c4210136155456e83b3000d00ae0058adb000a1c2c000878305d61c343ee87df042200ac4e18181136209b2015c00b15b600ec0008add1a9a0d6c00287dd0fbe0d5c38689630056045437f8ad501621c2c3c182eb02c62a7424a800b15b6003468981f102823a9456e8e6915be021c77284891c56358c37f8d01013636345708ef905ee27a403582ed0ba205b425f802f18ee109445a821f04561bc470b86bb01f60232010c981096a2b744e18181136100060058adb000a1bfc56a870f000219dc000803b00162b6c00286ff15aa193c385870d15be00b44e181810042187c339862b010600d4434865e806b10845708ab902f204fa016cadd0076155404d8005000210841d980068043018c1ad80da800f2ee419786dc8003002c56d80050dfe2b54385870d0e1e00040038181091e2d2c5004007800e000200bc05915b5001e2aa80d715b900060058adb0076001c002870b0e1a060456f88570e1e005c30f89850c560004500888d0aaa086c23a8b4b0f42095416d892f06820f5a00bc00b15b600ec002870b0e1a06041e7835b105a0e2c507400780162b6c56f8087111a00140068add06ae00845c48ab50f8e001c5418017092a296442f402786a639f40058adb001a344c6a681f11b1a101c07d88c108ae1aec2448e2b078a090c43f81e102ea08940c3818d136a05fc02b8ef6802f2a0c56f8087111a075c31589e906aa1744388885f113a26fc17a84a9115603d41608752800f002c56d800d1a2600ec56e80211a9a02ec0f88005156a2e241ab8ea50dfe2b54058835306b601fc7348adf010e22342448e2b1a02062404d8e7d02c636345708ef9176a00640168007132e043c70b83030b12230401780f10d76101c3948859002e009a003c03b15c200b40058adb001a001437f8add176a006477c8d131a9a02ec1ab8ea515aa02c41a9807f1cd22b7c043888d091238ac6808189013639f46c689e906aa043c4df89cb1c2e31dc181821f0b1216fc46080f10bfa001c01a402f8ba20c7403480350d32001c05e82e30c560454479402d89f2039a010cadd1dca2b7c2aa802d07b20cfc0058adb001a344c01d8add000a35340f883571d4a0d4c03f8e69091238ac37f8ad51cfa363400c802100162b6c3294021928a31dc10f84070d7603ec1e2802f0486115c43f81e102ea08940c3818d136a05fc77b811d14b61c940108e16805b002c56d800d1a2600ec56e80051a9a07c41ab8ea506a601fc7348ee5111a122471586ff15aa39f46c68ae11df22ed400c802d128a31dc10f84070d7603ec1e2802f0486115c43f89b513d2167c08781751c2e089439280d4805b002c56d865280572b741ab888d00162b6c37b4021913e00f2009cad50072176a002c03b0aaa058c0058adb000a270c010802b006e2e245598ab500261cec016864f03421242016cad502b61ffc32e80cf0f021e0c25a826f06e60bac53180491096214420f85ab0b62053c30587cd025a263402085630261004e0058adb0aaa004c39780888027002c56d800d00262a0c2448e2b1a2600dc01d802b1a9a07c455a8ab31712008473380051386026c2aa8e7d02c636340bd865d04ee200456a8c77043e101c07d86bb009a21ac42d899712462d6c1ae8a0f1d4a00641e28165009e00b4541888d097a173c43d82a1030a22b43d2402d83021cac16186e30b923b9c0ed81d508ae00b4367887f03c205d41128187031a26d40bf8ef70fd2030c0fe404f80162b6c00685e502a22d7a026c00b15b602240058adb007600141e7800d00262a0c446802102c6240c416898b018d012656a8985088e04b4159403986362624020403780160d42016cf0908861194024402b800a004c0058adb001a2b7c16180210076058c0168b89005500b60058163000a004c56d8adf14a6088a015cadf0c3e0bac54f88571386026c2aa8a830be2052c2d585cf01d600ac33287a510d60612015c4a9029e108403683d306720cbc03b401380162b6c570801316ce0222009c00b15b60224002802100162b6c0068163007639f4027807d00562e2432e817b04ee344c5708d4d03e2200463b821f080e004c6c680fb0d7600dc7738e2b0912399c2aa856d1206006405783c507de385c0b580e5045e04ac43f8ea510b600b201bc03b0912399c0058adb01122b8418c84e1002638ac77c85551cfa283c2b6806708ee14d400c83ff05ae030c1e283ef082e108c0d78e1702d63a94039402b80162b6c570802b16ce0222015c03b0016058c0028021009e) (q (ReplayFast.packedGroup 6 0x340058adf15a20054001800715ba271c002803f12322784571800908562cec047812915b2220421d8b730c1a200405088df1506003c1fc801b00f2093400e400f800e2b74568860d058a2b52006c08f15b5002e005808f15b5002e001800715ba2b4448c8a9f01b2001400a803f12c60a9a003cad1000e19140478ada800f2b940478ad9001600140068ad115b6200400a8a8305860144001803f10920024571800710da00440a9806f0c0217343c185f3001e0a5419f821304fa142c1b18b470dae0302008c00515b60054001803f0209002e0058ade801f1cdc3a0817a801b001400a881f0005001e56c8ae5000e0d6c4b2400b86b62592003cad101962b7a002c005011e2b6a002c00b011e000c0048ae305f200140b7848f15be00543868ad10c8a001c1fd8a408017023c0038ad10c8a1212002cad515a21914400800515ba18344954005811e2b94568800715b2002457182f9002e1e040058004800f001c0478ada800f2b4400686070012000c009897b138e2464093801f000e2b645c4801315c60064008800e803f230c2934013801a00545c48add001e0b0c56888010c0e000c00a89cb143e044a006cad1001a2b74306808f15b620040098ad11712271c0504013801a001c0048ae50806023c56d8ad115c60be40098adf091e2b645b981a91726290c1fc8add00062e244e389190036093400ec08115c62b440478adb10022b7430689030b0214bc3e9805a80372b74001891915a2271c306800915c613a414380230a4e06fc4ef4013801a000c2bd8ad0801b004c007800c8027023c56d401195a2183440089c701422a7c001801500f61b9c2bf400f80122b9457182f9000a2b62006c08f002a000c568800d0fbe0212006cad10a8a1e0c001801515a215cc082400795a22b54406808f15b62e240038add0c1a24aa005cad50006005400d8074800f2b440048ae305f22b9456c80cb000b2b8c0048adf09be220415c853908f600cc079400195b22b8c00689c30002002c56d80070f021e0c1758b99042200143298a4306e60d445598ab50aaa2ac4389865504de26dc1b8836f048a2b540ad865117420122006c001000e08444c08adc8003002c56d800d00020014003801f00222b7c3c08211001e001c2aa8211067d003e00784710039003e56f8ae10042003c5dd401195be2a7c42b89c3010e1e043c182eb1732194c41089e51232022c5118abd156a1f7c00987810f060bac32989c314461f7c55a8adf0116246454f8857010e0844410878515c211c45b089170b9609ec0868011110e1e3c43e877902e61452009c91d0f12111c4ba801304622b845b0887d122e172c53283ab04fd007e0038add06b61554397400780162b6c0068001000a001c00f80250aaa2084329865d15aa068433b81a9049a15d458b81251669009656d88210ca6197456a84e11386279448c8abd091e23bc59a8629003218bc5708479015605ec0538ab3156a0aec3fe80930dc2033200fc00b15b62b7c0028007003e009401388210ca6197400ec2c30c3e0bac54f885713862b54014886b06e20dbc4c2820d0c4e0e945b1801d09d219ba014c55515aa15b458b81251669009e0058adb15be0014003802505862084329865d06b6155456a833f0ad6084c10a8b17072a2cd422a81510b41009656d88210ca6197456a802195c22ae40bc88ef06162c5c133401f800e2b7c42b800b15b6021c00688210ca6197456a80050bba279448c8abd11de2b842c283fb020a18ac2e5817b04f61ff4008898501c22cd2003c00b15b62084329865d15aa001456e801900162b6c56e800706b6155441086530cba2b54002833f162e049459a40198cee06a40a4400780162b6c0068001000a2b7456f8adb1042194c32e8ad5111a2e1430e813915c22a0c082886d0e1a244a002c00b15b6001c002821106e62704500400580162b6c0008007001a17444f4888d0ca6208404489030042001404b8a8301221a9c20587c7087100160058adb001a00040038021156a001441086530cba2b5400f855501ae399c6898c8b014a0b246a684071b1a03ec73e80890ada006435d83c502ca240c05689f5091201ac7158ae11df20c640128ae100162b6c55a8ab3141e2084329865d15aa223423380bf053e0a8c36b843904ee1f1c03382d7040d009677380af1c2e1c940728a5b045e3a1409580d110fe174c1b48ea50212034c04a402195b6194c02e892d0049007e27088210ca602b4446804b003e2b8402380950aa615b40b7864709a6031a003c00515ba14e40058adb0112283a002c00b15b6022432a800b15b6003400088210ca6197456a80890aaa001456f8a9f1dca2e1404e80ad13ea27a444684891c56344c64580a505923634003856d1cfa084c10a80191a9a101c07d86bb0042002c56d8a0f001a2084329865d15aa2b7c54f88570ba227a4446837b07160e5c1da82db04820c5447585e70c4e0a7c18b80430052014c4ce805e8043399c30f83c502ca00845a5827d0c923a9470b892108ae1c943158a5b018e01c402a40219042194c05685d113d2223459a847901222a44163870f0c5604645988798800f2b6c32987ad156a2464446801f153e215c043806b10421974003833f01c2191c59a4007930a04cc48e89770ffa042c01886d708710016002800b15b602242aa872e800b) (ReplayFast.packedGroup 0 0xae515ae000456880030c8a023c56d400395ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004080008000000004000004008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004080008000000004000004008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004080008000000004000004008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 98, 122, 159, 175, 182, 205, 207, 219, 234, 242] 0x404000800a000004080008000000004000004008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
