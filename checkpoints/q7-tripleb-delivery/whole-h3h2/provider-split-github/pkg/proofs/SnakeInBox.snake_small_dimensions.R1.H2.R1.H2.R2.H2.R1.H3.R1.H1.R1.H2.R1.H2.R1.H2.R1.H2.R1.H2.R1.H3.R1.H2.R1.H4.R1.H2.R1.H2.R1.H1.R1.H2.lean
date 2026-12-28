import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe45c1380)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b817) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x126e46274)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xea5cd252)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x20220438841) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2dc4f897)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x111e1c436)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc3d802fe)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcf597242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ba3344e88d)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1348b8)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13c848)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2b45288d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee5d53a8)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10a175) (leaf 0x114e2226a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12f82e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xc758730c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a473867)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe65c5250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13783e)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10de14426)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12a8a4)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12163b272)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11f88e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x130e5a27a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd159b244)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x14227c1081f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x105603262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1388c0)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3345686d)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12689c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de33c5788f)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x73066)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11e88c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x12ce52278)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x125643274)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2ec568ab)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xff5f725e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x120890)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x101dfc260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1288a0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394668c5)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239454869)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10d613424)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x13b8c6)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10216d) (leaf 0x132834)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x17e2844f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xb4561234)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x139842)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14227c4e89b)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1358ba)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc4d82302)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x12fe5827a)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x131832)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe7dc8250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728e3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x104a07) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17e2bc4f88f)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619268)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf75e725a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11562326a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xc8589310)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13625c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c678cb)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x11a62d26e)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b1360)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615428)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a815) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1be2fc4f897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xed5d3254)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb6565234)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da394568a5)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11462126a)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13e84c)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe95cb252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba3544e895)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11161b434)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x79072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd95ab248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10c611266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x16228448889) (leaf 0x134e6227c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x128820)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12589a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x10416f) (leaf 0x10d613266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12c828)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13b846)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x123816)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x107607262)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xeadce252)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11a804)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x20220430841) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee35c5b897)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13583a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122814)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722c454889) (leaf 0x153876))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e003fe)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe75c738c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x102a03) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345688d)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10fe18268)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13a844)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x114e22442)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c63867)) (.fork (leaf 0x1a625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a453889) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5388)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1378be)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10e615266)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d88a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1121fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xecdd2254)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc658523e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13165b27a)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1298a2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17a2d44e895)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc2d7e23c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc78881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb9d6c236)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x125643484)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1368bc)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a473867)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe5dc4250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdbdb024a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x10de14266)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128649276)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc558a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1328b4)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x10f1fb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a824)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4d62234)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1398c2)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62744d88b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x11361f26a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f80e)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd0d9a244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22e454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1318b2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe7dc838e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x138840)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12681c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be33c4f88f)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x15226444809) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc568ab)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x115623444)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x120810)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x16625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429843) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc638a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x17a2b44e88d)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134838)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4346)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xea1942a845)) (.fork (leaf 0x17a2b45588d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xeddd4254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3945a8a5)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102175) (leaf 0x114621440)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc758723e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x106605262)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3545a895)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13d84a)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x126645274)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136632d86bc89af232c3d8846909251356168849b0cda1b9a229c1e308a5134e19883330aad12ee46783d50ad214f2257c10f05b912b61368269059512a62ed849a894f185c30e88e8894b1b8c4c486e689371bcc37682d0892f234c0a4812502dd11ae1ea86f30d81118624b88ca844f0df41a64225844a089c16144558936232a229c1dd05850dfe1be837f0b85114606c80db0595113e1c0834c889b0d34225c221043e0b0a1b3c3670b491126465829900ba02da223c219042e0b0a222cd3d1a990ec61d88bb088870ec45d7443587622eb2217c3b1175510b61d88ba886ef0ddc567441586ee2b32209c377159510461bb8ac8881f0ddc563438d871a2b02206c38d157d102e1c68abc88130e3455d4407871a2ae21c8c391154910161c88aa288030e4455043ff87222a7a1fec39115390fee0058a9487f30e9451e43f7874a28ea1fac3a514710fce1d28a3687e30e3c50d439d873a282a1f7c39d14110e7e1cf89fc87530e7c4fd438b93da0ea41c589de878b0ea44ed4111918e044207fc8c301fd0f0e3cc898d0f390f060eb8314877f15844ac855e877b13dc2af43bb8aca139c29d43b991ae198c41787f4876f198c4178690876b0b9c2118717082d033e06788cc87672f0c33d8bc487632e940008ba6875f2a9c2778aa8875b172c2e685cf0ba20b44383870911d10e9e02c80568743284c50a8397885a23421c8ca9905d22a6a1c6cab50a062ada1c4cad115a60e0e29088ce86ef2b0c1a28ac4814311ac05088d2818f2a145418a57122e2962062ca6d018a29ba005c00b14fe29b4537837500160e8c1d28a7f018e28b451e8a4f00160e941c78a7f018e2a045328a6714ae29645258a3b075a28aa1baca41122a290a063ca6f14da288c4848a2480170ebc06383a5147e0e8c51883a114420e74508838306ee0e241c6839106ea002c6a58d491341002e00589ae86eb0dd44de43918722271a1c6c38d13a90e261c489e486ef0ddc4fa4383872e280a063c3a507460e3c1ce839f14a629545208a43147a28b45178a23144a287450589fd018e0e2c1c189dd13be27644e680e51395031e4f689e713d2031c1d343af874a0e8c1c78a6914d6295c52c83ab149e28f451783ad9436284c4818a148757296452b8a411222290a1d4c3a913920b6c4e543a9870627321d3c4a711990e96519830d14690e8e1c783a1143d0e3e1d183a5071e0e2c1c189ef13e227a44ee89df13b2273407189ca874b0e7c4ff43a3873a28321d0c3a1073e0e5c50043a1873a283a1cfc9f7000627e21ceca0505ce281a1cbc377071e27ca1bbc38906ee278a1c4c38d0712274a1c6c391071a27121c8c391072e35246a3899e872f002c4d6439186ea26ea1c7c377071627821bbc38906ee27421c4c38d0712270a1c6c38d071e351c6a2899c871f002c4d5438d86ea26e21c5c3770706273a1bbc38906ee27021c4c389071635146a1899a8717002c4d4438986ea26da1c1c377137e0e0c1c48d411a7e265a1c4c00b13490e0e1ba89b286ef0ddc1c18d431a8226621c1c00b134d0dde4da8375918e26c2005c8c313450026004894d00150dc6004894b00150dbe004894900150db6004894700150d1e00489450015001e004892b0015001600288f9000d0d1600288f7000d0c3600288f5000d000e00288f3000d000600088f100050ba600088ef00050b9e00088ed00050b6e00088eb00050b4646488c511c90b2e46388c311c50b1e46288c911c10b0e46188c711bd0b0600588c100110afe00588bf00110af600588bd00110aee00588bb00110ae645b800a856b22d400542b19166002a14fc8af00150a46456800a84ef227400542739132002a138c86d0015093e3eb800a849b1f54005424b8fa6002a124c7d10015091e3468006847b1a2c00342318d12001a116c685000d086e3418006841319fc00342018cfa001a0ffc64f000507e6325800283e7192400141f18c8e000a0e8c6450005073e321800a8367190400541ad8c7e002a0d5c517000d06a628a8006834f144c00341a58a22001a0d1c50f000d067e28680068327142c003418b8a12001a0c2c507000d060e28280068303135c001416589a6000a0b1c451000d0576227800682af113400341558896001a0a9c447000d053e22280068283110c003413f8822000a09bc40f000504ce202800282631004003412f87fe001a096c3fd000d045e1fd8006822b0fe4003410d87ea001a082c3f3000d040e1f8800681fb0fbc00340fb878a000a07bc3c3000503d61e0800281cb0efc00140e3877a000a06bc0070776001205fc0070772001205cc007076e0012058c007076a0012055c00707660012053c0070762001204cc0030756000203fc0030752000203ec003074e000203dc003074a000203cc38b001101de1a3800880eb0d14004407383a20012038c1cf0009019e0d4800080c7069c0004061822e001202fc1150009015607b800080a703d4000405180fe0012027c07d0009013603d8004809701e4002404980ee001201fc075000900e602a800080530144000402780960012012c0290001008e01280008043008c000401f8042000200ec01f0001006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x35627c85cd0b81033e38b8715058d031646680cf120e0352061c26b04ce239a054c79b13221e5a005c70f0e220ddc1c6839d15660e441fb83f100160e3c1d183a5152a2a0c54b8a410756030c5218a41150a2a0c5098a150152120446540c3943628bc0628a4314822a145418a23144a030c24f88cc818b28f45158a3b14a229940628a7a87e30fc452583fb018e29821fbc3fb018e0fdc5328a7d00162a5a388c38915b91c3e56f8aee880b0e2456d439d880a1c3c1fa8a7d073a0fdc533470f95260fd453b8a6d14de2a44542891915050fd61ce8a6314c20eac1cfc38b148d0e761c583f114990e2e1fa870f0e220e741cf870b07151c461d08a188e1f1344514470b93ce0fb44f44007972e001c5cc470797a200145e9470597be1a845f046fd8dfa233464c82af192d1bf664b87cf19311bee37d88d719da214c67546fb99d60c7c676436591ba34341b28d0a8dbb34b41b88d2e87f334d40048d3687ef0fc452883f909a20e8c51643f187ee1b741d083f08dbb134451543a1942628541d0805d11950ece5e283b311b207345e146db89da169236bc5010c561712268ca2308822892265ca83150a134426582d08dab303c6118c25182a305c604893918011b4610781b504751b3e1eb87b10bb11b3618682ca8d97070c0f381ae8d930f4429e421b89ee1572100c8d7043608043f746bb8cc21b1235cc36506ad1ade2e785cd09351a3e37e88e88d1b1b7c37483e10d0e0b4437c88e88d0f1bdc343468b8b562342344c4ed0b550c0666b830119b11a1e37d82d08bc7335c17a8cd8830b156c0c2813105a117762ef85dd0a41168e2d188d0830b155c0c2855a8bbf177c2f1849a8d0b18d427d85568783236c19783c086cb0d9434088d686a70d4c46e407184b201c412f45378a6e233a341c8a111d11a0643e88d08983233425a867d09331304168429f8932232a126c2eb05da0b2a0e7c24d039e0a7c474408d811a023c161467f8e0a1c2c168467d919a12d40a784b08cf71fc446b466b899a133c4744657906220b4415882f05a2131c26488e88b17335c4198cd88b0b1e7c4b487a0863f0c7c46d456791b60c4c49b83108a2723640e082eb05bf0b9448d82de86a308441a844f18f7e1f1c47442238b0a162c47441ff8d320b1a0f9c1f30d321e62069c50111b101be3b2876305a100c6111821d08ba135a017c49b0d7d00b65838b1a80471f243d140218866170a00fc0d31199007603788cf005e00b446580270062000c0108023003a007c16d85310ace14340ff84e711a107fe46785311196159c0ff8513119e14c446585670f62233406a86950d7e126c278842511a113c646e88cf11961244283814f09e2234a2f9c8d30a3a181a289c8cb119e159c3d8853103fe232c28985f311a5195646d832f0add194643486388c9f19e443285088c9b236c198856e83ff232c3d888cb0d2a117435f8495097e126a0f9c1f303fe1af22f9c6950a0e11a42f9417182e2234a183c30711cd191e4118989104d190e32188ce89c7138c26d4639861e236a2b7c30f11b5156667d836d19f9144e466819101a9135e34a879e8913319c1378c688193335c66c883910760b42037c8cf0042008c298806f119e00b4465802f0062000c16d85671196032446841518c6a18e406740c98f621094244406f80460084467806f0ab2236a037c02d0062233c46587b10a2600b446588cf00de186c468406f803e0074010802d0062009c01788cf0192135c03788cb0f62191c0a888d300060b6c27888dc8a272334289861b11a114c62ac88da888301bc22088cc8a2b30e462744f1919e1434465849308c613c446b83630d2a124428a86390a0214c228ac56f11b1054646988cb120a0544466851502e1192e65183471949189668b86248c8f00b40188507119d188e49e83548193188c3e780c88b7716ec69046258b76347a242c82d105623a2064c8cf0042008c064855911b5120e22e84948193188c31a8031005a232c31184410192189424182db000600bc24286471196055422e84948c8f1224468464186c60d5a287c82511b1122620f850e890b1214244864112aa12e20a6c14d0c9223420dec1bd0c8d19262e685c6890f107c46844838906121c25b46478cd6235a322c8cf0a6e067c29a463f8c7e233a321c1a7034614ca320c485091212da22cc459082d0d461b183508c7f06a40d285328c4b188c01688cb0062233c3d885130c362342311c907119917ce24a86bf02aa126a2f8c59509b51676445859c8bdf08dc49782388bd7335c1778cd88bcf21ac18745db8dd2256437345d98d7a262c35d45bb9a360dbc68e44d789ae232a2bac575119915ce46683eb0ae5167628085bc8af713fc46c45778de2212c35f4575896225942594573919a18bc22d84b08a27144c465457188c6124a2b7c37b04220d5a28bc8d3028605ba26bc7b10a2e184c26b45678c3623422acc859062114c646e86bf0a1a1bb429785c70b7e0534446834d042114be0b181a305a114ae2ab89770ab1148637786f111d1145e46988cb02e6033c28ac6230a27124c4b284908a2319ec46c450f919e143427084e7058e0b4434c86550d791436467853512ee14ca285c6730dbd1426370898b0dbd141e465861309ad14160b988d289e3138c16386930cba1af20b7c16f11a51376170893305c5) (ReplayFast.packedGroup 6 0xc961c9832487170e2c20a43a9871629cc1d4868d15150ff61c583fd0ab229d21b2c4d106c91dbe268876e8dfb1bf43b747f599aa33823f9ccd319c11fc666a8cde8fdf334c66f47e9996e331a3f0ccb719891f6664384348faf319463c47d598c631e23e9cc6518ed1f466318c768f9f30e462847bb9876313a3d2cc11184d1e8e6098c268f43304c614479d88262ff21d8cb7507611e4e5bb83b08f1f2d345af478b96962d7a3c4cb4d16c11e0e5918b368017002c589441594e60ff21c5c4150716292220aca4514bd0fe669283f8881b348c1fc44059a4a34a21e2cd231a510dd61ba8afc80170dd40058afe873b0f1457443758f06101420a840d06ea0e745584783878a2bb23bcc3c515d50fe669383f88b7734642dd43659a120d923b7cd0706c91c8e682872289a333a426846fd99ce1342221cce5088510d664a8434885f324c217464b9922192c37e8c9c8c97192c654476b985e1da660c870798061c161d98bee88272f042094411977e1042205cbbd081518f65dc84088767001c31e8705176e0ecc5e347058e0e2f5231ec70517c50ec65c383b087ff2e141ff43f397060fca216cb7f07dd001e3b3842d000e2df431e8b8c800f001c5cd476796ce1c2e5a986fb967a1b7659486cb96321a3e582840f95e6101e1c48ae287fb2a241d443898d1a0e24207840715562a1c1fe438987122b52346ca710ab3291452d43a193b20e82222c9d707410fe622283f90dba34ca1fcc3f91a75111622285590dba34c22acc3f91a7113462688cf90df633c2268c5591a01110e2218cf70df633ba221c55919fd10d621a86fd194110d63258cac885f10bc37e8c9e885f192c6554413882610bc1d98bce885f1c1c5ee44138e0a2faa208c41108260ecc5e644138e0e2f6a208c70517d1102e205841107662f2a208c70717b1102e3828be68813102420583b31791102e3838bd688131c145f243b18762102431e8b948813001c5d143ff88860ffc31e8b9287ff001c5d043f3886a0fcc31e8b9087e7001c5cf43ef885e0fbc31e8b8e87df001c5ce43c5878a104c1ba8aaf08150f161c48ad887530ea4208840907fe2ab21d4c38915ad0e861f984d107420fbc1d483c50e151a1e679833319e90abe3e782af1199194e2e585cf0ba21734346866f05a20f8437186870d1d113646e837b08991076000869d0cea194a20bc2e7083a105a10dc56504351b2646c85b50b62207a1fbc8d906f60fda335c0010d9501a646785690d91015e173808300d2015a1abc8dd06c60d5a32bc8dd04220d8c1ab435186a22372271c2e909c51166415882d0cd6195a07cc2e90232042c07c43bb85ce11620a6c14302990ede1dd88ce800b00141db4227844e2372187c30f11b51d9612f893304c10ed623e859707690126024805104b91d8e131890704b916b63cc89670f4105d64698171123e05d22d5c8d10b5a257c2d5476186ae2372040c30d01010d561aa88dc8ebb0d3446e475b86ae237216ec2dd11b116a62d488d08b4f169c46847598b5a234229ec53d119d1d2e000865286db0db443747478fe6235a3a2c82111b11d0e41488d886df0dbc44f4691800a1a4239fc81f11b11cf641388d887330dc41cc40bb8176232a249c4931195124624888ca892b125446545ff8bfe234a22bc30d08ad04462818110835f00040d744038006100a39dc3470fb10b3616688d685670d1c1594519868a146239cc2e700ad02de05b88ca817b02f4465402b85b600aa169c2d311ad0b3e16788d685cb0b9446c42e385c62362170c2e111b10c4e18988da86230c4446d44db85d2136a18ac31511b51cde3fa88d68e6b1fdc46b45398a72233a299c533119d14ee29d88ce8a6b14d446747318ff2235a396c3711161002600488b88c0b181446945a58b4a2342395c7ef11ad033606688cc8197032c4664721869e2372303c17511a505de0bb88d282e705cc46944b7896e2332300c2e7082d12c625888cc897312e446644b3896623322fec60711a512d625a88cc88031804469439b8bfa234a17bc00907350bc617882f711cd0f6646b88510d0219ea1cfc3d9119d0dd62008375151a2a3c5428a83018e1c841ba8a8d018e2a0c5428a8f098623345378a7314ba0e7c52080a114851c8646580e1119a29b45398a5d073e0fd6520847b14850dd639083f514de29b41ba83f514da1cb4390872b073e297c52283f309a20e841f783a90e160f144eb88fd13b11cb61fa8a6d0e42232c52c8a5d0e560e7a1baca5714ba0dd41cf472b9482022c521406f98ce01bc634460391a617fc4bd8602813b079c0f582c2812f027404b82c28e532c042b68b028e4f00241cd40d181a223321dec56507791c9618988da8e171c2c4f543f587ea29da1b2c3651a211c8e1b28d0e8e430fd453c43a18742285a268c4d1144d1c7e46884290e2723442e785a8840f30541038c168e232d3c2e98b508e1f23442e684e70b591aee633876118d118f65c5819b171118ce5ad8b4f12522d4224fcc150dea305a240c62f0bf90fee30685fe8667219c19988d887ef072c17243f1821e0b8a1e3c331061d0eae24d86bb05a10c3e1898935061d0e9646b81bb06c60b321d1c3cf0d79066e31988d3033618f4466439182960524161438f887e12c21c6c5010aad0dde46b831d059909ae16d83c684cf23442d6896f0b51))) (q (ReplayFast.packedGroup 6 0x186c29a49cb99ae26dc66c49c987420ebc20387290059271e1038c0917da2fd24e1c5bb0e4618944e146978b7e25f42de438b8c5a166c1c546938d261a5c16345938b2623424e2c5cf0866170217fc83305fe23624e0c60d11a1002e1d78adf1382002a1d7c8cf075e2342343c68711b5252e6468c8b12961ef446549c39a560fe24e0c39d06e911c623884390c0126fe1978316937b11d41f28892937723640e58445865e0b720bfc17f088a169201dc03b003a00aa4dcc8dd06f619024dbc84510860b424dac8d10b9e0ea40a085c293670a5414d88e69363110421f825c935f2a140708a82935b235c33186c5048e1caa4d5c28b050926a62388475058d19a63d58668911f223c3ad48e5886623921cbc397085617ba4adc85312b621a24d3c8cd05a20f8426049a5919a12fc21984b6877710e41dd486991a21734434485391a21734275868a863f214c18f4621919e2144276850c863f0c7c46b46198c32188429049a38372267a4d0c6bf045a1af20d1c5a5034616a24cfc1c5035d267633a82c686b30dcc1ad83589223126c48882d0877f159427a83be928f126c4a347d7986a313462f87d69337126c16886630d8925164a286c493330ccc37148598de621621dbc8cf0aca139c1db89530a79058e4c381630751265e18c88e69233234c0c7891882c7054c0b184b293231594168498f99a21fd447e898999b633742f58cc91999261e0aa814109650bb646c810705da13724b5c8d10b9e10a41d44937988e160662d8c6e875323442d3896b0b51008624d86b700410e2e21c85bc818f0e2c06383a8888b24dc46843a1888a0e7c1d040bb97ea3022024cb010b022c0a013c0bb016e012401382ca9307335c4228cd884f3319c13c8c6892f732f46664977919a01b40654907871a14044834973964e2cba4b7c01f00e211424b3c1950a09257e2e1818b0b7919a633488c292bb1b8c4c386e490b30f5442c88ee92ab138416340ef91a21734077494f91b2332c2f587ef199e336c47e494d976606f45da494b99160a74646494982fa05ec4734907820a157a3ebc7d70ff21f6464187e1085e241a490c5cb124124ae49588d8928f0b441d58661128b254c361494387d6233249ec4eb10621caa44ec5cd113924de27688ce925f233c0bf868911a103be468817f0d16139c46740ed950a2a0c07680ef059524ae0e482de834b06943454925924a233219dc33b05ed24960ca80ca92431744474491f98be31ca48ec8db03d222da48dc8d3032a246608f816e922f0cbc18a41c7838e06ba48ac1910a2d19b624d82d10cda1ba2488c6630d81045629a81150a7524264b58536920f1fbc65a88fd120b3304481cccf19b509f613e82ca91fb1bf422185bb0e460f14312840c91f713b429948f9828623244b1814c91ef173c16848f5832e239a479c51b0a3e0b1a478cb2f1685208e41188da91df1afc4c186c091db236c19888ba91d70fac32748e58b9e170a471c4290e8123862e784370b85237e46687cd119a10fc1f584b0853f232c1e986bf116a04bc4ad829e91ab107c30043c9879209aa464c4f50b9a1712463c1ab03261712462c66711871af408b86c4916f22dc46d48c187ae214435e48bf86520c5a45ec8cb0f720f5c465842b0c36124a45dc8db023e15ba45cc8d302f6061c0b948b7823e0ce42b7414d89ea053245ac12f022e12520abc5a502ae1a2a398c8d7104a1cc2459c60d0be51ed630688950c111ea63d487b5090922c619983390dbd22be0968532915b0b1c293826a9153051c0a287fe913f17142e184f50866126a44ec4f90b89226e30687fd8a3a18222ebc6650e5503ce24d85d70ff903c607980f111cd22661e6826a8a4f14a429382c6912f0a9404482848c8f19f425a812f1049082632388d8830b1b7c3718209030922562928523058d224e1e7826a90ff235c43d86670e8d138e29184e28c9313e4324487d85a2126c33786e88e63235c39887350cc613ac168486f8e6a08c433d486d8d6e126c434c4eb0b4d212e3ed87dd058d212632e874a907f047c467860d070617f2416c31d104520a621985cf104f171c4ba85c2883b1f6c20e4825905e20c4168465f872e232a20ec65f0839208e1888921062920860da81ae903f07240d746418c82237240ec0530eb9206e46e83810eba20160a381450585200e0dc81ae8d03027c152828485bf0b7c46c436b8d020dac46b48018066048401547ff83da07bc16147fd8a42175424d47f998e612223fbc8d30a3a1834302439b91a614a423f839a8f6f016c05d4409881231723b5cc4318b91da66218c568ecf306c618470b800e3012383cbf1180918f65f88c0a885b10b431e470596aa2da237dcb5516dd1b762688b3e8d972cac59f468f96562d12207c40f16350e261c48afa8d1b2b9457d461d87122bd22f8cae515e91026204876b188910261f7876918650fbe1d9870718390ece0038705180d001e1d983ef0812001c5dd43b387662fca1f7c55907de1d9c5c045598ab21c2c5b5455989fa1bec5ab44fd89a21b745a044d189a21b2c59644d1881e1a3c58e440f880e103c58444078712101c57b43a785ce004c22383a687130ff41c48ae687f7047c469812307f6233a20ac5270fba0ba427e84e50be10dc630e83710f6e215c43c88b0872b225c44a43939152224a1a1c3950685) (q (ReplayFast.packedGroup 6 0x159428c433d91b20cf425744cd91ba0d541b144c7898e1334064494d96f6187c5bc4375929a0dd44918af886eb0dd4587492396022c0c4918af0949f30b4615821285df335c1778cd89133119444c4a4d91ae13b433389db8e56265433d45d791ae21ec2e785cd104a175c168428f8c5618d44ed88d2825b04b41684287850a0a3c14388e6895f23641be84ae874f1d2c1d3474791ae1d1c4c2873488e711bc23982c693b7027c4664929823e05e248ac887001121b648a88d290230fac3f4480d8cba23023f4c63507191e3e438836e8f131e3c3c48b4f16a22d1c4948b3a8a130d8c3b04495892a055424940f39052129424d80f309f21714408880d0a111f8643688d0886b10d43f4440b886a1f821f9c3f3081525361ba8b108fd3276c3f4442d93b6330a209c42d18d63202208c411129a104c5ff49dd88222fea217c41117f110b621689dc814b321421740a38146029222fc08b08be233223dc08b08f6233230fc8cf0c3e234223cc08b08f22332509c09d14260b0a47cc59311f111b63dc846c937b147c4de496d815625b2435c86b0629256e4ad88d0949722cc469480183c62002416c8db03be20b21f8c8d906fa0fc21d3c00d074d283e0ee89e28bc7335c66c85e3141d0bbe18582ee9493083c0dc866a82ef05dc4694a478b22106c2188600883b1c5420e468d875e1a32522c19b0c5a05ca3dbc7b71195267e2c8899e9227066c0c88696819b233400f8913019911b6215846c8e830f4c361446d8cce21ec3a040938f3e1614282846d0126232a51fc8db08a628f618e83109477320c2174045808a00aa05ec8cb006602f2052c0a5058528e62b4855c8ac304b4081856092fb23444be85a482ff234430f84ed12fa05fa4cfc423133d28de15382848143025404d82c28117022c05088ca946b199c46048ff919a034447f801e8c97192c3f04a338b162362518cc6f1323277463f842c907b20f466c42239602088c58149818ad226420d4c59b0b320b1a073c1a905a1006e00d8019150a2a0c07680e71196130c46645ff880226042ff4a2f8bd6032446c4a2d982a1bd460b4a2b821a0b4249ccc151272305a0ffc69b03fd0d5646e8721127e0d52514c7c9144f0fac3714a25919a1f2425845c38b8625c42e049d193a211b452180c714de29b4261808714ae0ff24e8c8cb14b2022c52189d09447118c20f8591133d25f64be85a2939b2cec3888b4316b124ce46783d713990b8646c833105c224cc1714a21919629644e84a1f888624164ed8904943b1f244664a1b91a2186c3874a1991a217341d44a178e361c74163499f8e3a10f430041b5842e06d40e9899e942b049c00681e300662842178c0dd01be0bc422849978636265a319cb5d0c662cec5a1417782ee243c0b74a138386083c4014a118586023401543cb87d2147c135c3cb04d5283e17d88e6941b232c3d883d709291ce604a8738860f335c66c8301060d13be27788ce8e7301ac39c474b8106021416142ef85de0c2446c82cb10721d2a505c9db19812826308884d0e5924b6496823685c7236419882e290670bf441988d8940f11fc23e82c6921b032c48680cc93f7234c23f89fa940b18342d24a03839a1d8a498c25f12620972480c23b120208d24fdc07f00f627ec4694a0180da097a4ffc60f11a1197e307842b0925017602e865e93fb26dc00182ca87370e6c46949fb8c1a22542ff410b82160b724fcc9e5003d1d2e00182d08cef19dc3a549f78f82193a424c699109127d60ab89b68fef1fdc46949f38a3a14ea283c8cb07ae141a1cdc62b07351fde31587f68117022c23d88cc93e3127c60f48bf863222fa4f7c8dd0286113a4f6c20d01220a8c4d549eb855601b412c4499897e126225cc8cd096a258425c49e98d2a1ec43cd49e787d612d24f2c0dd01be239a4f1c20f03922082039c07305952786467831d11ae13b442a853493bf18bc44d434f91ba0d8c1a7429d85160a7434a858493a3031c1fe89af14d926764ce8508931f235c32e83d8929f1f2423b879692970d1416848fd8112027c46580a10bf91a1e47e8687131d23f646b868719a21fd44e888fc8faf1a1c4a58caf184a30dc60f87d68fb31a1c4a747798d0e23f2325c94b0fb110b64a5864a875f0ebc3bc43a1929a10b2003c3af129a0e840038c0a881725342054411929a10423cec94d0f390e761d7839c87130e841d7838886eb0ebc1ba43b3875e25341d083b28e170e841d7894d0e151b761d783a10db913f61d783a109f90fbe1d083af129a0fbc618461d87420ebc30e4559875e0e842ac440f875e0e842074407875e0e8420343fd875e0e841fe40c7875e0e8406344d1875e0e842688b448f07002c3c14409875e25341d084088dfb1a1c37e43658d0e0d923b7c6870edd110e34384428fd332bc3f447e1995e1f82217c94b085d10d64a58c89086927766578cb293b732bc65a411d8392096208cc119023a0b0a240c48111a527660928127058525b646680b107be13022f2c8cf00d20f442b4896c8bc317942f082d093af23442c689d58b9e099a433c8d905a22094337850e8a23219c2b741cd839a14424e9c8cd011203424b6c96d0a6d078646d8339024215ba0edc1db03c20b0a261ca8509862a0a49bcc3f091224da0c7c8d3023e063c0bb49d199b633742c58ccb1999273e46783cb139b) (ReplayFast.packedGroup 6 0x250624d8a288aeb1d8c13189b1055e15d2236c94108d903a654280e915052b5e1558ad695db198437686c295d720a444e82d08d9b258406a430999ae3364064830b06121b32574c8d302ee05cc0478390921b2434466497f92fe2332486c06d033a2432433c0d7016202fc4334ae7885a333a0eac2a303aa0a124f8c9f115512b9660486d495672acc46647d79802127c3eb4ae382722bc2343cc73188e28ec62d843514621a1a56ecb7107fd2b6e66b883319b104761bd82c30896047256ccb0b15492b5e1108ad688e3108c23846d5983e2aa220bc431082d0f0e3d58a07078516462f8802c87e710bc1f986d488e316442384ad780d6096256acac519b1146627c883109d6173428c4ad3805a2cc2568c02d0d9509d66338c6904f209d23b8cbf7181109d63b88274959f307c5548c468faf30243eb49c39416340c4e14acd98b628c2565cb6d07e52b260168b311685270e6678cdb0886270a563c1c3035d15660518178874315641d049038fde282c3bcc9030ef12b16184830b05952b0e1e986be958318ac1df44e98aca13a429c481f843e207a400cc4918b6122463745df80ca23fa042c041010a2002254c5df09510a3627385aa850b08741468091050925fe036890c90f321e443988e88903224c16344018c5e12044bf84008ecf1c1c3b34abf8b1e164416346658cca1fea55ec90d11992aee46e8215150d1b6e468887b0db518c6318800882df164c0b744b7919a1f3421f84b6957308741468896956f13ec26d444f843a113a29ec8cf0aca139c29e4ab5833605da558cab111a12ace4f280c4956321ec557c4ed12f92a4e4ba8a92955b1f243cf4aab91ba0dec40f8aa187221d72549c0b1017e293a548c9a5134d298e05889a6949f23644128743041219bc27c82d0906f13e4104402b95420b4200ec01d00551c2e385876680631f240184835906a20dc474468587d61a124e4c467079a124a3fac6e512ae1ba21ddc59107751cfe41c82d08e47173c2e689210df20b422dbc5b90b6e1cfa312c7230c491b565278a930da91f6654987f48d0f2a4c21686870fb2298a4a6ca930d0d1f5e5278a930fad022e548808b13911de654987788ecf293c3b340079522022c4a680068f9f293c3e74515949e14521c4c08b07111c2e0458a910e151b760458a910db913f60458a9109f91876045861c8ab3022c5488558881f022c548840e818f022c063402d952200b2268ca91011613423c1ca910f05002e548800b16462ce2204ca4f1522022c4a684088b772a4c2dd462595261892554ca4f18692a9e5488b20954b2a4458f4aa3949e30da550c66f10fa255c3724a9f8f9a0f9c36f43ef84ce0fba54ec8dd06b60dcc3ad45dd85a60b543ad44a98bba12a4290402b806e00aa54dc8dd0eb6249c3904a5b88b6126424e48f78b9a23da1f7c5a90b560dac52d43b39522293c04583b30ece24e41f749c395261dbc4e14a4b8b2e292a4efc59713bd1bee37d83f295331f2445942f7919a1f244f342a985520bda54bc43915152a5633e8184927324e46004a9395262364689888d1a292a4e68983871a2918ce5a486328a5f234437686f309361094297846188c2254422a41a583560692297c5a50a5e16a2548cb150b262c5a547c8dd042a0d3a546ca0b199d2a2e34e869f058d101e05f80b1104a20e446b831d080d290e46e838106a100d614c803486ef235c0dd83768e0b1c141d041fb91ae06ec1b182d2806b00d40fd4a4188ce1a7c1e54a218cde1b92485c2611216098a203c36303760b4a1fec08b119a29bc4d7840687eb022c1fe8a208117290452183f501162332544c42f18192a1e1b1834f124e1d6a540cb650bea2d8a2cbc5950b2e0b1a1fec3fd018e130c53749eb8b261c824dec69b1379252e21f87568edb236c18e8314821723640e5810a844b046c090822484eb09d43b6894a870b072c1c289ea8ecb09b4032876492770fcc5ac8b6c8bab175428c425b84b224ec12d404f8466013c11d43f3929a0fca1d0c94d07410ffe4a683fe8f2725343c943b1929a0ec21d9c94d07651c2e4a6870a87df25341f74a7f91ae0d8c1694a7d8396176a4a5c94b05952666197899894f7233404380e101a106fe10781bf035d29e618e831694ef097c12e82af039a1ba23faccc911b210b466786870fea32f43bc8cbb0b16336a53ac091013e232c22f88de94e723640e583f700be0b720c2c7c9030929c631a850108661a5a535c289041a0a12534c31f1342299e1eb88ce9473232c3dc83d7092524160f487bb867218e236acbf5181e1b543d08c370f76312c3e88c5f0c9631cc3f78a3b120a1de24b9cb5b0c661c444b9491991a21adc2d5457b86f615ea477c8cd008e03121d5c49b07560f54477483390660bfc165490f87c628e22f0c5e111a1063e469818f121e2462532c62b03520b1c27d85c68b132c042c48b028dff305437f8c1694c732e465e4a618a3a233a4fec2ff13f9039e08a80e70a75237e46f86351199297e34f83e90dbd297646c873f132a1d12459c7ab0d2a16123fbc58d11a618ac3fb89691165254e29e89530a75296e16684ef89de23422adc3e30ad2156a52ac05d0b4d27f641989fc85cb017c1724a5391ae0ddc18e806180c20b4a21dc43b09610f961f287e8888b111446c44d78f82135a33fcc150cfe305a528c4e70b9a)))) (q (q (ReplayFast.packedGroup 6 0x1b1208dc8d1054e018c0f5809d11ba112c5bc81e70b1a18344b4811b119a011c155874b00d6230a08dc58d0c1a237431685fd07220d3a031c8d111ba018c08d8b78854f234430688dd00c6235c55884ed10f610ac465811b0d42075c3d58851118a0a9a08dc58d0c1a0ce458e81e10ade046c5ba844b119a2b1c37ac04705561bd2535c1491631230e4928a6a824323442c6860d112a196c46186bd02421b12535c5fd03362af23bec9810ac50a9e4d68b1e85471a843d5858483cb15a429c409791ba1df43c8896903d20ce458e8a790ade046c15388cb0c262bd40f282a3012e2dd44684097919a025c53541e5867207a42b7822500c6079257ac8cb14720f5c50684270c8a14dc096c9a102590a9e0f483390ade2c7457a8047054e2d5c468860d0b1a2dd437a4b57844a018c0f24af583d20ce42b788cd16ea234251ac7b9146929e618f8314949b21ec33445ab91a2139c29d81a70b55273e2738b1e91c710ac36d469b939e0b1a031c06311b919a646b8851149914b608f831685f70bec17a88e687471a6c1d143f38f3a0fca162caf50195018e28e8062824314b42d58b1f0e062482031c0630d42075c09088d116f207ac033860d0b1a19a4466804705561bd40f580670ace0b141aa839109c51bd646688551622066c0358abc8cd3163423b8b750c5a17f41c88567058a0d52090c7ab11a2183446b887b09da21444d68669163d039e38688e280c723440de806306722df4468406381ce2d5c2c688cd0556011c19c8b1d0c1a21540cd806300d62af45bc4063824206f419c8b1114f2018c37a4b57867218e237ac7ab0de9215608f8b57107d039e19c8b1d11a2183446b8b7b10aa21ec27683f70e56210c2c6896b01cd2df65ba863896f7235c42a887b09da276a4cfc47d133d2de6465842b0a0d2dd623b8b7496ef0c7c18a4b758b1a18b441f4b1182422c4237ac2030d2a1bd44a24a7391b20dec5394b59919a011c0ce8b5896e7338c2214b71820e0b8a41ec83d19ad23060ff88c096df0de44734b6d91b20dec4dd42a986f20aa25b5c68d0e522b621c7c62d071d042e46c837b0215215642a831496b32334155897e963b0e0c2b74a79836e29e4588c11b058525d65928b2f163a23423a1cb5907fd143e3a189750a1d1f5e2178b1088cb303423244db815613ac26d446598a61f5a1e6c8cb08ca0f32548c8cd0c5a2a425aec8cb0f722d7259cc6950b1a2ce2199c33311b50ff64658a5907f92da661187ce96cf1c1438888d096c3234436e87110e091f5e5f6849f17ea308c3e787d696bf199c35e46c78cce1b1a0f2c1e5158d2d7648b80ce8ecf300424f87668def1bdc3914b5792d2181255cc1df15712d5659789cc96a71f0c44486370011250e4a18a24943b021c50e44058866171a1fcc40507f124a62258aaa850707b4141839112512d36469860f08d22c625a5c5930eb92ca624d8b289643052c5904b4586d62a6a58bc62b0b1a2c5a5a0c6a106212cfe21c84b091d71f3447546fb8e221bea59ec3ff082122661f4889896731f243168829166d008e23b8022966f126c43e83e10949029663780a4965b20040524a95919a18bc3e48a94946f022451b4b2b93ba303202bc14700ad2ca61f186e4962f13d42e68b16964714842ed4b218292114a471c75f11c519b624d866d07c6257248ac1a705a11f2e45187cb1229258e4b185c69093212c42482c695ff102c57f473d904a212c39e4a0184220e045004a1d88f62872556c45d1559287650e879e963f163447b85aa89bf19e43e0841509bd2c763478af28107149c04182c689bf297c163408387d218ac1c6401f919a020c00f44db8b1a23dc2d7440d89be136a1e2c3c508192a4e46c85011609219e46c8a9310cd2c6e27b87449633234c2c6862b0bf919c63388a5c95ff029457f4a97919a2a5c5124b178b8e258c4644b15939a2b2a1e6c8cb0f720f3432f4b13818e17c2588cc0d161f308c5344a85843a2c3a343cc0d18461f3c3e8868695072a140788a82961f0dec3ae4687981229a436a8c5f0d0d2c363e088b2803f01ac00f4b0591b2222c33c8a5c954f073452e4aa598c231ca551c1cd05bd2a1e66b89fd19b1285659283b281f3052407c43a7802600541d347938022003c50a44118f2610421d8c3b108211e763c9879c8b770ec43ce44058b7610121e2c5bb07891f3e55187ce94ef2a8c6264a699546312a1bac375154d0ffe5b983fe93a72c34552488d870e223446c452f8a5e232a4e4cb0511b900c63d88030926324c453b45098a122372200c40111a513a627488ce922f27244654905950e23723fbc91711b5166618e8a6888e3241446d43bb8e2e11c20dfc41f077506c60d881be89c71fdc46944dd89ba2362182c5990fba13fc27140ff89de03fa181c303060a114241ac8cd13ca274a2cec59b087a18ac2ce43f396e22db41ff83f287930f6c1e44461906a336222cc8cb08b22094213846095ab2b5466b4af7911618ac57b4b0b8c562c262c68608910b22143184b0796b21bea32fc65f11952c161b184471535163e27f858f0b812c0e1b1835495ff332446c88d71972162c48147798fde1de2016c02d0d1d2bf63e08a5e95f7222c21f863515ef140434b45818b02029209cc13b0272031201bc03705952aa66108aa895eb066c3024af38e222d62577c36d09e1) (q (ReplayFast.packedGroup 6 0xbe44f24b1b888201b40c5c8cd0c5e11dc4a141838306062a349c19f034e16ba294c2c70d2614a2584c3830add2b1e4c286be8317062c3454aa38dce129455144b58cfa12d455bc12f05a12ad64798ab692f313b43964965832a047c043817d02f11eee0eb87ba8573333c3f882b8918725e429945c7919a1f341c743f791b20cbc1fb45c5836e2b1a1e1c0cf07850d361bd834c82a717140a985bc8b7f171c58485be9127232c45e861b08562594248483b879e230a384c8cf07ae18822aec07b03fe224a1edc56907b615722bcc83b16350db6384857906d91c063808ab50d2d2e6646d809d116d1d7e21b875f0ead0086414889d004200aa59ccb390c5a22725cbc8db013a15ba5aac8d9111619e43a24045811e00cc022450f8a1e2362181c30313c925fe0a188d1164a2d5213cc17d073109a627d862b11ee258a037c06f000609e20e0c1c104d209720c8c19112fd14160cd862b0a092e5618f83330625034e446837b01a61a5a5c9c8e109352e4644686228a27285c33b42ed91ba0e441a742cb91b20cc417688cd0a260b2c2288b8f807a03125c6c36b0eb52e165c288dc8e4f0ab439348e786560cdc4734b8b91a210944eb4b898de612925c3c5010ef92e160f681ef072228724d5c19504220a9414189aa970708545264a7d839a29f25c0c8cd033610fc2584b7f86661b7a5bec991091231ba5bdc20d1355224e292889284cb072c155826496e3114c549457b911a0dec2bd820896df131c2304b6b911a0dec52e487588d2228c3e389e88e5b233c44a853483d718ac2f941e191b607ac0f046158f7221d442686150e592d7e46d833106252d6603188ce96af08943264b49842a187209ec19d008e04f2594c41f058d25464a886c4897f0dcc5b7445b87ea1642045c08b119d109e22d84270f7212fc58fc3d70c261272448c49b09491bee1ba8adf07390e1e46c838711210c8e18f8322806f00dc46645ff83fe1bea268c5ff11a10a0e0f78282881f103c2684045802201122d5c5ab119d2a160558b2889b7035c26d4899963e234233bc7db0ced06ae0c981aa871f0e3c46645298a52226249ec93d11ad287654288dc910b024450e486390c622121a0c3330681188e46e86230eb9015e10c805680cb016c032496392c61712335c21f0cd509e613c8c66873f2dac46740b7873e02da58cc1c108a1206e46d81ef03da0a0440d4b0d8a422bd627884a490bb317c36a8af48d73223435c436d90ba0db257accb915e92c262c9888d0eb92bfe588864c95eb314c3fc893715fd2bce4ec856e8d5f1a84529427d8d5e126c355849484f331a413c827c8e271c4c4684ad7919e13844994aaf8d6e170a4a8c9510d811c4e21287128e73016439c4a9391b60c744114861835e0b0a02bc05900ad1f2e31688610f9529e6490858d104d048609088d094d7005c008844b07020962529c31f062129361b58a9a94732b6439488ce946f0e0c18849418d2a25022c8caf1119e2b7c3948590944b027432a42e585ca0b7233bc65d0ced2706199876c92e7233406f82a101a11c0e35d8c3e80e323644328a5c806f01c401b870284bf0abc3e0825e85972364165824d16e1142e3e0850a92df01744e085a4925b235c0dd8a5291eb23343a582c300820312381c96f11990e9e03583a68e0318b434b41a582ae069416843ad8d2a0eaa08cc7030e020eb2022c119008901464968234809b2cbc5a48972809723644328a92807f00fc0668051009a08d201fc03f009608d23b3c8d10c362aba37dc2c71352224a040c20f03921d8a032c26d00ca036404046db919a18d422e83eb144913461fa83af15f22b6459884d115e6234215cccdb08860ae2334c8cf0a3a0eda322c3d710a214fa30ec28b146d119660089dd08c9182637987408bff13f437d45df92ea0ffa2d6c8cd01b2177a230c46119ad14ee4668a6f135e1872175c8db06620c4a162cbed0ecd0ae63b7862507890a8e39488ce849712b4480410b8cf21f3436f40798d3a281a031c8dd0db6075c46881e916f2018c35087ab00f216b43cc860d06e2042c15184790b1a0bac32d89450a3a092c5ac858d119a011c15782c50882140431588270b7a0ae438143fb949a235a03cc6db0e2e1c5444a87190216018c4688b790c1a079c0f583390b1a0bac1fd85ff0a7618241c88721119a066c3ae836b00f2021c47782a90cd2037406f899706250bae23b82eb08ee2334023847d08f2225450382c505d21912175c2ab1199042e46c86db03d223445bc87ab0d42018c19c88dd11ea0a8c2d682af119a011c51c8a7307ee042c175809d08a2007a381c9210e060eb251cc8d10db6075c3d586a10c1a235c276887b10a223144d68b1e91eb2364468860d0db6018c19c870d0e2a1c5c44a810b06f6072c04e8ad7119a231e23b853a918721445af464580d60272248c8cb0f720f5c2484421884228e2166c64505a1018603082cc8deb1c3458642c5924a0b1236dc51d11a21634468860d00c622dc31586048a7718b458442a78a2a1f420d5c1ab12c6231a090c4230db5046e30684ed0a75025e0c388f480c7234430683390b1a018c0f38b79012e0c7c189838316ea1bd446640978a3a237404b82a711a218344b48a6b06aa0d8a04bc09700c6075c3d586a11146228404e82e70236149429188950242033c32d82a30496) (ReplayFast.packedGroup 6 0x32f44a646479196109428346198a0614045b64609919611a432f44e591ae139443f46078ab625c448745ff919e01fc03d8851079e1cb22f8c61f0c1a181a2f0c31f063a235c467861b11f5166e06b85e08af7234430d86888573282c15c426184c21d8c220888d0b7915d6578872907fd13160268adc88af131422b4573964a01322b1cbb711b114be15787c91579116e22d81f311ae234430787088a530dac1aa445b811e232c04387c911990cfe22d86ca85530cfc15444f7802e004422644db8cf2219452f44d384220b0c1c8873889831e843d18939181912664f388cc891b2c94026448791b2222c3388ba289072194408447991b60ce45cb447387ea17c222ac60f085621ec26d42f18d72214a14ac6b911c909ee02d827b052a08e2170c2f105c20b7c0838b18889f126c561899a87a7182437983d3158d10664698b6512fe2b2a1ffcaf915b10fce4668473167e0b1a1e5c0cf11650e2e56e83ff12fe2d8a1c4c0c312010bde0ee81ae851f0ccc584425d9036225a115c62b0ff9084e4658499090507064ed88d6833f23741bd865682cf075c506413f8c6a10fc34b40a3968e2d6a050c8dd06f608443b0409589ea2942012c8d911ba1bec0058d0316ca234c46d8ce302d62cec04a8c5306f62ecc244821102da1d6c0a4803902ce234459288d7197228943888b330f162d1c5ad80a308f627441d7813f11a6236446d88dd1766052423d821106f61d6c1b5816d11ae164c4ad8025010e023446686db141e1a5431a87c908661ec417b89a70936123433186c2804b237446988db11b202545d9859304220dec3ad836b02da235c4ad8167029200e451280a308f631ec600802511ba1bec00588d311b2236c0b58b3b11a21c443c58b2516662d1c5ad8b6515ba10440b68cb911ae08441bd875b0912314c50781c90d2a2fb43d8849f085e1e941c58c3f045602040cf825c804b0b0c0508025119a1b6c2f38433128104fe4658a59010e02344668a6d0002283c0e4863507d61f245f68943088210e44d881c1045630fc09f897f119e28e447985ff071213ec07684d305c9067e22086da814723745d9814904220dec3ad8091013e2e1414780a31196233440f81c907d608a42ba409591a6025446e816711b20dec311409591a629d446e821111a6236446e88db08f6067c46f8087012a232c5d68213144a05245d9421391a623640b586950f822ecc46588d111ba164c10988830e9a222435c85db0c32256c29742138b2623443a7875104250e2e6068c2314d214543e9864b1196338c6658d0318be31cc51d8a0b119e1de4428861b07ae335c66c829f092a26da109caaf0bb50826600849f15c9067e46c88d702db237410889b882d723740a184f2827f2b2c5fa85bb15ba10bc6008c0d0f42332c63d847b07e61a1c33e86ff1395023e46e81f311ae05ac23c8bbf11b2023c048809f089e087446588cd0eba18bc28089a5111a25b41c5882504121f743ed8528811f2efc46c8bb503e605ac23c88650cde023c36c813f010e2334317867d0a021df4467413f8da6236433a835506d6235c46583cb119d023e5da8bbf11b219d40b581f311ae11e434a808f119604fc0b68419176218ac280859b0862054c300888d04261d720b6c8cb0a521054468413f8d2a023c4658bb5177e2364337867502d60d541b581f311ae04fc04d816d08aa11e40b581f311ae2efc46c8bb50cea19bc465809b02da0b441f184a5025e045c0cf43cb87962ebc18282c688ab01ec468860f0b2e107c27585a4833f232c4ff848708a905b60b688310af614a20b6c2d107c6126c252413f8d2a023c4658bb5177e236433788650cea05ac1aa836b03e6235c0b68479119a15cc31783eb144e130432384f7027e158c0cf81a70d5a04dc09985a68d5b2e844178528811f2ed45df88d90cde219433a81f311ae05ac23c808f010e233431783eb144e250c25a864709ee15ec09f88cd144e0fac3178563034e188c5d8888d0716227c45685f50d5a1e6a09fc5f90a4e04fc3cb477d8a3a1df25dfc16b1765298e0538a62977b1eb45ddc42b09392ee6446889c8c2b228430a4a638156298a42ecc3f18a62fb424f8bf518463024534885c976f2094287434d869a23725dac16b11ba2edc0b588dd03e6235c4328bb5127e188a5dbc8d906f6188a5dac8dd0eba14045b54bb391ba0dec3114bb191ba27bc49f8622952f070c4104a91919a18b454b482f8af620bc4188a90975f184c468859709da107c2d2457b91ba0ba43ee844b0af61d72227c44f11b92e261f08b8897572eac0b588dd06f6188a5d6c7b109ad2e6e5cd88ce975707cc02588d6975304343744ba791b60cbc0f4856e974b183c5c54ba385a223dc21b85c892bf18b421f895e9743235c16d80251096294c39a44f391ba0df4311440d89e61032289c2c703fe144a4c9c66305a11e663cd89930f3114fe276853e973f12b40284a9587d62a5226cc7b909b12e7619983129267233c44a885109da24ca581cb0311b9283618e89be8a6f0c7419c8316859b233c2918ad683e705ac46e8211069d04b63d888cf07ae18345068507092a107c096869903e6268414f85f9059904b63d888cf07ae1834396889509ce138429b81ff02592e6e1eb8534947b28f446d42f990a21caa179c8cf0c1a1882090c8d10c1a0482178c2f105e6))) (q (ReplayFast.packedGroup 6 0x2b4201bc037176505161e7890e81031bdc47b406d8cce1eac36240378b261f6c3ee8a0711ba205c40c8813101e242c1be88d100da051c1da8211006e1f0438e860111aa1d5c02e815d119609bc14e8265046e17bc11c836b037a097434a84d70e9e176c355893c806f204c40c88dd0b26242c0a1814711a2020448881450fb61f745038229101e205c4098819121623744688211070a1a541de806d06fa1f6c3ee8a0711462284526836f055e1f2412f87810eca09bc30088d50836232c3a58037068a0b4424d800486df234437484a906de1834467436f89be2342114c6030c1a233a040c8dd04220e1403688d106fa1f6c3ee8a07102e204c407899503921a545358081055e09bc37486f10452228c4508a4d09520dbc2c2860b09bf099c345841b09d619c2114c6e90dde180c31886110c16206c254878e828f204c40c8593121601b446e88d1028a051c40b880f10960b6c488844b0b921f6c03688dd06fa236c40784df0cd609941148a9a8b930e1408e42d98f821c743cb426385ae188c46d832f11ba205c40c88130fba203c3ed89950b26098c469890b11a20b6435288eb119a23442c987dd0fb61f0426d8a0709be285c46a85c88d4b1f0434a84db140e137c1de86e9142e1804376879f08360b440b682110d4a1aac2758a4d0e550b6613188d311b60cbc16b88dd102e2064409880f132a1a541de82d88b930974465411d85b6297c157811c85b31a542c9862b0b7a172458d88d111ee1adc10886871261098e2c988db065e0b6416b88dd102e2064409880f132a050c46885c101aa1adc2e7874f0d2a1e6c1de82af05a21a1c10882628e9f1f043a749118b2620141c888d3121718ac2de48fb91a210ac43d87668bab1a840eb87c10ea115f6418857d0ba9238e1eb87b10d7d01ce0fd806100e5230e5a18742913f233423b8942818f031c56c89d312462c4a42ac8df15f2274c2ba8ae1162513163c184c490231a3c3658789116623ea3fdcc2514d11f3e6128a768f7730943e747a3984629da260c9dd09811c9e4ee8c0e885f10bc2604707885e303a37dc6fb16651b6e37d8b3480171bec005437586ea2cca365c37516691a3e1ba800a8117022c34746b581161b2a346c08b16610fd61fa868c875f0fd41d740c7818e1a32160c8510ff50af628e87a284c3242c130412d825a232a091c12310a90aee15e82bb0582148434a89448d472afc36d469980f62eba29bc1d70a6d01e603c8a908bbf2dc446d45c59496234a134c59504d1134651288da881f103c268459b91c623422c8c31d102115e60f489ec8027052c009407180e223622aec70711b50976106825c8a6b074c2e2419983321c9a226c877141110362bc88d88323064446641d9832a2e02022c1d9008901f603e855c81a70e0406943bd814e2a1204dc09b03c6049c00e439f8fba1032113c0ab0b35061646784e315be0e741ba88cf044e15d444f83bd030a2b7c1ce8375119e089c2ba889f122217a42fc85ed14de0e7c52c83f50b22230c2ef8410877b031c2c888c312ea2cf21cfc7c907d6236c0eb86950cd2233c3d883d713c20e7c3fb849b10d62364375866f0779061634a89110bd2089c33488cf15be0e742ba88db06ea17e42f685350b22031c1fa8a6f14b20fac3e487b107ae0e7c0c2867111b224dc0b48127024a113229ac89f1186177c208439f817e1a62113c91111b617d446e811f044e23341cf8a93063a1eec0f181dd16be0c3c1c888d90666188c446838116710e7e11388cd1222236c08f88cf0bd217e446b84ed10a214d435186b3073e236c0eb88b6873f24dc514422792222b7c1ce83750016233c2f485f911ba2c945998789044e236c0428a9303ba1bfc176422791ae13b44288b9b0a6a296435a83f5073e2cbc0268411167a0e2c4e686ff11ae2144276822711b207041b5872092872a54466493786660c3a488c91114b20fd41d7837515be0e7c44f89430b1a24da4a1c8cd14de26bc04588c312ea2cf249bc8cf0c5e11dc44d40238d2a1eac0678022811f1f240474911919e11a4307858d04551fee27688250cce21ec3fd471b8a3a260429f4699884a296a33bc6990e3619da487c8cf0c1a25e2262c78909890ec637d8b65113e2cd41d88add164a013247dcadd0761131626283b091bf031c1d748c3966a2cc431943bb87761eb40678a8b155922ce59d87110145227e0058b350f11083e1078a968d131a2446747fd892e1ffa366c6cd00410b2e1bd82ca86b3236c1ac87fc89fb13f45b3487f980230244f8485b92a6233a417c865121d206e29088e910b61ba22adc3d50d7d0ef6432855b077a0b42408c31f14ce17623fec8e7132e0c4a0d0c18d0342265a3d1c8650c562e1a041c86501050976145825c8b0b148427886e88253047c094848288a31f142c2424b8422092a05ecc53126d016e465874b08a2016c05e47a18c0a25a42fe479b86660cbc374477d954223723a8cba90dbd1d3e34a866c8e9b23442148ab08e73232c1eb84948e5b163431688288e4b237410e875a8e0f0cc439246ff8422237236dc2c709c22ad2369caf311b501c628080708cab1b5455489390e0d156646d81270ca90cf646c81c50679004e00a80130ab11ab6445894a8d2321444884689918614e2343c6630d2209ba33ec65d058d19c624d84a510ca0f8c43e465f9972) (q (ReplayFast.packedGroup 6 0xa41ab83e10e5a22340ce8aeb015b2ce42cc8b9c8053235c1b184930aaa163446d883f0422236430783ed119e0d5c014888d113a17cc46783d7119a1a543d8860f03e6065406280cb015a08d405981bd025a09f436144938b1a08442aa860f0aa227bc2fe418d919a0a940c6419d91b2155429b84930339053e47b82d1104e10940a78b1e821b0a5c4c2810c8c17195462342cd859a236a2d5c88b1139124e5dc835688e324844b142cd88d220fc238410d821a1d0214bc10d15850a4e307880d112a16aa119c7b1119e24cc166865d1181067646d87b10672159c31c831f119e1a84471859914550636466819d12ed060e56f868c80a7060c0ab82d08053233410888d7063a0d3c5498a9d061e0e940298493005208cc0c68293052e239a2b1c8d90c1e219c2b188f70cea2ca43ac46098e221d0a301c8cf0a9227ca2fac6d50f9d17665c5836b0e6117260f389a2809f06ec1b1804e80b30a6402c82328aaf2cac2ab427197ea09c22dac14b08a500b6569802c8b67233c44a869a8ac711142b140fd820a03f429945b186f61d6a138c72704e113663dc84d880730904368402984220d8c1ab834f0bbe00e401480cb00a10a260ef82890d010f1e1e388da819708fc12180ca81c31eb4234860f01c21822081c10301fa13622d5c4ed0c89161642888e289d723741bd875a898f13ac3a343978b620e5a11dc1bb06c608ea249c45300520d3a1cbc8d90b6a23dc3378a5c815b183c0f983970bde03140568492846706ec1b18232893318bc24c40e181c22ef2230c4c7145e133c2304557961e271c3fd42b998be1f4c639864b14760ae229fc6750ea110064698477080108d611d8901046a232c02e87bd0c1e124a1aec37306ba1d82274c8b3164e013226fcbf50e0d13663078bba89af0d8c54d40f787da03da222cba511a110f6467898105a20f5434442f985f2235a218c36b01410fd61fa88ce881b147456043f58c1a19a21f4c31f05d50f960a589d8805f1ce401743db97ee18f21e7c8d3010e259a1dec36b0e410e6e4d780e50e862d0c56f868c870b335c4208cd886ef314c400436f835e15d457043458e520b0e5898ad0853b2bc442a4271961e1fec132c9391811011602282c284c70ccc18a425f8c3e18340b8425b83fe136416342598286290a11bc6ff0699086e46b84ed10ee213c0e041c989de13b446b836306ed071646d87ff0c99036e46680db171d06d646c8745081a1cfa0d9c73d11b106be1fa8ad913a6248c239406f85fe01ba09bc8d10e2224ea08ec36b06a503ee2d5815705a22094332406f932201bc63740e595be031a071cadf0d6900de0e28444802f234400ac01511ba084446e8037087a0dec2188133026e038c2208817101e26543ad836b0d2a03ea00ac8dd0fba1f6c42582db002a005c00a884b035e00dc3ed88db11ba2bfc47681b5119e234c072858d06f608843ad836b0365005e04188d307220dec31140159096038c01b844111ba205c4078017002a2bf408e41b5904623b418f890f11a506be35080e3006e110446e881710261f7440787db132a06bc1bd821117661d6c2c9836b11a206d41bd86a1088204cc21880fa836b212c16d8a5f07d20abc3e387bf0dca09640e488050722234c1cd8a070dae22b445081170e4503ee43483bd0fc203ea0d7c43d15fa212a07dc9310d0e0b4207bc0470aad038e5d988d101c600dc46e844101ee03ec21e884b05b6236c3ed88cf028a13b442888d30722079c0e282171346086c0d741b391a613b430688950bfa16cc34540e3919e1f8c3f28593006e237422080f701f610f442582db11b61f743ed80e30d42079c0eb83910746234446983cf0f4e1ebc43889fb0c1a281c44a86c1114617f40d9853e81c700dc46e844101ee03ec21e884b0fb608dc46e8037088203dc07d843d10960b6c46d832f16121f8c21b88190fba203c1c888ed036a0f6c07181ff079e1a4211bc8d1028a234a0d9c271036623a207dc37b0556072c12d40f7919a03ec07b87db0fba26a4469862f119e171446840fb919a03dc469807b0fb6051446840f7806e236c46e88171026203c07b8439006d03de42582db046e097c35080fb01ee23b43f4425f86f6097c46e821084bf1d744f7877d0f92164c46889610866227412f81e7166d097e4768b0907c9051646788510289038e07188ce843706f40e040e389d2038c10d4237865e1f2452f41f58eb623441b584ed1409062e0de81f5079e1762094c5ed0bea16f208dc11b119d00de01b88cd0f92098c46d88dd102e2064409880f1766164c4688129006e062a094c8d302d6052c0a485c1138a0354094856f09a21a843a8802b8d6e00aa114c61b0e1106b61e78620806f23741bd86230452212c173803711a6098c46e88191026164c0a181490b82234434b81ad0b9e17442e682370d6e1a5446980a106d6067c17388cf11b6237440b880f132a13b442881c1037a198c16883d50d7e1ebc12f809d0dca1d440828aee84bf207c369423791b60c3c22989d913c508a646e837b006e234c13188171032204c407899505b61a7c11487c1046e164c0a5814302920e442e088d1089607243b185cd0b9e236c35b868705a20f74372809d17322c2441788ce846f23741bd862284531a7c46e837b0c4623742c981430b8223442e785cd09360fa4375414788e6) (ReplayFast.packedGroup 6 0x53c22084cf14f100f666488d908aa236c46b8b250f061c4459d878b14de237c1ba88b317da1e740318c01093e1e943d580d703e623340ca80db135e16346818cbb063e21642498adf061202fc063814f165e29645a1839b01c60eea017c02f007a208a030c023119a236c03080850152235c22a88dd104607741c88b0280c302a446d8455023e0bac22a88db11ae233c054802300c2047c189845511b6235c0318ce319922c943c1871116761e2c53788df06ea22cc5f6879d1802127c3d28c7b03e623340ca80db135e340c65d822308d22b7c52c80c70736038c0c18b43160e119456a80d90271088e306858d045502a646b8023119e018446d80631802115406b8b2514de237c1ba88b303e623340ca80db0c1a237434a87830e222cec3c5858d063a0c7c42c8bed09262b7c1b8849f0f3a0c3405f896b018e1e9456a889906d621cc2708355015209243e387bf0446062c1668ce318f623746818cbb08ca3324275821083170ff4234822a80c300bc411803d805e236c46e88cd15721eac22a821d153a018c06b81950d2a16340f9811f170a0a0c0f681ef11b2056c0bd817d0efa1c841bc836b12d6126c4a2831306b2196c19589731566110403583ed076a1ffc252889505d21e1c240402f91b623744668ab90f56115410e8a9d054a035c0ca860d0d2a16340f9831f06360c6442c83ad017e25ac44c836b09c20d54392815b0292052c1bc8283106a279455988970882095447a8041076a2184000818b058d008e46788cb0c1e163446d845511ba235c0f9811f08d21a542a485ed16f2067c32b8b0306c6084446c8023111a05240b0814b113a11e451f87b107ae191c24d802f094a251418f87c9037a018401e82348a93232c23488cf0c1e1634115412d863a0c7c096453799b2272c3ef846a800b19bc376800489cb2fb4600849f0fad128610e87191531124e3d583ac81e7235c42884ed0b1a18b439687c90f961a5413e82c3094a03cc37986f109361cc422c887116190fce316830505860fca0cec58d0c1a13b4428887b060a1074462883b00da0b1c040819c80fb01f44ce420997ea08221e1c305083a0f0a13ec8a104f9123646e821106ad11fe52c8b60817b338c05e446d91b623645ba83c688b313e42be445589c6233a228c8cb08d2141c3d8807d083e19f4460444d9196141c428841f0465099662987f904ca317a213cc530fa21222132c7a304ca1f3a065c0cb19b50f2e41e838511d10ae626083cd0a2a0ae2054c0a908fe0f2a074c49b14420b42065c0e915a900f646684ad007a032a06bc60d0156035c4e743cd98022cac1e64423839a2dfa202cbf7181227c2113cb51044e2d3a1e6c49f161d0eee583846486ef08441b182c906360d5c1bc838885b326b447b42cd8e222cec5698b43160e2c9456842c3919e183427688510c05004e46d814902b6047c0ca801303890a5e1bb899084fb1ebc22640bd9a0602f44c8842d0fb205b432f42498d9612341c5422f8b9e10120dfca3b1a06240a0d1c33d1009067621185ae831b19e42ea416586d607044298157132502ce50b80b2821b1c34228410388fa0b6207cc0170e6103d60f4861c81c31d1c43781a4804f08bc01340ad8046155423488db0b1a00a441f864d16be1a841bd831f0f62163430782110c82235c275836b1716256c2274049919e2b7c02482c2813f0844011837b0aaa183c23488db169600a441f864d16be1ec4350831f052e190446b80170bb213aa018c81d01f100a646d883f078d008e23488d9005200c407083e7015a03d446b87b902061cb4412810d08aa0b44337809f004503d605680e10052236401885550b1a236c41f882d119e16343dc81030856183c58f816501e902b646c803101c21cb41f380290f72040c1dd818d0d2a00c407080290f7223642aa858d11b620fc081842b015a233c4ab858d163e05940ce418d91ae2094086416589421922070c02901c223641fd88ce81c300a42aa858d119a183c1f688cf07ae03842f980c5919a06540f980c4815b2d6446d403191ba236401487b90206236c0568555006205941fd88ce82cb0874215860f105a2d142c681a3107e233c07ac7b907ae109c52d89470cc216445a040ad8062155430783ed119a06342c6855111f900c6014842b0aaa183c05683e712ae00c41e58595070227bc5c685a502ca17f2056c1bf005210ac2aa860f07da243415786ff070202b45c6858d0bfa169407a8165079506fe1f580290f72040c46c85550c1e23340df82490b26290a124c0ad0aa217f20dfc3cd0dea21d4215860f11ae185422c810d16ba0f2c23682af1401043646b87dd09c902b64f786fe805323742348028813f1e340df884880530fac307858d0aaa00a42a885fc805323642498029015a236c13e83ed119a0a94108809f05121a544928441021a15542c688d9104e1adc2e788f70cc619bc00289510aa62194423884d0b7a221c53c891d049221f213ec5490a3104363d88695021902ce52382c6815b084446b835711ae236c2aa84930b1a20fc05983e111b200a44468aeb059a16343d88695015902ce46b80b304220d5a059c58d0aaa235c014860f07da02cc2a885fc833b16340a780bf0b322e7443e40b3919a0a940f989250882034a014c0290c1e1c22014c5550926163446d883f0d2a1ec410888d911ae))))) (q (q (q (ReplayFast.packedGroup 6 0x8c2c688db08aa047c46e82c3007200541bd843109da183404f821117661a2c018814b11da134435087470d6e201c03cc80b0dc9011642580dc8073008c46c858b1992340c46e809901e631ec04f8cb911b6115408f8c53091208441ae8b2513de16343c18b3b0e221e2c03c8a59075e0dd40518adf035e2cbc5a18743082202b414c808106d621ec2948761187e05240a5837908a60114671830f10460ae41958321160e2a0c35a8a6d010a00e41c840818046236416188cf09da183404f88db08aa047c34581570b961744187833306720af4058866f072e02a437c822d04360204278888711460022056cadf00f2296422a88dd042227bc2c68b251a060264467809f0046236c08f80eb015a14a40a4814b08f102b646c885109da18340ab88530382198c21e4045841e0112054c6e1131a1b9203cc8cf11b2008c22a88dd04220c142c682c3013213b430688db023e166c22280ad053202a43ed830f06660ce407d82e7083e1a641b38a1b04ce07d443888770a521f8c2e5814908a603a403c80850072134a074c8d901d20f443448131027502a622a8023119e03cc46e82110b1a27bc46c8305015a1834222846909da236c08f80a910e221dc29486b90292052c229830f14a60ccc52783d1022a1a242fc85830b0e13c44f440a988aa008c46788d9060a02b423482c3013213b430688db023e1a2c2d2848f083e0c3c19983391516219c05488f7058e19d429f850f0d921b942db87bf0f8e20ac0988a79109e1a2201cc039104104ee2c38af481f711a44258a8b015102b6276860d0d2a17fc222846910a20f5c3d888e3101a2684163841f14362adc58f40998132236c22a811f078e115446788cb004623742228099015a13b446d811f11b20c1407d85290292052c2298a53061e0ccc09d87db0b66107c283413b91b2219c15e40fb919e115446e802311b20c142c688cb015a13b4306809f11b6047c34585a5083e04ec465845511ba1634467860d004613b42d2841f0d16172c46c8305013202b423488db023e1a840eb893501522e74163884b0cea158c07d830e8277294c0e085b30cb207440f888f707a2045445b8689051e04c437240fb9162143c37288b50f8e1ea204cc8cb11ba02b423488cf0046114442883d70c8e1a543d880990b2a148c4d0829f05260b441cf81a711b210c42bd40f38046233c27688db08aa047c46e821d13de163407d80f303aa077c55c8285119a0abc23b862d08da1f2c16183050a2201e425c84b10dbe1b8c21c866f0cea093c0978aeb096a1ed444085190afe116434140f388aa236c0798b8511d903ce22a80fb11ba08744f7858d1a06236c2bc8b2515be03cc467812d004503ce52c80eb98022fb41ce837511661c4459d81af165e2d0c3a18a89119e027c46c83fb0912314c61f849f0f061e2c3ce87a50a2a1f440798ce3119a29bc42e89af01d504b622288510c1a08cc34a87b1083e1c3c22740fb88aa236c07d81df11da115446d811f01f60c3c19988cf11ba087401188d9060a0b0c46584690b1a13b414488cd00f21f2431680a907e6298c3ed856281f7008c22688ce81d71ad458340e381d61eda06ec11501f5027e22a809f04b2237204fc09f033e236204fc02311b6115408f82c3013e03140f988dd0cae2c0c1b18211111a0dcc1bc815b02c205240a58695119e18342768479147e09f42ff80d901ba233407189e5114604e43d5819c81c707cc1bc837304220d8c46689ab13ca0f0c09c40dd8b1a1f243168b8915d61bb425240d986320cac189409f91b6115406c88cb08d204b441188db08aa03644658469025a047c04f82eb11b1027e46d845501b21a542c688cb08d204b4011811f11ba067c32b8b03013e11144468149029602742298b9d0f620f4c52780e90fce256a06cc023119e20b422640c586360da414d827881531494135409391b216b4165407d863a018618f84928047115446b88dd0046096201ec3ab06d625aa011c45511b6235c2c688dd023e1a54011862d033e195c58188d9111a05240a5872d113a11e43e48670805f035c316858d063a0c7c24984a1052a25aa011c02311b6115446e88d703e6047c466819501ba115446d88d7004607cc466819511ba047c017808515260c3c0ee832b066e0e444b2835506b604ec559402f919e115446d80d70b1a047c01783e9092625ac1b584eb0dfd00be46b8023119e01840178c7b19c6228445184550bf617b446d8b2514de237c1ba88b3119a065446e86950e222cec0f9811f007a0c4c1958337029e236c22a811f11ba236446780630046235c34a80610bda17ec671802f18f600f45ce8cc9164a1e0c3888b3b0f1629bc46f837511662fb43ce8c01093e1e943d588a1114607cc466819501b626bc6818cbb02b62b7c0638b2f04922d0c05482af01261c5c03e83ed013e031452c80d901c62b541dd407d8c1a1634252807d09c224620a7c35502f20d6c56f8949018e0a8459788c30151037632b8b0306c608441b9837902b605240a5813901ba037c4cb83130656239c4d98398827323d40dc8901047e090c47f40a99676115446d88d7164a29bc0638b2f1686332446c87830e221e2c46f837511662fb43ce80631802127c3d287ab01ae07cc466819501b626bc306858d1a0632ec2d68ad508ca2c1c35a8a5907ae2ef4576857714f6) (q (ReplayFast.packedGroup 6 0x236c01e802f002a1a540798aba805f018c00a87c50e1a16343168b750d2a015c3d5802f0cf21cb42d5822c805f2dd446c802f0ab9015e34a8b75002a10fc316858d0f8a0c7441683c7129e23644518115104d00f646788db002a1f04020870d0112018c306803d0cf2222c3af899f01ae1a543d586790f82015c24d822d128e04141ee89450706216c32d89548113010400a801311ae20b437a403d802a010437a88dd007a236c46c801311ae233c19888cd0c1a16340448313062a048c13f819b012500f602088d90026235c4678695105a0c7c0f988cf00821a5446d831f11b2089401e41f38c9a0a0401e41a19976235c46c8ccb0bd608fa08ac8a1173a194a020c8cf0082237400988d704222412020c0410026235c00a8afb033e236207ac4ab14d9010646e8211119a01040ca84e2808300544668041008e004c46b8357119a0aac12b8abc8083237410888dd0082004c46b83631535010646e82110026235c46e8357002a0d8c02081b9048a2402020c01311ba236c08a88d704ba0d5c46684e303e60bb4020801311ae1a542c680150f8219e4466825306e6095c55e88ff0336037c07a81a1173a1ba212ec8db023e138a127c13d0789045646e82110026235c46e83630229090e56f80c6822b045446c41d3997a074a0dfc7d1123e192c0df4235829e336c11a83c4842b08542214233829e28ec11983c4847f07544e14235888604f2119ca1f027908b61d58947172a1d420e9ccbb11ae074c4c48443027a0f141b282238fe607542f58cc8842b336c107ccbd03a50826600849f0f4907c6637841283d710b43f841e9885a33420eaca0b0fe1074e5058cd0834f318463a41a398be1f520cec68f0f15002e005878a83071e0c3c541798d1e1e220b2c00b0f11053e68186fc828b340c3b7413d9a06189209dc05d0c01016e1b181648023004402d41318c1a1c6a096c1eb11a50466108835c822b16c446e410f89322332086c07b028903a615f82ba81af035c4684037806e2362045c0e90115042e1c1830e8213074c10740eb8aae0f32074c1af0d1902b64b58946807b163406b87ab007a16c2009c01311b500c65f6820880531c241fe40238de6008a009c029002600c446e80e90052233c30684ed0bfe214405688cd002600545c182c30382197433185970d16055c08486a103d21f345c480eb09490426084828f16120ce408587cd0cf2262c370410990b6045448a40e98052004c01880290026237446c858d0662233c42884ed0c1a2e0c345815701d2236410a837d11521d72074cb1d10b604540d3899301d103ae26a86a70c8503a646c833109da2e0c1f889f505f102b6009802904b9028e198830e802700a400a80130146233416180ac814707a45a488dc8027005400987c10586193c00a401391ba004c46c8015119a1f34316843f0662028c2c68029119e1834276810d0d4207bc0f68851021e11bc16184b301d6042444a8605072203a2087c0150586171a084c215119a1f34316858d0ce61b9c35b810904ce261c24d410d8c1a2c7446340138586004c46e8029042a0a2c44b4013821a233c30684ed10a218ac01481ed03de1a5400a88dd042a23642c6810f0efe11f408c80130bee065414182ed077a045416c892e82331634467860d09da1a543e088d90f42225433986e70d6e1a2c1b584ea821f1634467860d014608aa086c0291572237207ac88b0b562e4a06ec87110ee206a051c029002a1e1446e80dd058603d405181e9169103d600a82c313ed037646e802911b203740f48ba716ae2dd407a88cc81bb00540148785021a233c46c80dd09c5043616180a282130bc44af40dd8052005446e8215119e2144276860d0f221e142c680130bf217b45c883bd022a238442980dc8207163423840fb8f62113a079c7ab0219015e3e08695112100a6467860d09da005401480f30c4219a428e83d510b615b42a2856b0a96151c02b88cf0c1a13b42ff84150cee165c081405791ba147446d80fb11b2015c466816b080103ee46d860d04fa00542c68b53090e048c4b18921023223dc1e3869501f5040e503889a80af236419e810f0672015c588813c81e700a446d88cf0c1a13b42ff8851002a1f0434a810311ba1884334851d0c06193c1ea885b09aa23642a580bf06621b7c28581cd058e12bc134402991b6233c30684ed0bfe214413e801512d2228c310851d0c060f5442d856d0a8a15ac2a58547026200a420a8677058e165c2e282e70b3a20fc09688db067204f40848b98805309f400a88d901e6163401489630d2a046447b80fb124104c63e086950c9e142c4ae88d90b2e1714254816b12c504b646687c5087503ee33187a7128903ce46e88d909e607840d140eb919e0f5445740e9972223944af84d481bb0b0c26a40ad8f8a028e4668477071d027e0988532813314844ae408196de1324230403991ae05b2018c8dd042a135a011c8d7104a131c24d40158072115446d811f078e005446e845500722ecc0a5837b042200c446d811f09a100566008455164a1e0c388803902d62cec3c5858d119e183401184ed0862055c429867f1766122400a8ccb1a0623740798c7b013e32e46298bed10a22b7c1ce837501461e7409684930f4a296461f8515035e1f441c5864b09ca317c6398a3b1416338c3bc8cd719b2210c21e4015919e) (ReplayFast.packedGroup 6 0x1a546718ccb187e12240cf80a109ca235c65c836b0fa613b432580a501ae0f3c536809713061fbc0a783c5027a110c66d8a8d14762a94623803108322b7c06340978026009400988d311b6047c6658ce311b2011c0a4814b09a21a545af831f038a31ec61f848916ca050c59280df06ea22cc56e84e5033e235c65c80a106d613b45f68c0115121c4459d8183082210bc24f8b690fa6192c05280d7079e29b41b0811900461f242c988b9148a05cc0cb80ef00ea025c4d980e101f6090c20c8031188e2a9451d8a8d0fe6053c1e2813d0886336c0718a8681df004c46988db023e332c67188d9008e05240a584d10d2a2d7c18f81c518f630fc2448b6502862c9406f837511662b74272819f11ae32e4050836b09da2fb46008a890e222cec0c18411085e127c5b487d30c96029406b817306f604d417140e182c6154c11740d791a6164c30f80ef02ae010456f8a59035e10640188c47154a28ec54687f3029e0f1409e84430a6e336a052c01311a623640cf88d709da236c050836b19722d940a18b2501be0dd44598add008e2fb40a4814b023e13446008a890e222cec0c18411085e127c5b481c518f62d7c18f8ce30b260dec66580230e6a035c1e78a6d01c217344c18845032624ac0468a4512c60292070c01311a6236c08f88d9033e02841b580d711ae13b45af831f0cf606f4437873506c2046401282110046004c46988d90292052c46d811f09a21f2434a81430b260dec45c8a4502e6065c07082f505f626cc061827b047227f402e85cf075103861718503045e126c07e82d081af235c27688db0026234c46c811f16be0c7c33d81bd10de1cd410880230292052c26887c9008e1a542c9837b0c3e24bc06b80e10d6e1ecc2ad403991b200e207ec3e1154503ce15b824a81bf2b7c1ce40a5814a024a06dcadf035d035e46c861f02fe069402e800307c208e425682ff020e0b7c21184dc815f13e406a85930e0102a61b18720814b090c20c40a399c607ac051814f12020f141b1813d19720852051cce303d6053c1e2813d0886336c57381e9199232f45af82c91971027e4698143031d02264418889094d02161b58a5480c31f3423a83e703b1008e0118013119a234c0ca808711b6125c08f891b0672052c5cb404791b6047c1e3402986c6111c39040238422236c0518013119a233c0238023010a0fec06c8ce311a60654043851702e6187c0bb859300c61eac0a581490d2a02bc5b28a6f15be031c5928b2f162a2cec0be88b9153a00a43ff80a5066e22ea014cc7b01ae2fb40098b6514de031c46f86cb164a013456e88cd076208246008b2b0052109c469819502ee164c0318695015232ec0188bf504ca102c629849f010e036c4d78a3b005e018438880a7085225ac2e78275013e2b32030c49300c20fa419b8cc90111035e47a80df13ca239c25f8198815f19e4445870d0f8201f411640a98e9a2144462899a814b021c15287ff050e0c64195852c813f2c9462482c503721ccc38283ef0b2203ca042c013119a234c0ca80a302ee052404f844b010a236a04fc8cd0026234c0ca80a302ee052c0a48593010e05cc30f80470046233c46d808508a6144451f8a5311ae13b443d892f0382175c0de80fd10c2073404f80a88113022404940a38026234c08f88da81272cac5fa84271812192c36a87ef04ca08ca044c093119901f633c87c10ebd01de128825506060342031c5cd0519011e46c801311a623340ca808711b6125c08f891b02e6052c0be80470696035c10f82e111e9011e00988d3119a065404388db023e05cc30f891b0b26236401188cf09d60dac38f80ef008d018603e8312808f028c0308b5e8053127c5b4402391b6004c46988cd010e065424b891b0296047c0b98023013a2334023833902fa047c0ca808711de0aa415580af1422070c18b8119040601dc55940238026234c46d88cd010e246c0a58195023e05cc0be84970046235c1b18062804729bc00988cd15be031c46d88d3010e246c20c8c3f11be1b2c08f857307160f341d884c10a2a12243e982110112162c46784ed032a145c388849702962cec2c981730c3e2c945b288510052338c0118cc9022a0d8c02d8cb90b122b4405241158026234c46688db032a021c08f81730c3e246c2c98517092e052c04480231992338c0148a6f15be031c20c8c3f11be1b2c2b9838b079a0ec4260851509121f4c108858b0e222cec0be8b2516ca018c65c80a505462b4204fc117013d018e108811f119a195c06c806302320de44f24023919e214410884ed002e067c275843100b6055c39a802301fa201c40580a88113236408a8c3f0026234c46d88cd010e246c0a58195092e236408f84d1078e29bc56f80c70832237c365857307160f3419888bb0d422d7c18f8ce319960ec426085150a2e1c4459d859302e605f430f88b9164a233c4d78b650912036c108819f06f6066421880890fa632e407780a5008203ca08ac16d11ad00a656f8028820b04f41e240f394b21ad2052c489187e1c145fb887f188e2a9420587ef029e0f1409e844319b62a3451d80a518f61dac145889703b60b12044c8cd0bc6022456d40d7855a0cea049c30715aa022615085ac80c723340ca80870272142202bc76903e101064718713093500f63f78234805f32ec0e9401391ba233c00988d70082))) (q (ReplayFast.packedGroup 6 0x25c5978b1504e206fc629843f03b21c0427f89a88043004c00288d3029605245cc40058072001401083fb1605008634a80050056004c46d80390046234c08f809f0f922e242c987ab07f6123444680210f5610cc21485cf12d620a4399872f0c5218ec074845710f100864a380af12c22272002c01311a6236c08f802102ee066c10880050d2a00e401187c9171214c404f834f11ae13b40334021800a004c46988db11760cdc03688d709da004c46985930422236c00286950072008c3e48b89023e14c404f88bb0a22046419580850336061c07180210eb61ae41b0804703810216002801311a6236c01c811f0a2201b446b858b197200ac61f8b65013e037c592837511662b74272859304221a5401187c917121934664849f16761c440ce8bed0b7630043d285150912338c042801311a6046400288db0072047c288806d11ae162c65c802b187e2d9404f80df164a0dd44598add09ca084434a864d1992127c59d8711033a2fb42dd8c010f4a145467180230866173c044801311b6027c2e78023086600ac46980050d2a047c3268cc9093e037c59d8711033a2d945f685bb18021e9461f85150912338c01c817b11722ba4048847b000231ec0df8c530cf2222c54f858f01650226044817d06c205cc1e78ae90eb62b7c048847b14da000444680c718f6163c20c80930cf22a7c05940898046004c46d809f0072164c414863b0c52234c00288bb0656235c27682110d2a1f245c4811f0a62239c02383470436070424286b901ba1cdc40a89c4810b2cdc2e680a50d9a314c35c81bf125e31ec048817280db004c46d809f11a6001434a803900461f245c4811f091a18d407140058026234c46d811f000a05dc0cd86a10422027c01c8023069e235c27688510f922e24033c06104220d3c46b885109da00e40118529038219744de8abe80c3235c3118529111a07043318aea800b236c00988d3000a235c1b18cbb005630fc5b2809f01be2c941ba88b315ba13940a4814b0ffe31ec350803900461f245c4849f16761c440ce8bed0b7630043d285150422122408f8ce3091a067c4468cc900c205ec0c38ae9037224041228c53037e29c406440618026234c0a488db0296001446b802b091a0de44468211153a127c06f809f16761c440ce8b6517da16ec60087a5187e14542448b2506ea22cc56e84e50fa61ffc63d8cbb0c96047c06c80c506c61a8401c80230f92164c6718389018626cc03385ef00c2066c414889d0ce1018657480b515be29640d784190062311c5528a3b005e28c462d8afb18a5001600988db11a605240a587ff18f61a8400280230f92164c65c802b10a200e42c58c3f00262d9446d809f01be2c941ba88b315ba13940118b89093e2cec388819d17da16ec60087a50a2a122467180610c6a20a2030cafb18a606fc664843101f1011e0de866311ee0e24042806c800b00e4011801311a6236c3e48b890b26027c08f848d01b22234002819b030e00841bb8b9c800b236c00988d3091a223408f80d906c600e401187c91712164c108809f008e05ec57481b9120209bc002863515d5011e469848d06f222340cf80c506c604643e48b890b2608441c480c306ee26cc0dc85ef173a2ba402e80210c3e0e5c133402b8026236c469802b03ae22da015c047005600e41fd8b02808f011c01c802b0026234c46d8211069e235c2c58cb90392122461f8c01023e05dc0ca8a6d030e065c04f87111676037c5b28355061e294c294811906c20cac0958ae315be07045928a2d01862a0c58083ff162606f41ba8ad110220134597806d0e0a1e9456e8b1500ba2fdc43f851501d605fc3b38c470fa605d452c8aa501221c2c2058c7b0ed628ec51880a2808f236c0ef8c7b126a1a8401c802b0026234c108834f11ae162c65c81c90532122461f80230f92300408f8177030e065c0ca819b008e332404f8ce301be2d941aa875d061e14a408c8b9d06c20cac0958ae3164a239c51680c316020ffc1ba8811009a2cbc3d28add162a145407581bf18a619e40c680a500c22c1412986e909fe082c50b82b30d5a03c411e84b705a223dc23d815d04be168a015c8db0026234c0a4814b08a622dc011801311a6236c3e4811f0296052451f84530b26027c01c83fb0d2a2e2410880d70336065c0c3882901c61d6c18783110a2204641b58361065607dc044802a81af004c01c88d311b6047c0a58149147e0fec06b821100461f2434a8b8908a614c446b84ed0b26235c46d875b062214441b5805b03ee070430f86a915d203843fa40e38b262234288802081c3073417b40d78422234c0a588db0292114c08f837906920c3c188832b064207dc1c4890102f6090417b8ae8814b10fc44580ae80fb222c03e402b87522864015403991b200e45d9409795be06ba044c05d00db030c4d98238807300e400988d311b205240a588db023e13445af80470d2a025c42c8b6502862c9406f837511662b745f68c0115121c4459d8183082210bc24f8b69038a31ec18f8ce30b26332c01184ed146a01b4218866714b21bc435b86ef123225ac24989cb15be06bc20c808911b205b2044ccb90e56024c0c9843f0112170204bc01316ca234c0a18b2501be0dd44598add11b2011c5f681490296236c08f84d118022a243888b3b03061044217849f16d2071463d8b5f063e) (q (ReplayFast.packedGroup 6 0x6651d84350fde03a400c83c4820b03c40838104823304f44bd810c80332a34078813c802308442754007881e13f45fb8006801f00640078010822f33740a2410d99ba2dca083ccdb028903ee66d836481e3336c5b940ef97ee1c9a074cce3029d03765b481a281ab1eec0d140cb8f761f42064cb690fa5031e3dd87d2817b2b4c31940a98caa1f3a04cc6551891025e36a8c4881271634083407f818e236a036c0a911b900a601488dc8037006c4684063812e236a020c11911b900f603f810c806b1314104400d8012236c465803511a6234401e800d001e049c51f80eb11ad00f601a88d311b2237446d8031001100d646588cf0c26147446d88dd001223440e484e3006a049c0f18a53173500d646788dd0012236c46c88d109c600c61bd8211141e1df2017cb3b0e221c2a004c0ef0012237449388cb0422190446880eb11ad007659283a080130024465801d005e2374468821101de164c46780eb0a3a235c1b1888f022a04aa017c8cb00122374077802f0286233c2c9846900d900be01888cb11a2002400a80eb11ae23741b1801d042203bc2c988cf0c5614741fa802f02da219428089070d2a1d6c44686d702a61adc47b86710cde1dd401a87448063295c4688009002a00ac07783af0d96233c3948af115be11cc569863311ba0e2c00e849f18022fb40bc879d0f4a2a245b482cd084e232c0758cbb17ea00c4132840b18f62de451d80bc805f234400480ef11b2232c0b688d70c1e164c00d849b0126233a004c01d11a203bc2c988cb11a62374004802f0b9a23e431b8627119e0f5c30d84e7012a14f4345850d04ee0e0c2a6854f0d5e0262017c009003a2344465802f119e288c07d402f8012234c07788dd11a2050c2c9802f007a222c08a403d91b2067a017c02f0936232c46b8093119d00be07788d11196235c2c9801b0c36233a00dc42513a9002600e849f18022d945f68a57075e234c07788dd164a03242dd87a511a2050c1ba88b315ba2a245b487111676164c46588cf15be186c0d7841917ea00c4213826501ba00242e6806309ce1a2c61f821102da311c46c8cc901f210d467186b9113a03544b088cd14de032c00d400981ba2fb400e8c0116ca234407788d311ba050c52b83af164a0dd44598add15122b7c0d7841900622fd4132849f019216ec3d28b69084e232c467861b07ae314c3888b3b0292052c0208cbb081600f43dc842b112622f42488a6f11b6338c34a80e9122e2bb426586b50e0a0b14596802f052e31ec10e87ff0f2a1e1c078837103420ccc00484eb06c500266648a8d0446053c24683c5111a04f42218cdb010218dc004403d96ca234407788d311ba050c52b83af164a0dd44598add003a127c6008bed019216ec3d28a8916d22b7c0d78419084e00c45fa8265008232ec20580dd1196233c30d83d718a61c4459d8c3f091205b462388d91992316c07c8a8d0446338c01e814f03e20f143d88769027a0b14221870519b604e466b8cd9003620e41098a6e8083037446880ef1196233c30d859310a21a5436787ed0081037646888cb01d6235a065c7e701b9006e2448cbb11ae314c6238c5b01f200bc54681f104461da40a782c5078a1c1409e86b50886006c065403d805e2b9c03e803c81f729043e086950cda126c471812d07062e5204cc857013102d634a80fa81271a542c2401d803a23444678b7911ba03bc46988d1003a232c467861b0b26166c46b8149029622f405a846711b602740498531024e08441c881c3100500fe0e681b4803b236c00e88cf09c6234200ec8dd01de05240a5809d11a2232c3d8821102ba0d8c5248a1313b20b6c46783d70c3614c407480eb0a1a13bc27384e103fe0b1c35e89a1022e07e40e881bd0426117c16788cd003a0aac021803f158a0934287865111b1057646588d101d6235a02ac0550139051e6298489123d030e0cd81890186098202ac055137504e652b88cb119a29b426186b4826b0384107412d919e186c1db87c10d2a126c3a785db12b219cc26a82c709c201a2095c8cf1482186c3e0869514460edc24d866d0bb6256433984d5058e008c0c08068824728c438180e0822f268424a829f05a1045621b85cf0b85041e44585010c562e8a07ecb25009903e662984890b01024e46783d704b6024c56b40ef81de235c26640f1919e0f5c5848b7715ae096a077c8d1119603ae11488ce81d3232c20f857081c701f465c40e18ed62df206fc4891549037646c8831106d0366423836c81af107404140c986ea05e2063c9d9013a18e2049c3d70a3e024a05ac8cb08c61082059c19b01ed029657880a4815f033c20b40a5919e2b7c394814681471014623409f90ca14042954097824a15ba049c51b04b502261068288810b07543f9858b199501f62f58a3280db184c096406794de0186280886507d618d42954047928213d4295403987c61f04327403584622512015c3af06dd008e52086a28043081401a40138e1a01f2002c8cf0026236c469811f000a00e401083fb03c20ce431c81e707222c0a010c6950046236c00988d3000a1f2408f802104220d3c46b885109da00e42c5834d199232e40bb819b0af231ec2448c3f01be027c59d8711033a2d940158bed0b76338c3118529164a22340e083750cba22cc56e842f0a2a26f455f882900c222741f080fb14b2) (ReplayFast.packedGroup 6 0x10e54480bb003500ee5f6800515e21c4459d800b15be0e74467872907fe1b2c274879d11ba235c5818249085e067c46c85010292052c1b1821113d633245928041091a122401d8cbb18f6127c03088cd14de26bc58982cd15a2137c04088cd010e0de410880c514920aac04e8a13007e01fc45f804303fa01a40618ab28103300404680bb18a6032c2fa864b123e28ec00c8a8d0fe603a41e2813d021a25ec5188c5b012e0b1400e870514b22d9423483d71142136445180808037032c2fa801a80cf0de446682ab008627940a880cd0882034a01dc8db11ae00ec12c88dc807700ec34a849f1802235c46e8363000a1c4459d800b187e32ec5f68c7b091208440cf8b030cae2c944f588d91992223437d850110ca22cc3ce87a5011a314c153864b00ce18ac2fc812902c20e3448388c902a611041f6852f10f9019e629849f1802237461f8bed16ca2b74272814714762a343f980e9078a04f4086897b1462316c56780bb0832233c033829c811b23644328501111a1a544fb87c104ae094c08a88eb16aa19b41f68abd033606aa01dcbed18f600ea045c8dd024e049422385c905d900ee00288d7018a237402086570c320de45818a490722052404683e50296027445f806918a62bc43888b3b00162c9437d88b30f3a067c46c8651007622346648363042227ac2448c3f1976159c4678adf0e520e741ff8249085e0a9c0458019028e09c420c82cd121618ac589852b01ea29ba045c36319ae336418580f280d3223412b8253027e233402189f8807f049c09284d2801b0a7457888cf15be1ca45898ac8800b001446e4009826a03c2000c8dd11a2000446d800d0012232c045831d06c606ec445811903ae140413187f70ace28dc4678127024a186c0e4844700d227ac17689c9038e045452e803e8233236c04580090232078c0ee83911605046600088cb11a2288c04588db001a0d8c4458175119e00240e4861b10ca140408c867903760c7451b8a3d062a01a40938125088e27ac1ab811505ae06cc01f411984b2022a082c2a704e2006a07dc16d07b60172057c8310129022e46588d101d6235a044cc0101461dc402ec0df018e0062028c1eb0209013607481190789000600088dc802b28c400a403f836a0b4a011c1a9015e0b1a00ac20f01e100064688001002a234c0118009007e052c0a485de807f2c0c011c8d111b6000400a88d30012008c0a5814908a622dc00488db11a2000400a88d3007e022463d88cb119e235c30d80230b26166c61f8c5309122d9452b83af164a0dd456f81af098a013456e841909820a9c006858b1972047c1e68147078e332400c403f91a2008c000801511a6236c004814b0292114c45b88d100020054469802302861c445b28b3b15be2c9409c87051196233c46b861b0b26166c61f8c530912295c1d78375035e13140268add0832130415388db001200342c58cb9023e0f34051814701f2102c0ea83c719922a3407880fb027a0f12011c8d111b6000400a88d30012008c0eb88b68047234446588d711b6000400a88d30046047c46788fb187e1c44004808918f62d9452b83af164a0dd456f81af009a2b74244800d0b1632e46298035054e00fc4688001002a234c5d8403f967623c449d83cd028e0f1c66480188047236c00088d1002a234c004802303ae22da011c8d1000200545b28a57075e2c941ba8adf035e13140268add14da232c46684c301161c4449d84c118a6122446b88cf11f630fc15388db11a6047c006858b197200241e6814708160f1c66487ef00462cec09c8705014603e454680f101f604f41e2402391a2000400a88d31761006e48f80188003234446788db0012138c00088d7063a006c011836b02ca07240dd81fb125a0dec49f888d0012236c46b831d029605242298a37001a27042c988d11196186c0308607119a00fc08e875900ba01445cf8241013621820b2c8cf0002006c01188d706d6002446d88d109c6052c0a484530eb6087c1f28a3c823b14040b9403f91ae002446d814b0292114c4e08593147a0f9446588d10856002446d88d7063a003428081b705a60fbc17b85cf007d008e00488db11ae2344271814b0292114c465861b004624fc1a481c912fa01742158051048220841f28a3c8047235c32b401b8002008c00d88d68047000446b8350803724fc1a74001919e234427188db0012008c2c9814b0292114c000888d06f6232c468861b0036236c0068009023a01c420f866f143626040b282d080030844000836b0eb5000646588d1119e186c0118593003613b44be841f11b6002427181490296114c00688cb1482212c351848d00020f9427688cb0c36236c006800914a61cd44378825130205961e885e102c9008e294802306f6223446788cb11a213b430d897d083e047600688cb148201c442586750d45008e46888cf11960844276861b06a204744be841f09da00344658a4110960d4c4c7802282cb232c51b85e481c7038c65d41378db6059206dc0db0db5039607286da805b00b409b41778f86218a036c14900d905d63e084da82e7173c47b866f036904b66008771025905b61ed860a82bb087c29a414f8a7e0b42051cc01014501be54687f301d20fe409e80f1021a33644c1806f12f5041e0788107049d051622d8024825b127c2fa412b893e025a063c489018d)))) (q (q (ReplayFast.packedGroup 6 0x32c06381470c9628ec00c8a8d0602088c07483f9027a04344bd8a3118b6026416280c3010e019a040c8dd02862ec2001c003119d017e282809680bb105406b404991b233242c5801880770f6c00d402b987e0202006cb650019009e59d8af115be03ac23f4007886e0454489816e8007009c002800311ba00ac58b85650076146456f839d0aea1ca457880eb14b2036c2748b3b08e62b243048bed16ca089c49d84df001616ec2178ccb18f6010c00380030aca00ec28c819f11b1001e65c88cd164a26bc5378b651306089c5f6800515e22b7c075804914b21c1403480070152026402e404389ea04fc31a843f029a2e42015c0050006159401d851911b2236c46e8ccb015602e404a89b7044e2cec00585cd13062fb463d8c5307ee300424f840d16ca16ec3d28b6511ba10c40cf8bb3091232e42c98b250af61bec52c88b300562b7420c80428007000c46e81431761014e1ea81e4804f23740a18bb08007017c65c80270076000c06a88d9016218d43e288dd11b623642e78437017e029c276821108622ecc2df85930c32014c08a86950522185c15888830eaa2c8a058ca6f1766001401d8593022a0ac45f687111676002c072829d09d21e7446e88df049210bc59288d91996023461f85cf09da31ec21887530e92055c2d3857b0c1a0a4430b815514b22d9420c833f09be09c438280fb07961e9c377873a8007017c65c802711ba00143888b3b001600ec42884ed17da31ec33f8003119a29bc043829d01ca13a43ce80e701620f542b4813116ca034c20c8add0b26130426f80f10ad20f5446e885109da00e405a804a81e3236466580b518021d3c34a8493093611ac1f180bb056a217c61f84030d7e17d456780c70f4e1ebc06f8921003233641c287eb039e1a2a073c05f0076039c01d82d1004e017c42884ed0772005c02540e791ba236c46c82d110a213b42188695135a1dcc04e40378292052c46c88db09a200dc1f240d5886e2bec2808677111623344898115010e164c55f85f10359000e02f8027000a00ec57d87c5087e000a069c85109da188429c838304bd02d646d832f029605245cb83830a71000e46e88db11b218d442884ed042202b406984311766164c34a80f50f661ddc3bd809d00060f541ef84bd025e29f4360899905ca0b740de865d095a140c11c8561027623ca04ec2d10cc6080439589b7048e0fdc2ed400d801a24ea02fc05f004d023643d87ab0cce039a034c8cd135e29bc5b28a1480bf236c02288d9033d011657d88cd010e140446e80c51606067c32b82110082164c0a5814906f20234061809d024e22fc034402791ba00143888b3b001600ec2768bed18f6314c0228cb901aa30fc244805f14de237c14e80e509d21e7405a88d9199610c45d985930492009c2e781570b4e183414881410832170c04082b1070a22941c383951155009e00288dd008a02d446c80d517661a54388805f14de237c14e8249007610c41bd8ccb17da2bc459d800b01ca13a43ce88cd0422122461f8cb918a613b43948c7b01e21ecc3d8877314b2009c29d82cd093602042ed8a8704da280a078c85101e902d602f8a6f01aa122461f804518a600ec2768c7b000a03c4218801717661d1c2c98b25101202d42e785a70282170a078c0050b16039414e84e911ba08442448cb90e222cec42884ed17da332408e80f1000a2fb459d87110912039414e84e90b160474280800b0f3a047c04085cf000a0a7438888dd04222cec2df8b25028223c449d8b650bd2275a078c09f07c60b44331866f03821ae403840b5997231ec5f687111676002c072829d09d21e7446e88df049210bc153864b09da21441dc858b0e620f540988b65083209c448f8a3b03aa03a41e2813d01e2083c5188c5b02da1c1419f80b514b1047e59d8743164a23c208ec00b0f3a18ac5b2800d15ba24ec040405f81aa122461f80451972314c46e80050e222cec005803b10a213b45f68c7b137a017c002806080bf236466584311766164c59286fb11661e7402f863510a213b42e7822f136a055c1d484fb05621834148841b114a0b1c453865d07261cac139838680bf1a5407a87b30f4e1ebc3d88a59075e00ac124842f054e009c4a084e5056a217c48f892100321a2c30b83ca804f237446d88d9176605240a5801106f608445b683f7028a0cbc0e5805509a2156402f86d302b22aac0d8802681eb26b416883d50de61afa06ac045007602b634a885110f60fec46c87ab118a2ecc2c980ac808b03d402280f301e9011646689af14de2c9401d807d18a600143948c7b023a2fb457887111676002c59286fb11661e7414e88f10e8610bc42884ed0e5231ec43d87ab0cce23ec1d18a59067e2c1c26f8489164a01f46298adf07420f6c05480d5123e28ec21a811907662d9454085e90bf20484022411d987e12240cf8cc9020f2fb457887111676002c37d88b30f3a0a744788743085e0a9c56f80eb1626296416683a104e205b448f8c5b147628c421a81eb15ce041a08ccc530132041662d8a3103d603a41e2813d01e22b9c664819e81eb23640cf40f3800a0182066c635077d032e24f85f4807700ec46b825911b900ee01d88da81872924176409791f205c2040c42f020901fe467872915be2cec3d58af115a202945898a5914de117421583d70c3618d424e84a30d2d) (q (ReplayFast.packedGroup 6 0x6e3e483eb11ba009c629871115be0e742ba872916762bc40758a5908e62b2449d8c0101b613a456e8b2b093e20443d2885110f623742c98149029625ac2298b25014a1c1409680dd0076260c4e5801b128100ee00c8146804f0d3427b822113b20c3c12f89990d661882005c49f1802004c46b83fb10a2332c00287290e222cec5b2800318f62bc44668a6f135e237c14e80e5001a204427487a515ba2cac01386bb011a002c0968771019200ec46b80eb14b22b7c24f8c01197223740a4814b08a62c94017812b154a00644c189cb00361d3a01dc3fb11b22eca013cc53000a233459d871114de00346008b6515e2039414e84e915ba2cac24f88df10221e944d7801311ae0fec46c8ccb0e5232e43d58c7b15be03ac0058a59025a1dc406e8bb3093e3004428887b0b2625ac592802f0256316c0d380191306009c4e540379252237200fc8510079006e14780088027004c46e81431485004e001800500261bfc00f81d7063a006c46c8a370905007e0eb831d11ba098c54e815d0c3228dc46682ab010e23742b3831507ca2764194833506aa01ac1af89e501a202cc00f401b91ba059c0928127089600ea009c8dd00060014009801b119e1c5c38a831d137a018447980cf11b20ba43428037046d006e38688cd010e006a009c0050026233c03088d9033d00f626a80278936009a009c7ab110a2374001801b0026067c46c401b91ba2c940628003037630040028b3b0e2229bc0068b6501ca0a742748add1656127c46f88110f4a23346298211160612240cf86570292052c446837908a628fc00d812702be335c180807710c1004e3e088cf10ca19e4009874f0dd2139c2b280950d621acc31f85390c3e0e0c02f403b91ba05741bd8167024e1df201bc5b510d500ae04589be8037000c229800511b21404664849f0e220c745b28c7b062201fc093870510c21dc40e6801b00e232ea013c3d50d8d005644d88ce8013233c1ea85691212014c46740038102000c00a8009004e00ac02288da8057222c2c686d70a0205dc2ce862b162e235c33b827d082a149c0ff8513140e2c2c3cc83c90b42167c3d380930206198c42381c0804f23640cf88d711b22374004862b0b1a005458b8bab0006233c075803d05e6147444d885109da0f5423e811b004e10c45d9896f02b602dc34a87b301e9009e46c862b0b1a02fc21b85cf11c209a44b18a6506fe2e4428185430a8200dc0ff850a801323740048259004e002400a804511b5009e004819f11b1002e4678729119a29bc4d780268013005446b800902d6012a004cb65000a2bc400a802b15f629bc072829d09d22b745f68b3b0e22233400684df001616ec21789af11ae162c65c800318f6233c56f80eb0e520fec52c8b61187e0f6c054816d018e037c3258a3b03aa03a41fc813d00d20022015c8d902d600ac24f8c0117da2d940028af10e222cec00585bb0f4a332c65c88d711ba00540018c7b119e2b7c0758729073a29641ff80db08e613a45648add164a24ec54480a501761c1406580c7058a192c04c80df14762a34042803b008600640568cd7187e1dac037403b893e332c63d88cd14de26bc204812312f6045c1fc810d027900ae46c816b11b6236419788dd000a08441bd8b6d07ee00441a68a7306c205240a580550222044c19287f700ea0c8a00ac8dd042200540a183810eb90076432869504fa14042c6862b111a2dac36b8153119219bc2e885cb05a219c4278882b01b100565f6800515e21c4459d800b15be0e74467872907fe1b6c274879d0912314c0018c7b007603ac2768a5908e62b24304842f002a183428e862b0b1a0fd401e822b118e12ec23e88cd14de26bc36e8b0709be0074467872915e22b7c1ce83ff167603ac52c847315921c4436e8b070db613a4304885109da23745f6800b0f3a1224629858b1096016c0088cc9005614042c588cf0e521224629848d111a2c940838153058230fa015ccb907f600aa00ec8d91996067c65c8431003a055c1ed867f1396006a00acbed000a2bc43888b3b00162b7c1ce88cf0e520ffc36d84e90f3a00ec0758a5908e62b24304842f0912314c0018c7b16ca24ec26f80650076162c0028af115be0e74467872907fe1b6c27480eb14b211cc59d8ac90c122fb43888b651276137c005879d085e1224629800318f62c94052870507b6032c0638147147610d400a8bed16ca00145788adf073a233c39483ff0db613a401d80eb14b211cc59d8ac90c121c4449d84df164a029438283db0196051c005879d085e031c63d8a3b086a162c244811901e601a200accb907f6075461f80e902da00541fc406591b2332c0cf8cb9164a029438283db0196031c0a3864b1476006454689830fe603a41fc813d021a25ec5188c5b02da30fc056401598b6005409e403b91ba08445f6800515e21c4459d800b15be0e74467872907fe1b6c274879d0912314c0018c7b11ae32ec1b1848d069e067c4f5888d04922364664842f0a02019c306851d0c560fd436b822b118e054c2e98469119a29bc0c5867f00ca29644d782cd05de007426f803a80cf2fb40028af10e222cec0058adf073a233c39483ff0db613a43ce88dd11b6084446b834f049210bc0cf8cc9164a2a7424680c5197612246298b650832137c033819f00c22362033c8cd14de2c4c568870507b6) (ReplayFast.packedGroup 5 0x237446d88cf039216340438299141e00c40088bb3008210c4369803306c2056c4b78327065a27940604015801a236c46e800303c600c2009c8dd11b6235c0dd8363063a29fc00a8a3d061e004c10c85dc802b049c09281690051004e46e88db03c607744ec8391061e0b54311400d8016000c4668013119e001428e88d9001a235c46d862b0a0223741088865013e03dc36c879316d604243be401391b2002c009841511ae002c00680028027001446d88dd0006002c00980150f8223644328b170b3a2bdc2808b551516020c21b8407029d004e0098c3f000a2bc453780e5053a000c005818518f6314c244800d01fa235c65c801516761c4459288f10e8608241538049028e0f3458388cf15be0d1200ac8dd0422050c1c0875c8027001446c88650016000c00688d710f6107450380130b1a18ac280805d0bd217e42af807b076a04cc483869300462094168866f0b5216e43a24013801616343158014801b237410888db069e05a4006400b8016236a007c14b074d003646e8b03164228f2005c695119e002c46e81431761002e005800d0026000c00681d700160c740dd802b004223642808263001e28f2009c00303ae237400985590061004e46b8cb916ca000c1038711167600143948c7b15e22b7c075839d14b215d406d847309d220445648add1276130461f8489164a029438280ef161e0324024804b028d003e46e836303760c7414c8127024a111c02c804f06ae08ec4308073111a2a9a006c0131972235c24f8c010e222cec00287290006002c14c8c3f11ba2d9463d8af1001a005c6658adf01d62c941ce8a590df615d423980a5116600d4016870515ba03bc09687710146022406380df19ae33643258a3b05fe0bf454680ed0fe603a41e2813d021a25ec070802f14da00c404d800f106500366008711167630fc5b2800511b2012c0308c5314de122446f829d01ca003407e881115ba1e941e682a7028e012200bc8dd11ae214400181c910ca005c01880a108621e4c1ec873507da1aa403c4013800a004c030819f11b1004e600871116760014394800b187e2d945788a6f053a03940068b2509d22b7c01a8add16262cac1e68ad10e0a1dc405180c701be067c63d8a3b086a004c03e804b18a6122408240139992001446e836300060c7463d8cbb074a24b400c8301160623740a4814b08a603fc51f89d90eda040410b83430a120de41a0400b919e002c00983fb11b205aa005c8cf0026000c1fd88d90016075c19783c10ab2018c0fb80368017004c46b83fb11b2332c65c87ab16ca000c63d8005001618d41f587c9004a006c046801f09ea033429583330215))) (q (ReplayFast.packedGroup 4 0x3c5bd87ff03da07bc036877d003a235a003cc0111b6000c46780050012018446688dd15722fb43888a6f002602ec5b2800d164a2bc456f8b130e5202444368b3b15a21c14162812b073a0ffc36d80bd15ba2cac24f85f5026e1e743d282a509122dec06380df03da07bc1c8800b0006024446e88cf000a002403088cd001a1a543e080068017314c07c8c5b086a2a3c50e83fb199230fc02b800a801b0014467800900c2236c466800311ba0052003c64f0072222c4328501119e21b4003887d015e017c46b861f151e0edc2a688f88013000c46e821d0012236c46c88cf000a0a2c50e8b8502d2225c2f3800c8013237446d88d906f6000c392836b143a164c10e8b85119e0244002828b0cae2dec44b88d7055e2334276863507d6058c34a885100220a3c00b80090139002e573800a802f0a2c10e8091019a0efc466819b001e1ff434040158516087434081ed007d004e5788adf16262d941ce88cf0e520ffc592802c80230fac31a8046801b1474466889f08ee1a7c34e879113bd002e02887f301c60132001c8cf0016003404787c911b600542c688dd0006004c23b821106f600c45d9801711ba236c018800f03c6004200bc1f50066056c087848b0891005646c8005001a0184467400d919a2374007800d0016000c00a88cd0023) (q (ReplayFast.packedGroup 1 0x400240038006138c467400591a629845a64003800a000c46d8578800b233c002800900c2233400182a5000e18ac04f83ed0322236c46e821d0122) (ReplayFast.packedGroup 0 0x46880031196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a00000808000000000000400000400a000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a00000808000000000000400000400a000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a00000808000000000000400000400a000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 85, 87, 98, 122, 175, 183, 205, 207, 219, 234, 242] 0x404000800a00000808000000000000400000400a000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
