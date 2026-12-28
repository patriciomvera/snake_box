import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf616c2581b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x87)) (.fork (leaf 0x12223c46889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c48851)) (.fork (leaf 0x1021842e851) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437869) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21a433865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be35c678c7)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742a84d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4581300)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c31827) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3545a895)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe05b924c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c31843) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x123816)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11a804)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xecdd2254)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xc21742d855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc34867) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x122814)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15226444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1101e9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10d1df)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1622bc568ab)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe2dbe37a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ca19431825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda19426845)) (.fork (leaf 0x16629c51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21dc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x124818)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da39452865)) (.fork (leaf 0x1d61ec35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744680d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x102159) (leaf 0xf05d9256)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x5a034)) (.fork (leaf 0x14224446889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c2b853)) (.fork (leaf 0x10e1a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b124a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021c434851) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0xe21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xc217c2d81f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xde19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3945a8a5)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12781e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea19431825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10f1ed)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd55a3246)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x139842))) (.fork (.fork (leaf 0x109147) (leaf 0xb5d64234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10ea1b)) (.fork (leaf 0x1962ac45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a626c49883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xe21bc3384f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1bc33863) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2b44e88d)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba35469855)) (.fork (leaf 0xe61ac33863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39853) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd1d9c244)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a432829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1101f7)) (.fork (leaf 0x13623445883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeadce252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c234467891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117197) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10116f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc9d8c240)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe45c124e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ca1d432825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf25dd256)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3a473867)) (.fork (leaf 0xe21b42682d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10813d) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb024a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021842c821) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1021c437831) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121892)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0xd219c32829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a472869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d4568a5)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1c619c31823) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd45a1246)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39471865)) (.fork (leaf 0x1d61b435863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4d62234)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10716d) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0xde1a433827) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1141d3)) (.fork (leaf 0xd619431823) (leaf 0x131832))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61d439833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1922a444809) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe9dcc252)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1141df)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac578ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe3dc024e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd7da8248)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f18d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf15db256)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x1a224446889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c31847) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x1161a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e43a859) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635469853)) (.fork (leaf 0xe619c32863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c428831) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xced96242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c578a7)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xca18c22825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1722dc1c837)) (.fork (leaf 0x15629451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x102175) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd5da4346)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc357f2fc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xde19c31827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2d44e895)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdfdb824c)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd619c31823) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21e434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1181f7)) (.fork (leaf 0x19623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12a824)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e234467891)) (.fork (leaf 0x10aa13) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10a16f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13683c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc5b8b3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1288a0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c6786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd9dac248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce33c63847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10213d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b452825) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842e821) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104139) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c437851) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121812)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xd219c32849) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5388)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c6388f)) (.fork (leaf 0xba1542681d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc4d82302)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0xce18c23827) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee35c5b897)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe05b9370)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe619c31823) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4561234)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d84d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0xde1a433847) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xd619431843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61d439863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x122894)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc758e3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe95cb252)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c2344678c9)) (.fork (leaf 0xbe16c2781f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1101df)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114621440))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac568ab)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43683d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219422825) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0xf21dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x124898)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31452865)) (.fork (leaf 0x1d61ac3184b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf0dda256)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102131) (leaf 0x5b036)) (.fork (leaf 0x16224446889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c53867)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1a433863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c2c857)) (.fork (leaf 0x10f1a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdc5b1360)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c434831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xce595242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728e3)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239454869)) (.fork (leaf 0xde19c2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1151dd)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc578a7)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12789e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca1d432863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1181ed)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4246)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3a472865)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742d84d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xde19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de33c5788f)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdf5b736c)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1aa34c62855)) (.fork (leaf 0xd619c31843) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd1d9c336)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d21c434865) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb255d2b8)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141f7)) (.fork (leaf 0x15623445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeb5cf252)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c234467851)) (.fork (leaf 0xfe17c2781f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f63b47586b)) (.fork (leaf 0x108a0f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xca58d240)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x128820)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ca19422825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd95ab248)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba56d236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12c828)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10d1c7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae35469893)) (.fork (leaf 0x10218428821) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021c436831) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a433865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394568a5)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe0dba372)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432863) (leaf 0x132834))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd4da2246)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d61b43584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5563234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x19626c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742d855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21bc35867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdedb624c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1b235469895)) (.fork (leaf 0x1c61ac32863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61ec39863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x11e23445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea5cd252)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c64851)) (.fork (leaf 0xbe15c2781f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x116a2b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac5d8ab)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be35c69857)) (.fork (leaf 0xea19422825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd85a9248)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb956b236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6d05a)) (.fork (leaf 0x16228448889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c31827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1171a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a839) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcf597242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x129822)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe17c2d857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1e9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c5b8a7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca19431845) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10c175) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd65a5348)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da39462865)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12b8a6)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc3d802fe)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba3544e895)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdfdb836e)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35462855)) (.fork (leaf 0x1c61ac33863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a8a4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e234467851)) (.fork (leaf 0x1021842f851) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722844c889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021c43786d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcb58f240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12581a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1b43582d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf3de0258)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140e1208c0089cf09045ff415382a62fe226cc15317ed12be0a98bf48957054c5f944a782a62fc20aac15517b512860aa8bd8891f05545eb448d82aa2f52244c15517a511e60058bca88eb0fe45bd447387f22de2237c3f916ed11b61fc8b7488d708ec5ac43e987d22d22234c3e9168d0fae1f58b3a88030fac59c43cf965610041e78b1c88cb100458c446194022012223c9fd0fdd111650086a6888727f434342e793fe0b9a02cc9ff00b1015e4ff8056883f107c50742d385a61fb45084441936218b43b1443f9426272c400890c885f280c050843701d910ae4268a0f0862100a212ca070e2e2a6c38a442386e20e42210c6950e29106638d867b0df9105e0788a02882b341c4018d0887db33a40008cea87af2f743418bde83a3074450343d5940603b401f80f287a3237c470839280cb0ca40328330877f2d445a983bd8c5e28220aacbcf07422f420a9cbed17de05460a886a10d46282c0aa8a1282a3281c0a8815314161a9450943bb97ba295c5ef43b79812302c0bfc17f031628143638a0684832fec1d28bfc81d72ef45dd8a531729002e0058bab1771002e20a80eb07f22df41e98b6f07da2d7c1f48b4f04820eec1de83bf07a20edc0058e931d222b7a005c00b15d90ede1db8afa87a30f5458243bf87a22c4a1dec3bf16450eee1dd8b3284830f5c5a040eb87f20f4c11d83e907d62e445c98b7f17022dec5b58b6d16c22d6c5a48b3b01d60f3c1de8b1b163a2c5c5858241161103ae5958b2501d6280a20ac3f907a608ec5d28ba7172a10445c68b7b16da2d645a88a3d16a510465ca8b7f14962e02200c401160e0e645844401877a2c2a1fccb7107462dca1e9c23b07da2d7211dc3f908020f4c1e783bd165a2cbc5938b1b163a2c5c585823b161110061f58b3c87f30fa45a543ed87da0fac1eb8b3e87db0fa45a643eb966a000c59b43e996860e7c5a243d787760f4c59843bb877e0eec59043bf87a20efc58843d187aa0f4458143d587aa0f5c7488e8f15b90f5e0058aea87ab0edc57c43d387760f3c58f43bb877e0eec58743bf87a20efc58043d187a20f4c7478e8d15b50f4e0058ae887a30edc57b43cf87760ef458643bb877e0eec57f43bf877e0f3c7468e8b15b10f3e0058ae6877f0edc57a43bd87762bf41de83bf1d123a1c56a43bf80162b8a1dec3b715e10eee1dd83bd1d163a2456b43bd80162b921ddcaf3076f27fc577400b93f62b82004c009152e002a1d6c009152a002a1d5c0091526002a1d4c0091522002a1d3c009151a002a003c00914de002a002c005145e001a1d2c005145a001a1d1c0051456001a001c0051452001a000c001144e000a1d0c001144a000a1cfc0011446000a1ccc0011442000a1cbca0113fa286a1cac9ff13f628621c9c9fd1402285a1c8c9fb13fe28521c7c9f700150e364fa800a871727cc005438993de002a1c3c9df00150e164c4800a8707261c00543819306002a1bfc8bd00150df645c800a86ef206c0034375902e001a1b5c815000d0da6409800686cf20440034365901e001a1b1c80d000d0d86404800686bf1f7c001435d8fb6000a1adc7d900050d4e3eb800286671f54005431f8fa6002a17dc6bb000d0be635c800685ef1adc00342f58d6a001a179c6b3000d0bc6358800685df1abc00342ed8d5a001a175c67100050b7e336800285a319ac00142cf8c86001a166c641000d0b2631f8006858f18f400342c38c76001a15fc61900050af630b80028577184c00342b98c22001a15bc60f000d0ace30680068563182c00342af8c12001a156c607000d0aae30280068553180c00342a78c02001a14ac5e900050a162f3800284b31794001424f8bc6000a126c5e1000509262ef8002848f177400142438bb6000a120c5d9000508ee2eb800283ef001c2ea800483e7001c2e9800483e3001c2e8800483df001c2e7800483d7001c2e6800483d3001c2e5800483a7000c2e480008353000c2e38000834f000c2e280008347000c2e180008343000c2e080008333000c2df8000832f16e400441698b6a00220b3c5af001105962c9800882c7164400441618b1e00220afc58d001105762c5800882b7153400441598a9600220abc545001104fe2a18008827b1504004413b8a7e0022097c443001104a62208008824f10fc004412585f60012091c2f90009048617b8004823f0bd4002411d85e6001208dc2f100090466177800482270bb4002411185d60012087c2bd00010426159800881c70ab400440e185560022061c2a7001102de0b38004816b059400240b382c60012058c161000902be0af8004815b057400240ab82b60012054c1590009029e0948000814b0494000409182460002047c1210001022e08e8000810f02dc0024083816a0012040c0b3000901fe058800480fb02bc0024077815a001203ac0ab000901ce054800480e3029c002406f814a0012036c077000101ae038800480d301bc002406780da0012032c06b0009018e034800480c3019c002405f80ca0012020c063000900fe03080048053017c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f6e14982708fb3282431689b10d061d620d6c1ad14091f5e4e687470c9d1f5650985831426053c1dd47d381a203341c847cd8f6a18b432c47c794060a7c02680ec8e4730fc3918c4081e703cc5014421940e1c6c21047c19136227c50f47178e2e2ca2237c46f176517ce2f98e588f7717cc72b43bf877e2d52372c6e516c91ede01c806b06551ec6185830f12f2252a3d5ca0b01420a7c11147a7941218ac3d1470f8e1e281a3d1ca090f161d722dfc95b12c216fa3c6ce3512ea38da1a6cd59069a356a3c2cc930f1e32523c1ca090f1219ec3b047819b3a22446cf477f87aa0e5208ec329023a0caa3bec72b040a0e5c3bbc00507291d5e667829d19991d566508ca3192632546438a6d18fd100e507840314921032291c97d0a46284a3a7c14f09711d361988a3306591d2650585830132088a02ac05514051cde4af86b28d9728244ce87690eb907660ec8a068c9305340a58a0b0f96281a320c40914fa100a2f5c9790bf6252a292c88d1112287a25aca110596130c241447994160284239c583044511ae292817309ed104636586d107250a7614e8a02843709dc1334219843608641c843f98dbe1b841c943d3896a284a1ddc52b0c8109061cc85ea84771b6c36a839282ab28243b08aa90eb9054e50489af021f19e43ac40f7814e043c1c840e99406105c52080f680170eec39b824102a60fa45f5815508e611ac005823b07a60fe45e58bcd082203a45c08bbd0c922d4a074cb5916da11e45bf8bbb16c203a4501447996f62da45bc8b8f17422eac5da446b88d62e2423c80eb173911ce23c80eb08e62e845db800b17991cde1db8c14877730a46138737182e0eec60c473787d22f9c26c850709430edc60943e989421cdc2378bb707d211cc5d14737979211bc5d58bb288df0fa45cf8b9d08220fae1e78b8487d30f3c2358b8a879f11bc39b874907d20fac38b83ce8e930efc5ab47378dca2d9a38bca03164a0154593470d99b6001c66e470b9a2a001468b47059a4634941878a0e8e07280c6e584391b911c063818701142238ac4b28e2c8e07281471585111c591c06715850d1c591bee73a83ad1ced11d673e80091cfd11ce2358b8f08ea1b941e98b6a88d711cc37d83bf08d51bee3728b68882b342420a8a1305ca341a111c22314151be650489af0d021d62372cb6101462d8a371cbbb177a199433083968d9b354c6b28d671ab2356c6a68a831a891b261cb86c787460e5235ec9af0e72267a35dc5ef0dfd1ae634a87128d6b000418386b48d6f27844b0894c8d6b0b1416046b392a62b144a646b18c4e1d8a357c75f1411136e70784db1c211ab641c83968d53232c353c95f12a11a8e31d86a28c47212c311861a8d4b17ec41346a390421012350ca0913621d6a266ce0f099a384234eca070e220bb415d83968d2f28343438ac710d11a3650888fb157e23f2343c861141919c63ab8a0885db281c30582ed0e2119be1ac8351072919b66498c950f3a2822335c2050355193e4cb8ac7133d108e1b68422845b08b45054643878204641e3464185c612c231fc8cd119e0e4a31ec6f9140918ee20e8a0e880f283c0698433080d18d64d688c3134118ce50780d30b4e101a317c20d031e169c14982648c3f053411145fb903a207c1c940558bf6015450344ff898613141ca40c1818203141c844f989f213fc50e4619941a219c55f88688c2f218c506461391ee2842308ce0f123e3842307c5530786183644e88a1072d182e3868a068c13284426281370905121650884c5026e1212223ca0d06d2218c16984468c0f284c16d84c30c0b12ec52c84b48c07282c0a382390449180616d83e1078517fe649823f192917f63338669143d17d672d85891cb917ce7298e55136628322f3c51f0bcd17a66228c5a8bcf0b8c1a140f581ea280a2f2c86b141916fe4e185be89bb137450e41d5940e076c52c81d48bc738fc1d48e408bc329a413345df9c1e38444908923072d177607b8a0281e3280c51f80f08147028c50145db9aee36222eccdd5074e375a2eace5f0ba9175e507836f08050eae1d58e688bab0eac73345d38d7e1a6c2c545d1938a26fc50f45cf8d9e27944a94405880a283a2e6c979129d172e4a88ad3129d172638e8721143d171e70784c71c2117164188a9b105d0eae73183ab1cc9170e3a7874d072517064f189f88b7f272450f45bb8e961d241c945b99512101215fc2bf072516de108826483b7076c50342c985920bcc1cb45b58e1a2ac438745b38806283a2d8c803142516be2038a0e8b5b1b9421245999382271c50f4235992608d464a455d8aba28322cac4b714f212e22c9c35f0725164614b826e8b1f0c1417f83908167284423f84870166130c1ca430986220c222c6c5210a461c322c5c3a10e8619dc3394581829e12c22bac743136226622b4c3a10cee1b2c33941d583aa281a2b3c7bb0f82287a2b2c8db11ba0e4a2a9c88b0aa5158e1bc837b072115761b488670aa7223c1cb430986120e422a8c09b0445153e34d88dd0ce515365038717155a1c422a5c0fb01fa0e522a4c843108e0e4a2a3ca0b045a296c114454582a21dec04d858704450da6506886306d2219a2a1c34506960e522a0ce851d290fb61f68cf48a7f0fb4679453b87da33c228ac3ed19dd144e1f68cec84830904603450784823012282c2411805) (ReplayFast.packedGroup 6 0x115c2258459142222f64d789989177282c1158a43045922e64e68a0a818f00bc06381710fc122de17082c0916b04dc0d9414982921fb2459c1ab14ba06b2458c1df03c60e52457c29104ee05bc13846058c0a284a455ca050072078c0d847378d9e1cda454c9ad1196266244fc031031a1f8218dc31906360e4244dc8d111a60e4a44cc7391411225e46887fd8ffa1f8a44acda91b2220be6bd8d80902f37c470145159bca370428a48159b4236c2409cd7f1b2520466bf8d8e901f35746b847d19a6a3522386cd351a9d1c1638687048efb32646564757993232ca38bc4e719051c2e6368c828e0331b464444a7894e316a1dbc3b7186d1bee60e8c368a270edc61844ab983a30c2234c4150eae357a20ac4150e16352a20ac41508d212ac2898cfe882b105469b44698df611a440b8cc48df71b2440a8cae8d93163c4098c9a8b1f139c4088c8489cf139c4078c6e89cf129c38b8c5c894f12242738c4689130edc2538c32876f12241db8c1e8057003c0068399009e163c01546ab830a22ba1acc359106e21041a886c88d1f1c940fe877c8d131f4434746398fa218e22f9c9810d5516ae4f589d8887b27ac45942a593d21a22046c2a501190ba621e82e8822f10f408b405d887a01722b6c5ab0ad90fc62d583f0850716ac141420b8b56082a044c5ab01110f3e1e7882e88030f3c5d784010e022f0a244c3cf09121bec5d845e38bc617ca410c5e31041206640c88209127383470e48919c163872447ce0d1c35222e7058e1a90fb37ac6fe48799bd637ea435cdb90a7d21a66cd8dac90cf36646d648659b3636aa431cd991b5521866bb8d8a90bf35e46c4485d9aaa35a242dcd571ad121666aa8d6a90ab355c6b548538a0a35021f6ccb907d9214665d83ec909b32446524847991e329241ccc91194d20d66318c789067319463d400b8016314a418c00b18a120be5d78488879f20bc1e78b86905f2e0c5cd44759cda11d2283ce6b08e913667368e70894339ac73843e987d230ea232c3e91871002e1f4800b18790fae2328c2087d320bc250850709b20fac1f48be8905f1194612482388ca308a23ace6f08e90eae73083aa8be739442f948219c9e17ca3ddce4d0f75206e72587ba8bc738a42f148199c4e178a372ce250dc91c0e71186e48d0b3884342453f9b8e14fa29dcdc50a7517666e185d90e06373a2ecc5d91bb51d5e6a3870b882a34ca282cd050a09140e6818502895f3404257470599fa12aa20ac5130e0a1c2c67d84151a151c2e3858d188e0b1c1469343ed99960fb2246ccc9091911b6663846c8e1b330c2344513902e144c3868cc10eae3342386c70d19bd205e6558815992e204e640881198d6203e62c87179886139e61784a7876e306a244cbc108010ede38083b709ce129c5f08bbf09110ede1db8c0c8e032eb437dcb83172d0efe58b83be8a832c541df44758a8211d437d8e7a88eb11d474145418a821c0437d8e788e0311d474045e38bc638f43808e328bc7178c72346e58dca38ec3808e308dcb178c72246858d0a38e43808e2e8d0b178c721453f8a7e1c0c6e9453f8bb2377a29dc53b0e06374229dc5d91bb9145628a87031b9914562ec8dd88a0b141428a84151a2514563858d208a0b1c1469745038a06141420a8d108a0b1c2c68f45038e0a34b2257c4af0a06105468745038e163472257c7051a5512ae25584af082a3432257c70b1a3512ae3828d2887db0fb4255875719b112ae3868ce6891b14fc246875719ad12363868ce488db14ec236875719a911b63868ce288d31454234875719a511a63868ce088cb119428283eb17ca12ba232c3b7182110062008503095612345f14401876e303a1dfc46d0dca0efc234840108ca1c5a22fc6851411115e22f8a1308ae2324508480d91a619e43a182b4887336fc20f8dbc830b10e4501412b874206140a4812a8d73281c38d86b89017283c1b984310c811aee1d08451026204aa335ca050e3e1aea311c39f0c45170650280390cd501e61cf809f00f1002600485c09013256c4b6895088331064502454f8742153a402c3c714f20f22401c3cb14820f1232bc657153e19723b0c26714c209aa3afca090ec22a843af416b874a13140a281df026e05aa078c0f101e9174e46e85d281730e8c05c47118e22281a258c4b114251d763ae8a088eb71d6c50447138e26281a38ac715140d1bfe37f8a048fc700043f143a98752262a400c91714251fee4888a128ff3243450947f5922a284a206c40d141d102e2058a0e8813102450747f190ca2832160c001058118de0518a010c6d1fbe4338a0c8c2b000c30a447f88fe28423f6c3a1025511261d384488fcb0e7c03c47e1873200aa0ebc1d7140d0bf600282fc890f121c508447d88fa2842241c483142112062408a108fbf12cc50944bb8976284a25cc4b9142512de25b8a128ce70e940b541b5836a28120d7c1af140906ae0d58a04836306c450241b383662812222c15108890ad61d08672844f089c50542298452282a112c2251415001e00382b4845708ac50547dd91fa284237ac6f514091bf637e8a048def1bdc502461b91fe28421d6c3ad13e116f63ac8a0881df03bc50140ed81da280a264c39f0c35123e00485bc88df13242678a1c87d7123c2378bc501d62f1c5018bab175e2e641f58b7f01aa2e02237cbab08dd))) (q (q (ReplayFast.packedGroup 6 0x1222075c3d7077e03aa273c3d7077e139c6444835801620d2419c00b106520662a088188bc715042f148218a822082372c5410dc91c0e2a0870290fb1e3443e4ae38f1a21e2570c4390a7514fe21c8dbb0a7d2b7e3c68de68b371e346f4457f8c8a191c1c942a18afe147421a82a10b36123a56ec6450c8e0f4256dc14d0fd92b661c8842305c20f0256bc183030e0e4256aca13029e08aa567c26d14a209ba562c18f03220e42561c6dd0bd52b063a0873914160a4454c8a5104d92a9e3aa8c6718e119ae502866b0bde1c7c55347998f361e641cb4abf885a16ca2d8c78b02a90b9617285b0956f21244258392947f27344d68a3e9563280c05f80f2954f2a9c31e4aaf9ab20d646ad4aa98062235a552c3db07c628723b0c5a913ca1d82551c307061a0e42156ca0712f20ab449648db93ca236a320c641141d230e5058583029e089245fc8c3117e1f72550c189052209b254fce171c3218447008e04953b0a4c05e826a95370efc1eb84890bd2129c3918c2c868f0d1c1a48a1c95331ce43a08a0b04260a441374a338a823824519889310421c0c54bc3ab103617545464a9587f2252a39dc73b14112a4e2d485a30c9d2a4648f84d714252a2e507830b14af10742dcc5b90b5d20c63f4861280170f5c4188a5718562594545800a94af1194005496583ce305a3c6cde111c6378a1ebcbdd0f1a2f745ef896507ae28224b2c13914091e36508845f17bd15063c68a131c6e259452b43bf95220efc2f88540952328142a0803d077d2a36739847495170fac1f44a87817a0a5c4de4a71817a05ec5384a8582fa29fe28f84f694fb1c8c60c4693940e1a4c3928714925709f44c885bc805f05ec01743bb8776284a494c92b12520e5a53dc1890316253245ac1df116929d64e688d5134514b6296852112a90d961b287f494e70b8c21683ca94e3013c017c02f0fc129be4e789aa85a72834169862d0c2d179654f85e494bf0dd41b387f094a7294c54e88d0808b00b402287e094bb148427b4a5792f2281a468ca090f122342529ca090f1219fc357469182f6281233ac39304761a4433a4a4f8f8a1efc134816f14090bce2de82f30eb9246650487bf1231229e4538a0c8ff300cc3f042b985720acc32945b58b6a281a03dc09300f50d961b287f894971e3c1e74a49896212e416d80b7072929066b9896d9b0e36544b64a3f9186266a2b0c5790ac1260e14889828013271c0044a3d8e360e5a51dce091126258c519ce171c32171c6ff8e04945f0c3418389d883eb30fc0fa8c40945b284c0a284c50b291e466498791192928ae3918c2d0955269e504878b0c560f3a200cd811b22368a1e7ca090eb62a943ae40eb879e03ac2004977941e03244bb89a70811264613b8991141128a669c8d4c8e5f30fc3978c40944f19ec512c7bf0881250e4a489431331288e707892b1c21288649d89351331079e61f81e71881286e6ce83e71b3d286650283951162285e01a88e4942b25ec31e4a01856e18f24ffc58305c60f0454583cc8ceb0f4433a49fd8b0e15e44d549f994260f4c53b84b893ef37cc70249f5940627ce05080ec93e3282450682c70c561a824f7c4a10a0d27b661f872b188127ae2c28577135527a66348c7092ef107450747938752287a306cc930f263252167cd9d0c1a367a163c2cf058e1fba004c9770011277e17084b0898314b450344bf9426089425c84c109fe12fc1198a1c86270c5c189839093b30834107839085170a2c13449d390562b0441649d18cee0e4a4dec27702de09a24c7ca090f12263a4ddcc3f0e4a31024daca131c02171c4458e071c2e258a2c3c9cb0b0e284a4acc4c112b126ce6498799192926ae4ce8ad3133525b6434889510d636d443c853b12d9262e4c58a12934f10c450149918d0228124c7ca0904fa09dc357867b1409263615a839293170b8430242f585ea1aba4c4c98914050a6614c8529091d19d61c986750569262614b80ec8d3b36546d3407b80f61f92156c1ef03d20ab434e498799ee1e7467c4985852e260e0c48264818f01440634981941e032420e8405061a0c1c10c45b7852616da09ec13d143925f637b82b10df925ee4ad8961143d25d6208894c92db222c6f4896312d337dc7038e1692cb38d42968e3692c7206438183ab103612842ea850692b312fc50e49578f160e5a48bc917142525461498a02927b283c2048a7f080924c635f86c3072524be6388c86925b17dc4bc882c924717dc4bc882a923b189426449198cf616f248bc4bf0a3612e2310c621099124561328a5f04d5244e31687bf0ca9244636286dd04362812487ca0301a60a5c079490d8f72239a47fca0b0b06053c3d548fd9406034c14980ec91f726f450648f98b7a0b1c35748f7907e20ec50f479d85a62832356c6ad0f321e6c47b46ad8f2e1e6c3ce87990d5a287a47bc83d072d23d64b7895912a923ae280803b06510dfe1bf8381143d23a610888ae87070b9444283c087030e041c1894e91cf1b043d748e5940a06bc52a81b48fef281408e88b1035d1b5e0c7819108451b4e36b86d3072505e60bc83908fcf1f9c3fb87e2881f10c405f840e91bb1144227839091b71b644bc894a91af0cac538832e91a71f741b5861291a319fc3ad48c98f661b3c3d748c7941a18ac3ae82cf0fdd22be06488ae917f246c48e839688af) (ReplayFast.packedGroup 6 0x1e143a88a0b18ae317c5534b7d9c2e36547038da716f72b845564b7998321bec5028c491896079c61584aa96ef37fc4858e0096eb032413b85e096e70a4c50145e18bc209a25b8c41f0fdd2dbe179839696db281c11d860a96d7368c6d287811b1a204233eca050e3619f437e4b69807a09025b3c373141d1b0e2fd86c2859b0b343294b65883628725a5cab70c7d2b8e0648a8a94db35841a68af492eb26b4535484d92be25d241cc84d1072324c64a8c8b18fe29b463e4ad5942226bc30940178022005c21182dd085a0f02535c999157a26824c3ca0f06da2afa25fc4bf14151dfe50184230862190c3bf459b93622832031ca11090606cc0d6806309fd14fe29f859a895f14fc571446d88da12ba232c465189921f61f48c4e8b37166c43e45058b3637e2281c503130e14146a14a5f8a0634fa529c5031a79293e06b8b4a92ff035450144c192fe13023e2c7c51411292606a8a0293f72924509463f835218fa2a4c1a70a9126460e988df0bf61e743f148bf917e2842463c8c714110f1650585830132151c04383c493030dbc50748798b5221e22c3c9cf1416272c2c38ad4916b22d450246f7941e10b4180840a84fb09dc13e89910ded24465298a0891d31ed452746918f6a1f143df869104d122b65358980913f1b6448843838b0a0e0a44bc5a311d1213e42788968e9f0c4444f45e5942615e43a7456b91f615aa269c8370cde210443544cd9c1e384426684d2805f031401744b3841e035c1b88078801322b4004436786ce28341ba85e514bd048e227836d05c21ad2089ca130226048c2594085877a27ec04246fb8e0a1bea5b1ca03012a03ca4dbc9b714152d861498a0a949b272c4d040f5940603d452680ee96bf034c204493d941e034c49e4b5d936226725adc13f14392d6622d845d07211f963a089988197032c3f24b578cee16f2486c7cb0e8e24325aaca090c5a1efc37c4ae19b6a2b825a9c8e10ae92d460c3805180a21f825a7c8cb135a26825a6c84513621ce45374b4b81b20e425a4c0c901cd279e50285ed13cd2d1e33c82b4968b23545494b43868e0cc221fc8d512e210fa5a0c39913b12cfe38f8712936f0a4c2a343ad936e0eb22b0c2110ac12ae65048ab90b792c7e58f8a10967b280c14980d3086603ca59dc291140d28de50180f3146e03d2411c82315c52ce66988d38966f18445094b358912129c2f481e7185528e650180f31472177256fcda30bb32b7c6d985d8924b24947084a3d8e3e28f2599c2f9072d2cc65de8bbb020e280a597ca111bda37cc704889310320eac54685d510362a7e54f87029507171c2ef8a1286af35641ab8d5a8c7f18fc3f487e286ab356c1aa8d58902b35645418d5a8a2b205428a4b2d9bde37ca2d2c5a5141d236636f88d912952cae50281b5146a06ca47dc8fb14112ca650984c5028e27e2593ca03052603ca592c17702f60e42591c973164308ec4a54b1f8d02257c30945498a92247255ccab90ce12c7609083949637282c63e87851633321c64e4b179426148425b8a79123d25a62cd8968962b020c40245ff83c606da11ac5ff046a287208dc4b1023612e23c1ca090f7e1e0a588ca090f120f3a237c031162103fe07f810108de152a3aacca30eaa31f46434b13941226c4315867084db09b452382648c6b272c31a4b11872203043f046c38bf21b0c30fc5ed048118363c8860d072d134e2698a1c89bb282c2c1861e89b7383c70884db09b91a0e64987991929080e5028277035d07fe0ff8203143904e609c868314092c3e04e87e48f6f04743db8394961b369c70b8db51c0e2b84556c59b1bed18a63148396948b284c29084b0923f284c29084b889ab135448f8a12900303b452280ee826b28240988135140a1ecc2de43a7874e287a3fdca1310022ab43fd4b0b81420f1a078c04901e12c263da862d0ca924a649480030729268e3a089b113452c1e0018b0587c20e52581c74114112c064d885bc85df0bbc3894aff823e04843a641d7940e075c51b81d895f72bec5044133941204cc09885bd135e284257eca05027206c257dc7410df1117e20b807101d904e609c845f14212be657883d515ef190c1ca42bf850a0d7c15f4af59a8a358c579cd310fa11cee2bc8589133d084e39d821314152bc650180fb012e03ca102cc3f188207f4102839495df10dc576c0a1078102be0d680af035d290607f8101143928ee092839493cf2814340895f0ded26d6700888b10320eac5758e071c2e1c0c40d85d513ce2a324b1c03302f606b243cc5a3115121ae1d283968f1b28344d882d28a8328342f287f08a7714ec2a08a3a8a7728442a08e0911262a7c4b144398a8210e43c68d5310aa176c431886b10f226d46fb8de90a7636d46d38d951b0a1b346ba43eb8a8210e43c68d671aea358452043d787ae30b45038a051832079c1f58c35189125b62a084390f1a25b2575c54113692ba62a08962904710e443545158f1a10e428a46858a821a122ecc4390bb11c161eb88228d93261c38244af930e12ba1dfc3d7077e1b246594503930e140a429c98710a511961eb846495cf0f5c1f543b7877e0f5c1db43e987ae0fa220ac3d7130e0efc20a471787ae0efc38b458f87ae0efc2c74469877e0f5c4c384691ae1144e1df83d70a252b961df83d70d9232b2253c3d7077e129a244c3d7077e)) (q (ReplayFast.packedGroup 6 0x15402c485f954e2ff22fac5f51732284c2e38e1f0e021c2c64e885e92d32e642fa8968951b17d4546453b8bea141429d8aeb176d035655380d516692cbe2fa8b2e936b17d44da4c518bea14ea519c5f514650fae5cc85f507d510e65cc85f508712a6e55380d5153525b62fa896c95d317d4574480f9732203a1dfc0d5154e0efa430cb9910c1176e5cc85da876f03541db471781aa2a9c38b458f81aa2a9c2c7446981aa2e6455384688a2703542894ae581aa2a9c57244a781aa2a9c253448981aa1222075c0d501d517a655385e889cf2a9c06a84e6906b2a9c41a400b954e002c6318c7a875717d41d545d58bea1752627cb991ae531365538c60988f2a9c62f4c45973235d261dcc3b066118fe2fd863e97ff0cc445388eb17fe0cb25a3c67702722d1c07081ac988705545d9404380861f8261ec2b9125930ee4538bfe85930da41644c398866034c2d94b4396ca2d0a4abc78912ad30de019802a9867229c1944c31806603440154bb38eba1d7c47d8bb2985f00cc5e74c29827216f2146c28d02062d8a613c4310bad04f6241813d184b11fc0ae848291d710744754415954e2e6406a8415101e30342344a978bea208454b4c2391c6235452e8a129843327c634870a983f2e740d74a458b06291256ac67915a91d5e3ab846c982b281401d8c14983b23543eb4c1b935e1f9260aca050262304e28581ac807f00fc03381d480d3020c0348b1c9823150c46b4c0f9416053c45d412d828204b43f643278a160c9a606c8151a8917d62fa8c0d1426396c4ea8e5c8beb17d45054c0d9cb6161472e4833954e31844194c0b991a1d5221aca0309fe117c214843512b1242e0a88585121627e2604c9e511aa267a17ac2fb05e91d4e3c7823d14150b263a987cd0caa0abc1644c078dba05d450349d18bda27425c0c5bd05921d72553cc550426315a343ca0b18fe322c5534377941e032420e840486cb06842fc8b8086c3019c1ca42eb98122d9c5078a1312e60d941758a0d156e1b6c4ca87b1180e0ddc1b0840d083e1a1c504463981aa18e2604c37706c21502603c431140530163e98a02980710c4501491b8b52168c4d0461b955a381a0c0ca111236186a0bcc18102f130063e885f18efa1b2201ec5f1007a28125ffc03d0ca9290e1e48a4307952ff606a8723140a08145988b3497f7324c11c8c94953303240b7827715312fe611e8c67192a31c458c47fb8526034c48a437786c60ddc3fd4b0382fa0a4c10985a701a62c0c1324a81941e102c54084089307169c4c14bf7817e102a5c0c5fb13a51eae2bd87aa96ff18e406acb7f170203545014bf598e6321c5dc436186c20dac3fd4ba581422e925f9ca531aa11a1e316868697e302fc20449dd8722027c1e04639975603aa206ca0f081a294420546378dbe0ad2161c2c30ee20e1c31b89d70c722772030c06100d20cb2014c05f00520cb25b2c41316c9157e04b855e97df26c439c89ea90d70f8444e886a97db160c4f585bb14152bb62c18aec95df0b8c2c18aee97d7025c4024be99ab219bc6ad4be79aca1b346ac8d5b177e34e441b868317cb11b464e8cb097c73564269c4d31ab5217e3ab877d08da1b2452f8d3b10b61b3442f455f87ce20122acc55f0ab2099a5f0c0b507290296052822297bf02041ca4abb9576265a5eec33d06720cb25bdc70d14d9217e6ba885f1b0a218c6ca88231b4e2dec4da433b80aa0cec4134af781022bda07ac06901e92dbe3d18b6e97b70154027882c97b328343168bd890fb053435d446d90fa11b2364c87d0d91123643e848c90a321f442843ed90fa0fb220ac87d082911a643e846897b328344d8861697af1a3c3874abb957626825eac4dd041a282a435c86b07291e665ea87990f1222ea5eac3970f321e2c45d4bd391aa25c44aa46f3941218b43794bd1852209925e7c0d1009a1f825e6c0a1164d2f2e34c880c964325e45904bc991a60bec1cb4bc7879601d41e04bc58aee16144cf4bc388460e4418d88b6978326c4422899a92d334e46a986cd10aa35d442f8d8510c636544118da711162b844b48ae8968f19dc57e48cf919e2d1a546cd811b2e21a4411888b10320eac54685d510361c0c70b8e07155a2b846d38895167f1e046c649e999421d543c289e889ab135454883949543281c2fb8b3e948f1e6450449839542291c4c14731987e1cc46204bbf9ab221046ad4bb9993e319c3854bb79bda37ca494ca9112512cce4be8b330df9125e6ff84971c012ed67098e150c2237bc40b4bb388fe04e609c8a089763282431287450b792ebe2fb871f0e2118a63148a0c975b00141cb492989aa24a2055ca0b052608a40558222815b02b425d46298c5215725d3c7c50b792e961498222974702041144a459426053c5224ba1812a28e25cfc7430e8a0e4a53ac73914e92e7628685111422257c5024b9b814210c41e0487d997e1f1465e43e990fa0fa45338c3487d30fa46264a67987e31046168a6718552e666b78b671ad92e5e2608b9392e2284a5c8ca09135e16f25c7ca090e8226c431681390f6a16f2291c5230a3e1fd25c6c8cb14212e2e27d82c506512e260f281e114392e1e187840495672554559894a970b28244d88739079d2e0e501843107a92d5e50983bb0a560b8c54787de8de728244d887bf0e862d5a378c6f10de616f23a8cca1192a) (ReplayFast.packedGroup 6 0x10f650489b9054b1a0455c419f940a1c7c2f7863c804b0094507413d985610f4503402589da13ac33980250856280a012c4eb09de19cc0128181027a28444d688cb1bda13a427184ed1406067c654828b088a35145048c6712222d543168785106a306457383e9189a31d441c83ed054a13ac3398a0309da2e62152ce491336250c51f8a6f1b5e284c7008d8d0a42145c28e8c5d166a30ac6bd83690c3234c447586e31082106c5b28853172a13341f28b7f1b3a2de46238c71181632d42468a531aa221542ed88631046222c23587c50bc231f458d8cb108da0a94364877d0e162eac253446b8a42281c6218b6f0ed21db42fb858c855f0abc32c444589d613bc0c0819f135a232c27484e309da11ac53f8c530866281c50989cd0d3e2824291862d109e16cc4768ba70ab1067e27684eb13ca2e6445441818e722822012c67309da13ac012842b140500963fe84eb0ce613bc50585e1141218b43e2813d1422201c5c88139135a0bcc27184e91886054c5aa8b75119613b45cb8a030b6e18bc149899b1152250c1328589070e278c0cf820f1056281c0c08a13004a04f43398a11119626b450587fd09d613bc5ba85e10f8a201c50185b7052609940cf8a090c5a138c274882b0302284c10789470c5e0bcc2768b970fe62f0a012c9d7014210c462e8bc313b603b44638369004a17cc02a8397036211143958712908310a420985ae8303281c50888a91276251c4a1899b14060a4c504862d05e613b45cb8841030202842188c5d01da231c3298055072e30f415889070e25213e3498bd89083280c504862d03022e0405084310cca2c9a415cc6d1405201e5058b0314051ff63fe89e5027a284433984ed09d6201c454842b1405201e3a08a088ffb19cc27684eb1732280a0a9ca090c5a054a3f9c7f900660154194832d13a6229c420855c821f18b44dc810e880b229c20247258daa1a6446746ef80661fe40de81b08dcb2abc6b0443d8a2610f2355c5f904810bbe2fc82ee8d27229c2d7467f8fd21ff2339c0d3140515e63a9839488c3286c1ca84479b3a0f846cf443d8bd229f406a42a59a8a34ec3668d4d188a2bd46c282a4886b36746cf8a1b160e0b3a1c6c12107850d6650881eb03e219fc45f418194221fac0c043538fd21ffc3f142f78e4a1cac1cb42ef85ee0bba168c7e9109d0ab62c4857913410a966ca8c4f1b4e360437242519926327209ec13d141d091621889f2833f280c1098c5318c6282c0278a69085d04f661384e309d2319462f821309da31642758a030856251c4d5894304a213bc5cb8c6b141231b4503862d027a1f143df85e104d2282c14e8a6f139a284c62e83690c2e067c0f582ad0bee0b941a9846118c2182c403875b05a20a9409c88f30885067e50489570eb604e44798b2b00c61a4c63c413d984e138c2748c6518b2317c50184ed09d610ac504862d18da281c10989ab1286310c3f98c5f184e319462c8213140613b4275842b18d62824636862d0b7a0bcc50388eb128e26ac5cb838d04a2317c61384e309d2319462c8213140613b4275842b18d62824636862d188631bc13c85bd02720bcc4758947135613bc1458b971396284c28b851d027a13b462c84eb140610ac62f8213184e138c2748c651356272c5098251141231b43168c4318de091413c85bd02720bcc50384ef051601542fb855316e2150403288f3086904f64e9813d11e610f445385af06620ca409386ef06b2067c4ac823f0ce510f615c886c871b10c462e80a106d2185c3f788c711fa23cc1cb8055187a0ae41a9882b088e0df41c6843d0d551fce5058769139a1db4509858d18ba17dc3f94c7987460e5a3f9c36916dd10f621e87f28ce7051c339486d8aa621b209ecc25027a2d9421485ae886b10d42414c6f941218b450389ab128613b427784eb172e17846308a0b0bee2dbc62e8368928f25044a3899898db13a427184ed09de13ac52e8c2f14263154505820d0862316a635c4e309da13bc5ad8c6298cb26c45044c6389d613b41098c531416261c4ec4c618bc209a4505829d0eda182a629c4e909c613b427784eb14fe2afc6298a1298bf3164613825109d2138c27684ef09d62454133829d0f8a28244d8862d140610ac4c28293140e282c39c8c551886250c4d58a130eda16342fb8b6f06d231764538b3498b7108c2d94c339866196255fcb67157d31660698a0298af0da4163839698ab1ce4629c9cd1355309e5078c2709da13ac5cc8a02984f034c5014043805a010a154c2a90ca52ffe09c81b297fb26e44884bb7906e0e5a5dac27305130a24134428b84e60a2a5adc0330fc20cdc196406197762cc4030839493df17e45b44821942637fc7028bb48dcb36445708da3155a17647038df31c2e38144108e1307561b944f7881b90361752575c329065a04a45ad46ef827e283c5b28a1d024e16ba128c4e309d22e3c37784ed04a229242758a0308562b744f28aeb13322e666138a0e95d71ea412846ef91f626b423f4251941218b43da8741136213a427184eb0dde310c2de8aeb04a2202c5014aeb89da283c3da862d136213ac57588a704a216bc544840495d723ac16446ef941218b43da87411362138c27685bd141e2ffc4758aeb0dde244c4538b3514052bae27784e3171e06b41918a0f09da2bac5014b35941e2bae2188632954f)))) (q (q (ReplayFast.packedGroup 6 0x84c4df89c50bf62f4c1a988f512962c844ae8b9f180e281c121825915822a643e286570bfa280c21880a1121d1df63858bb90ef92fde2188bf68efb34c46588be708da311469c88610ef929d62188b0a93670dbc2d18b43140525b614f80ec9003028414f88008efb36346d7896d189e1954364877d192632544d9823914ea35ea669cc4f080310042ec4b7b98fe32745dc8b7b0d0533466a28d4c999f1b243be8ccd99263254341823d04721dda5f8c43117e109fe0f0827e9807141470346c39492300c32045a59426282436189b118aa1694507836f14062d0e5a18a0e9077356441d8d5a999720dc1a886c915f633265cc877c991f35846ac8c19140a19546b086c91ab61df441b8351191d331e3e28ab8991f2bec2c7485f972a306464785e9000a217a5dbcd591ab62efc5db4b7b93da17a232acd3116f50abe1578654998b320c1ca4cc3983228145038c2d03ce309a57aca0504ee304a40acc4f102a2bd221ccdaf087133066a68c6a997f22c45c48427178d0f0621883c0997b36746cf8cbb87ba0f9450e4c13940a00ec60941cd985a07346154a71862e29c265ccda710462b8455689b49967124c24884c5134532be502850b12c532b60bd8177084632445924cab996a1232653c87d149d329650785a9194710c406984230c81325e06c8423192d135670784d51c21326e0bd817713b921ae1f3886a993300ec2774c4980d62c725c6cc49188d2b2e4a78acb12952d6e5ce850b171a254a02bcb9701b20c345ad80330fc20cb40148057027e017429e8532992f035c5278c91954622da647cb95183228142f480d513761b8a644c17710f9277621189dc990b0a4c1374975919625d2546cded1b1a365443488231422360444a8d9115c237b45468aad1c1e38445118b2f09ae10d456f4c83812e0f9c1e14c81955a17645974c7b81b2308a637c68f18812c165828b7098db07e41a34c59861e3162635cd61189d318e4d887451331318601d820298bf0a7c2174c5d8602295a2ddc9cd0b76193a62cc4ef141d314e19c833d0e99309e25585e898470c145ad430f861e283a610cd811b2130066ce8d9f08c20f941ee81fe97ff0d1417e43c1813a0f023f9c3710fe6108a3f2c7e51c212f0e21887d30c812c3e3e98b0e87d7354442a85db1a62363469c89691a9a36746cf83eb11423564269cd5110aa176c6988d8d1a7225a46a68a1b09a60faa53acd8d155e10d46b28863188a208c6c2888b1b2a29d25d9c5e918e50b9e32183c105ca0b9a5d7c9f312d12e662f4870a96d710c45014b619b3a367c50d886a968710c40698640961b1eec2ea4b079802203a574c77d0d921f445f1880e924334ec6a6486b914221aa104ca071c1e384405b892109be0824574839496071c2c2f841579ac2313c6c0413b8276055c0d94afb987e31041028ae987460bda54bcd8d191627a465a848d14a6321c64e885b1aa232c46b2846d188a34e44308d4d07d528ee6398a3a94eb2c34574496392c6281251dcc7d1636321c6104a219be628566c88ade940330fc2f449f3996211b24edc5e918e6321a4d1c3cb178e28ea4c2c03906960cb247dc0a1015523ae6ca8869112a208c45fcae111162ab47038e1710db1c0c54b484181421f1a160c2dd05810f265528093079120ae1808b65068e0cba403c30116851ff61988a35065d0336066809d01d91fce5518c2e8fcb137c27083948b7316e45074797941e02fc545475f975e281a3a7cd831b222dac6bd427f84fe06ba38fc097146d02ee02680bb0e9d1c6e3ae875b0f8a2ffa37fc67b0ebd1b0e4d88a748d270284400467d8cbe2042339c8d513ca272c4d1465f8fa2203a329c1390ebd1866504862b058e0f3a277c41d065113b64008a02859326c43f242678b5e2dc2072cc930ea63252061c2650186099a012c2c912fe009450284ed09d6282437989b101ca2b744f286470e822adc5018b991331039650489b1004a18b4164897f09da13bc27580e50a42281c501842b18ba183c50286c514121efc27684eb17320da42748a21033d183e109873916c20992072ca091362009450287bf0c5a0b244bf84ed09de13ac50988d5140610ac62e8b99166a31541b48a0b0bc20a4c07282650426250c4cc84e9127617bc31e82b7856e194a274ca090f7e24644638396859313b41648c5d140510162028a890d25138e4df89a0881f28142e48a148593009450282c90f7e2822164ca0f004a281430c8b5509d2138c504862d0b1a310c16489b112321bcc36284ed09d6280c21880d30856103c0698b98881f103c46a89351426067c24984910a460f4431180a30c1e1fba30cca0909de13ac10987410e72282c5078a030aab0a4c069826487b7025c08283db017114765d28a0a88f3125423c4445934a26aa201cd5911ee356a164c025140a13a427184ed09de13ac5038c23141e282431689b10592084c37c89190fb2310c2de847f0aaa280c218840f16ce212c424840313a2244a207c9b10c5a26644a1893b088a315a164ca09136218b45038a0f09de13ac27184ed1846009450284e9140614744f28afb0e822ecc2de80d308562664164836f083a103a2f9c699056916de50286c512be19f22c6c487090623ec614455981a62e62291c1990d85147606989848a2f1e5c50f446b940a1c6c33d86fe888b28142f78a010cbd) (q (ReplayFast.packedGroup 6 0xfa46268c7518fa322c6508cb5091a34c4529883310720fb428189b10e7226ac4e489c305ce38047248d8d1c3e37b432b885b0bb610e470f8d8d00b232a42ef8e49141226c450582e70052319c0618a0f01e635ec6d78ded140a0dc4656862d0f0a306457383e9189a31d463e8c8b194232d42468d3114a620cc41c83ed0a06380428c8527067a0ce43fe83f70836104c5b88b7f16f2311c6388b1b196211b429a8d311c3e28d4501828b092a20aa29aca030516125440344399a8a35446b28c451b0a3654434853508da32c458d8c71188e2dfc5bc43eb942237bc2e3850b0c122dfc5bc8c4718e22c6c658846d1a720fac2858d7b1b1a0cf44c2846108710fae6a28daf07d51b1e6d38d4d15c2358429f8cd30a751a4e502850b04ee326460a8aa2892b13341f28d9d12d103ce0148b43140500a66548a0914161e1460c8ae707d231346338c7518fa322c6508cb5091a34c452980c3106620e41f685030bbe1ce41738e4900b236345028e1f0052283c43c83fd07ea28446f78daf1af6171c285860900ca11845bf8b79188e31c458d8cb108da34e43668d53188a21544308d850d8d00a650780290862280a014cc1915ce0fa44198c4d18ce31d441c8ca907da2824505878518fa322c6508cb5091a140c6988a53140a01642ef89b117de283c528873910f2284428580c30c1218b40798d451aa221546d785c71bde26ac4e489c305ce39246c68e1f0052124c241858d02721f0c35086570f12359421a8c4510c2218c41189b5155a2b846d38d951b0a35ea014ca051412282c5f78739178e0f2c0148693195900a643c8a051422142c304812314a21a4c01481310906018c24a824b0d751b1e4318d9519711a4e1e08a0280530e4455180330ff20cb40148b1c81e70b8c2168a7306021bdc4c28bc71609030e50485df14161ce447189b1133227844d589c913860b9c7008e4900b2387c3638a0f1af60db41b88a8919522824505878518322b9c1f48c4d18ce31d463e8c8b194232d42468d3114a61ce447182e91b5e122c707883310720fb428189b11b1a18b4079836d140a0dc45928d7b19522824505878518322b9c1f48c4d18ce31d463e8c8b194232d42468d3114a6122c707883310720fb428185190a4e0c043498ded06720d043fe83f716e21fe42118b7f014e2de40618c4716ca31c41f28b1b1b3a2eba079cd450cae354442e8d650bb631146c28d9510d21df4504862d140a2c94698873911c6283c1748daf18322b9c1f48833189a319c63a883907da1e146458ca1196a123428184510a1623745518a4f0066213c5bf8b79188e31c454b8def08e223cc079477d942237b429a846d19622c6c6388c4716fe2de2363ca0914161ce44718a0f05d22d0c50140f381e606b2349cb2508a2142c46e8a4f1845195e504862d141235646ad8bbf11ee20dc3de8b6e8bbf283c2d1836f1686280a2eac5e9000a2fe410245a5977a042c5dd44699a9a34c460c8a05191e313c6c088951b222b8429f853b0bb21d3c6d1865708d114d66988d391a9a0fac4118e0f1c22288c26b85348a7335845368aaf0d9226ec66445378bc61a141d587bb09b2175423a44818902284229acd8d086a2abc6d38d6115c2313c5568d8114423142243c1af15fa331a240c48714aa1202298c0cf186d07fe0ff839489c30a5c13844df93ca0b22174c5a90b4626c44cc42e793623152121cc5f1405082e3c28c7e8413332436441c99c1e38442ef84e109be1b1a0dac8e5036a04e4309413f8d26280a02cca1300b2283c50488d513ca26cc1644059941226c42d28a0b140a090c2858a0f00b200ec20e8277019231646298c99064e28bc09f8209060e281413b8a1311aa2e5c0cb85a912360fec1fe85371296162429e8c0705d230540e482e684132dcc13540598fe639245028a090b4a284c50782430a1634c460c8ae707d220cc6268c6718ea20e465483ed10a626c463f8a0b1bfe2e5c70f862d16fe2de4623868718e232d4643848d14a601645018bab086202843fd80d305262d0c5c188fd0426083c517820d109e0db41a08423164a35140198c2f0d220a2c6a8832d140e30ac2de8855027e12ac4798afd0a6a217c6f785390efa082c10441c9813e2a8a079c7c5172101663f98a0f1426235450489b10b4a282c2d48a51123626642c4821300b20fec1fe8a0301420a4c0558b8304522bdc0794059941e01642188a0280b3284c46a87f3141226c450785a91332084c2d28a0b123616245288197140a090c2858b97140602841498ba501562e0c11480f311fa020402a834103920e5429886430a7a0fd402e8329006601623f9ca0f06de168c5a18a028fd7324c64a8579847215e232bc44715f5090e5098a090b4a37fc6338e1f142237b43088a0f048616a432b85a5141e090c2d48a05141608443fd8a028caf39242baca0b140a15d451787fb140515d65058ca91a62306457383e91066313463a883907da214c63f8b7f16f2311c6388c870d0e32d42468a531b5e281412c8d451aa221543be8cc3140610c43fd80d31686083c106884f06da2c943f98d7b0fd630ac1f584ab08da2dec65842599416281450187fb01a62d0c107820d130e2c9461884228487283c5088a1311aa28244d885a5141628145cb8243140a16945058a0f0422168c3fd8a02848726644d08c630aea) (ReplayFast.packedGroup 6 0x177c0148a0f04b22844091850b0b8e37bc6d78c1915ce0fa44198c4d18ce31d441c8ca907da34c44298a090c5a26c47248e1f02c2084c534820f041a28bc4ec8b25149e10140198c230ff21a441b4832d1a8a073c24a82f3118e16f45bf8d7b185631fc1cb813916f212ac64589ed188e1d442f48cb517ea12346588a5308da134c7008497093e120a0b0c057140a00a450787fb14050236503816f05220e2c109820d145e2764527869118521bba02bc059140a177c0148a0f04b22844091850b141218b42c189b1172e29442d4823f140e015c64c83fd07f628bc2568c0704ae2c9464d87b1073e027c25488df07a2088c2fc833c80af281402c8029141e29440cb82591422048c2858a090c5a26c40468a2f049609744ec80330ff20ca419681af015e01540e783f316e20fd402b80a10abe106a046ca0500b2177c0148a0f14a2096450881230b06023452c816f0522073c43e83390446027c1f5408d940a016401485df141e09645088a090b522d4c52881230a16160c4d88b97011a05dc0bd8257164a0e7c04f84b31586238c46f83d10c1217e419e854700fa1dfa046ca0500b200a42ef8a0f04b228442cb81230b0621f419c816107fa0fec1868aa313ba027c259849b0952124c40282270902021c0b28085011a15aa0b0c0590bbe00a45028a0f04b2284419c8a510b2e065c2858583140602841498ba508f226dc137849d0902120c1398161034912b6502850b193228bc20e803b064e09dc3498203015e027c03d841a847f29440918a050a1605bc11f8a2f0496276401984ad0ff108fe1488a0502de29645288597032e048c285858310fa09bc3e28273092a088c607809f15460e4401986ef15d604e411f44ad837a06ba11fc23f0ce11256504873913561dcc3ae441b9892201219ec73913561dec3bc8b6c811b02342b741a5834a2baa19cca090c5a26c439c89ab0ee61d743e28acf0526280a12cca0500b200a4507833904b2048c20d8a0f141218b41098a69041a28bc4ec8a4f0b721a4419e88f31721106e3fd8a02871705bc6538bd084b30ce45028029141e096451787fb1405096619c8a0f04b2032452b4259940a00a450783391bda096410987fb1405096670f8a0918ce01642ef8e49140a00a424a83390a4e306457383e91066313463a883919520fb46988853172a2dfc5bc8c470d0e32d42468a5304b235146a8885518fe31c46438be7188a21846d78a0f0c5a26c46c689ab11520e2c4f0853514d2083c1068cad192e10142dc85e10836104c5b8833d0f8a09cc463836917220554179839711da1b8c15c8e110aea38045bb8909095a27845078b970bee24b44148945030a0df42d984230ff2073c3058713063e1ca42e844ad940e30b4661851b03ce14a45fa8a1d196208fc23688c31a7202845d484ac8a6b283c50287fb1405149e507848b093e383c7008574895b34c457286c90fa219546278d871b2a21a444a882315c22ab46288df30bb21d3c40784151ab2356c6498c95106e1ab219cc2591a8a12542ef88cb140a01640148daf141e160c7248ca918ce28245cb88790b52084c3a287430bf62b2c4aa8c070672048c477887d095a0fec1868aa313ba027c17284a90fc6088c2938b3a895b28242ef8a0500b200a450788cb172e16a443c87430e8a17ec4aa8c67195239246d7849504b235145658b9d067223bc19e8c07042621f452883290066108c205843114050cf620f8bd886730ce47008879042634c419e88ff14050cf660c8ae707d220cc6268c7510720fb44298b7f16f2311c3438cb5091a294c6a8885518fe31c46438be7188a218446585a910f21d0c3a285fb0426165c0cb85831c3e281c615852709561f9c5bd8cb108da34e46a6833d189e3584501835506ae028405582350a710cf66c38a8d1af50ce643c82130b0612b45d28a0284b328245028059141e14ac503833d06721ff420f8bd90fd2149c24a82588a4f232c43c85a90e8a1d0c28cc5fb164112562ef88cb140a00a45078a090c5a26c439c8a6b13560ba43b981550f8a12540698a02892b17840bb817b194a280a234cc5d141d10e65d580ea87ef281413b816f0c0e28621f5c39101e72a8c3fc40c385b6200a014ca0918ce016465485df018600a4505878518322b9c1f48c4d18ea31f46458ca1196a12346988a53106620e41f6850305ce38047248a051c3e35ec1f58a0500b228246338ca90bbe030c0148a0f01e60dc46568d7b0c5a282c3c28c1915ce0fa46268c7518fa322c6508cb5091a34c4529883310720fb428189b10e7226ac4e489c305ce39246c68e1f12ea24444f08daf07ee195c42d85db087228142858a090e7226c4544862d17de2e5c171852b067a0ce463d8a070ffa108c20f8b7102622f641b488f30d422e444f88a030eda1da44ab87c5190617dc5eb8b2a887335146a88d65188a36146ca88691406034c3498b9516fe10e45bc8297188e23a4638815516361e3c658816b08da10d469c86c6887330ac5038c1915ce0fa44198c4d18ea20e41f68a0b0f0a31f46458ca1196a12342818d3114a6216c2ed8d511aca31146c28d9510d22dfc5bc8c4718e22c6c658846d1a7235346b08c4f1b0222546c88ae10a7e14ec2ec8da31b3a367c44e86e3175611a21fbca0b0bbe36bc4ba89e100b228246338ca9005235ec3c28c1915ce))) (q (q (ReplayFast.packedGroup 6 0x1f2c2608a05004a098412d825304c616a45ad8a030bea10c4471849b09321ec42f584a9178e049c34c863716da1c5409c80550276170459580e90a66080434786610a7a045c08a45f58862281c36984c1140a2d6c3a3863911c20f442fd85f90be918e650386d30f961ec42f588b707421a6431b8b6d027201544b188c48beb281456e8b69171e06b2245c47516ce2d0c501447d971e21420cec19d14161ce45044413883a1bda0cec19d047e280a19ac9f318e22c6a0cec19d142211d450788491096281c20985a70b5208ec4658334882711d45b38b4314050cd65058a070bd61744504419d88ea2114507884916ce212c5038a0b117e009411d819d1126065c2cb85a911c6281c3d88a050a16113c2458499093617ac2f98a0302720f04401847d11ba2c940af803314122d1c575419d804a22fc6f78475108a36346d78a0f16ce39246548c1915ce30ac61a8c7d14160fa40058a0511d634c4285860911da104c19a8301069a261431c8461196635ec25584830d1228246338c7718e21e1464588390eaa13646558bdd0bea06745004413941611d450788eb11da380450288bf0a1618242d480251bde35146988e1f0b8e21146c68daf1c9232a460c8ae7185630d45038c7d14160fa40058a051412319c3c28c75108e322c26c8ca11956294c6a8885508262dfc25548ed939a2d12209cd451aa234c463e868918e2321c58d8be713e61b1c3dd8d39082523ae23a8b671686280a462c0cd072122fe23a8a0f141622fc2d385a91412232c4258a07109208ec2e885ea917f11d45b38b431405224e5a18a0288eb11d411f8a028f231b644f288db0f6a2b7429a447588ea282c5a68a08882731f45058d4d18d6104c3c88aae90db25542e586db07a1218621880bf150111d6012802887bb31f41ee8a0a87570eac23a42198432138242fc78f0cd9205e40b8a0890a71cac38748519966120a427ca0508c2300450b47f386de1fca105c75704160efa3f9c4310fe515662ac8a0e90870c64587831a83ff0f840ff45e998fa2e545bf84ab0bd21c2c505875710860efa270c0bd09c1210e3c886e2906705f45ba482b94be354240bc62d0f6a0bca403c6d3131917f65de85fd17751fce2bd8b0a8e0318b43da8ab88a0f1c0402b44a18942141a3f3caaf03be19b2209cd3118d601646ac8d5b19961f42128c41304a11cf658d89f2821f282439e87b5021d148e466852289c309dc0b784e08fcb03ac25547e39aca1a6a3e3c23f140505860b08d808e9f281c40e85fb104a1d3a3e1c30f0b711a166358059177e1f4434185f087bb28246338785160507fe1f383dd03fd178e6fa8e051c321c0c2f183ab08ea2c343428e131c2a171c6f68816824b049416b83c28f771ab447547ab9b2e369a3b2c04709fd18a63e987c68bab30fc1008c40882731fc5058b7b0baa2ee2093c4130816049c3fe41f183e207a431443f38eca1d8a19ac301066a0fcc3fe477d8b46283a3a8cc6f187d1d3e34c8b6c8e53383c4948e108e4b30fc17b8c408e3714145978e070b8e385c449886c8baf283c21685d68ddf068c0e98b4a8dcb283c2d38ae28a07214428143ed87da140a364c85110a513661f6885287570eac26c44a187561282363cc4510c11ab66228d868d3731146c2446588ca31321f4c3e91899123665b848c8d13312c62345898b0a284c4ea8589141513a61b484e8834b02f40d2467f86de1b0a33acbc3141d085e10b8a0a8c331864506466d879e1c6a32bcb9f0ce9101e2038a0e819b0334501460f8e82183a1a9c8c506a5148e421867e834306842914655948a284a1b2c19906c915260cc85488c7f06a44c845df84262b0227ec44b02e613f452e42818f8a0a021d6c7c3075908fe11f8a0e8ba31cd439245958b2a284a221c139088515d63a78a0c8a6305ec298448189021b2220bca0314822ac2078ca0301fa03c20d2c2770349042e024810b082d14ee186853a8adf1a244b5455f8dca313a0b8c17102da0e422a3cae50d9114ee0b88c2e8a731f9470745379046369c45f43ad914a0eb229ac7cb0e661eba293c22300e608aa28bca0f06de2fc2256c4ad142600a43398a0889a730ec196446d993a1d5a146c28d1405015e02b8bf4877f0efc23644ad942612b446a80291396283c50284d314122f044d8821312361fec50144d3895a00a45058b4d141112b6507823f140512a63d88b5b1931127e34d880c893b324c64a866d0a2d125e2f48700892b1c2c57d85e8880f0c04203448198ce2b9223cc9e113522682226cb9f1781106e381853687eb0c3c20643eb863e287a1ebc25b04be088a0d8c1b3146206c21c7c3d7188d0e2e21689fe86732de462340599ac6313a014c02913ca00a402c83391412137c46588e3140a284428586090e8226c44d588d511be27ac5a9862d0f6a2b745c78c430b7a0bcc25a8443070e1a2c2d5838b0f5e1b2c1c789d68717281436c8c0707f2281c455891d072a028c3b8875314160a44461433d8a9628da19cca0f047e280a10bc57706de280c5cd82e1086202843d58215042e1f4c3e38ad884b31b8431f83f8847f0dbc2d18b42844f0f4426f41cf91c6113426f41a5964a1f6a0b2ca0504ee05dc60a41619a723302046c20f15b1015e1058c9c805328243168029136201645028a0f04b22844285812300ae023402b8059140a) (ReplayFast.packedGroup 6 0x36345b386b30e6e2e745028c191a62079c37d853b171a31dc1968737140a05140ef81d70bd61744504432d901e0074010800505b6111c26a8aed0782200c4d18d7b18fa047c09087e71916052c4f48483154612942ab8aff065a1ff47008e49007a229c08780eb0e0a0fa40058c190df62e3463b88390d92387c2f5857f185a330c5848a3b18d217a429b480f958e203c4228a0f140610c45b38097100a020c487480f872a22ac09c835e8fcf1f7c25e85570fad1f1e21682e3178d03be5018097100a020c07744e79346181202bcb7f0e0a30d45c68c7309ce015c504427f84fe281232aca1305c2116c32a47bb9bfe2414700471f88460f02105c58f041518c650180fb0e3d151e63f8546887b280c04d896c836306c450242058c6213220faca090c4a10f20f6cc3f188208145028723140e07d40f6477d814603b23aac9cd0b12282c050864286c323940578360816b084c5e88899141502a605480b504491d3e14989d912291c6e700871b142505e60bc850109ed1c5e27f82d909751c064d6870088e7282c0a784728e03226c4cc46d3813a088a2e1c5c3133114de24685368d9b176c43146b185b20d141a1466d9712076229bca530a6d18fe216805301420a7c3e980f88c731d044d883dc8c6f1ffc31f46358312169c27b41ed83da0e522a8c29f0aa1184e508895f1196184a306c7d3081517d63a08b5c8a6f34e43668d530d3621546ca86c710d214da1a3c8450c6908c6118834680970e542a1804b068517762758965171911d65018053053e11d22e0c145123d14f60a281dc8a6724947074507963227ca275c6fb171a28ac34444d7940603ec5d044939426051426289f888eb280c21b813e87e7319c638850714110f764ce8ad113310b7e50180fb16c50a5614a82df156d0d7e3808a08822b045450441bf9a8a217442c8d591ab62efc6a8883714a618340decc9d091904561ee81150b46283a0b3c9b90cf20fcc4674115972e06fc505816708ea0d7c1ee8115140a2b1c4258a0f13ca045c10083f914262d6c2fd87b50c5a2814501853b08620e840878ab9142204e4091839102de094c0de847c892305ac1ca41bd837a06ca241cc910721059e0b383dd0b46283a23fc78b0d61065e471894a82cf11d44228a0f16ce21244258ac714162e5c0df83dd032e045450284eb13ca08041fc894b1426253c56588e3173a2e3c241847f184a12d4249849102ce32fc0b78253036511d61ee8a0b08ea282224cc0550bb911f65018297019904ee5bf813a87bb0f7411f8a0287bb282450583dd141628244d88b97037e1d1c08a85211426273460443dd969a283c01483731686280a100c747139a30220dfc4d7037e168c50741bf9416282408a84990a42135c23a82011c922d3439c884b141e16a447681bf11961af456585fb0cf220343b6862d0d4106fe50885c71bde38046d78d8d141226c450587390f0a31f460c8ae707d2319c63a8c8b1942002c4238ca91956140c2908e1f0a563514502816f03ce2d6c3168b7f0df62e346388b1b13e6297c6a8885508fa0f7466181bf0cda1e2c3c48bb71aca1b1c3dd8c6b1a9a34c469c44d789ae2d9c5a18a0289af126450581150a42282401487c71699130600d8019003a286224cca0f1426282c504873911da12645b38b43140512b66b286c6895335ec408449b8f8a2dba100c201047e280a245c5f10f0a2822100ca05022a079c60c8ae709162124425823b185a30d45c68a0b18fa0fa463b8c8b13d2002c41c8ca91956140c4228d8d158e39246d78a0f1412319c39c8c71190e2c6c4f98a5f093612a427585a911da387c5098e010a5635146988d511a722f9c42a8d4d0d8e08046f6891116fe330c1ee87d108fa01647078e110d5a135c6ca8aaf10d22254407882315c215d46404201995228140f38c1915ce30b461a8b8d141631f41f48c77191627a46558a0918ce31c458d89f314be35446438d3117ce002c41c850310aa1b1c69c8d4d14261ce46c6816f0b8e142c316891116fe330c1ee87d100b21ab46ca8869112a2b8429f89b50a0a17642ba880f176e1e2c10044a989162d9c5a18a02893732a4502811503ce3064573848b1092212c11d8c2d186a2e345058c7d07d231dc64589e9195628246338c71163627cc52f8739001620e428188451b1a2d9c7248daf141e28446f784a90a5614842e38d451c3e354442a849b0b5223b4700847d07ba2dfc66144a99416282439c8a13139a283c5a28b671686280a23ecd3b0d9a3534363847d0f75126e5a18a028917282c2458a0889330094256448b969a1ce44d889430051093e5048717049d11f6579805888eb13ac3be8b4d0051093e3c285f0840324443f3419d819226f209dc6fb171904b66308a04824f239457e8ba6822b045450587391411045e2d38a0e822b11d45078a0b022a284c5b388ed16d619040698a02822b281c0ce84c108ea28144258849141e1b4c24581150a3e0c044f28b5b04c6098461189851406147c5058747140e1f2c4f2884b10921b4c260811711c61d3c4a541178a3e281c12f826113ca2114507842d14ee212c42486d316ce13041608117108a283c216884916ce212c56388cb15962f1454983c107220e840968ab71346093c4858b6c822f11f45084115891611d40ce8a0b032e212c50388490da62114507874716ce)) (q (ReplayFast.packedGroup 6 0x1044fd81d891370b6c5c9486182fa034c3078a08908721845074685883a2e2a2b0c5a70ac117fe5018431179913e638887750e250c0e18185fe89471c3427c43c58e92128c1e245e59916328227cc5e50d0901ce0398087078d076e39884f880bf017c0ed47f9939a14723ebc36f06e628344f289748f5316242bd899e8f3f04e445946af8d5e280a0d7c03903c606ba357c0d3141d07465038053140e052c29581d08a5f28243a086ae891f14bc247479b8bf60d023abca0f01a6280a39dc8bf11751a0e5fd87770d051c0636c89731295197650584dd0b7917fe27d8a7e89a313ec52e43f38cba30ca1dfc4fb004a13da002c0d518ce1c2c5bf84eb07e628243ab83bf01ca1a0c00281ec899700e42ff40ff81fe132c2688a408407310461f8c93192a03943cd868e806b0e54458803504051b0e4ef8a128c6b24c42f945e5981a31aa19fcd4d18d60cfc6ad40c581ca03122dec58315b10b0616282c08b0304e433b8c128ac725c44bc8a13140e0b842c041179092212c08b841112be232c5aa89950d651586069842a822f280c08b8b67168503163c286831416000c5fd839480a30314018805089fb01c4040822489f31cbc63c81ec88b31b1446a897312a504ae465812a825b28140b7812c885328244d8862d0eb90dee149813e86370a743e58268854321243804271940602745c1412b935e2442058ca0f01621b0c509812b061613f20aec04701d104ae2d38a0e816304ac5068a110162282c3d6897502ba283a0bcc30b02f105763618a1308b21484280812f861618d2095ca0d14222124087857e81631b0c50987ad0162097c108820d041e2824507831b09fa284409588cb183504ae12f8a4916ce255c50140b18162169c50740b182ba04ac14886c3142614843d4879f14921eb450486470c8a280c50780b10d86284c5248a03141e0a840be829104e209cc13c815d029e1aec22584fd0636026c0978959162d02c650889af1136267c39d80a111d610c447f8483164e1dcc0588155077a210a0aec12b0f5a2d9c5048add05922832095c6c314261ea43cf8a4902fa11645048a03141e05741bd8a0d0c5a26c42de813902560c6c2b1415d8d86284c52485a1140605f450782a1052209c4139852108b217942b0815d08520284097442988b2168427c830b02e504be5078a0308522a040978b268ac7158c02687f88d871b0c2d0867f141d1b0e46a8a03149224b43eb8a0f08622104361864714121eb40e9880f14191b0e2bf83a108461b0a3ebc7ad14161f5c5064957941e0834107831b086216ca4a8c1df026e06da496c5a7141d24a65b38a3f14192496508868112be234a210ca0712e6108210dcb25043520de4878aae868323544b8894a8333068c0cc88d512e22a5219fcc6b0d0a20dc6ac40ed86820cfc07646bd91961af2291c81d0a45247e008800f00aa30143fc491d8b06277232ec03d0cb906c6502813703be06c2407cab7059105ce0b98a5c827b2dfc09e40d595360354502473585c6242233aca0f084619d2194cb710f3a0ca22c2ca05006602ba232c05512a203b20c9c465187e0fa45738c19182e2994620417f82fe064a286ca130b0a275a253ca110a1a259a058c20d0161059e39a81668417082c50443bf877e015e253805680a30044028471b8e3628423aac9cb0ea911ae2358a048fcf203c50145e38fce281a20dc5e3083507c60f981f08ce714045ad4463908a19ca10ac463042a2b6a488c99f159226623bec29d0ef9031e18b80c689d713ac19c401d803a00640f6490f8046007c0f649098b060f0a47cc3bd13621ce452541c382a2070c38948f78d8a1a9a420c841140516065cb89711426160c2c048f594060a7c47548ef9426160c30340b19426063c22e814d15b608bc08d80b117bd23ae50180a11705214601c88508c3b232c60d42058c3a0812459c8b31409029605380a4918b28243408b9f0f7e2e42428c34b11ad04f609e8850917f07640208be0916f25f417a44bb942612ec52d84b69067169c41940098f9e002203ec07d00de089203ac08700ea089244cca09135e24423d1c7a3141121a650785a710d1224e501843300a6117a434c31507a91e8e31387a2851f0a4c4ec826482070a3c08180068c1b283c219860c8083076402081d090b3152c11b8a408fe713fc30245578aae0ce238dc681135e1f721bacabd0ee61aba1a3ce490e3614141a38b2d146502b647188d501590d8e1b1837510510f5661c8a0e8233280c069843106de282c1498b9b0fe602841ea811901560e52428cc2b140e281460b8723184d02b605684b0908f22ac1ca446b8f7e11aa38bca130e2e0e52059ca11072a0b2c05945c194260e5427f85c0904336942ec480f853e135a403cb011411134e3a684d29007053c14f822e87cb015441341ff87ca07fa3f3c1df02860762273ca1303be078c45882db09cd1a7e3a08393113619e440345258f921f3c292441b9bfe37d470288211c32106a17ac8f905ea0e5a336c07f00de0f1a2f4c08300e20f1a028cad700a11776503816f0cd9155e3828a07185a30d42ee453798e21a1c64689e8894b054434f8222854b28243df82a4890725fc2d9432d88462bb20ebca0f03ae284c3a388ec83af211450789e50e8e28444658ac7178a2eac075870507d2280c2188ded022e212442583f91b5e) (ReplayFast.packedGroup 6 0x7745ab8c551396282c14780a1041a18fc4848317015224c2016c10901f20db41b8806915ae034c14b852b05c62834029843711fe09941fe88ed06862d5c0a2802c8213084c47f8739141103e6033836d06e201a456b80d3052e28341b783730b1203e42d48abb141103e61328213141226c44f540678a56238c46a8a2d0d922d5c0298069052e10dc06983b301f20ed42be88e311aa14ac1b6837115ae0b8c1b981dd096e0564084806709fe26142cb8265042628242cd89ea8d9314ac171837100a610dc0a5802d06260d0a034c069141a0dbc1b986c906de2794506837311c623541dd85890bea2822364c4df141101a61b8814b06260b8c029852b086e0d0c1b6814b0fa6051414b845f0a8500b60a5836d0fa6108c1898b51005a16a419185b8805b052c211836d0fa60c4c5a8802d052e0e641b78373029e282c29582e300a610dc0348a0d13622822034ca6b11c60f4446f88d50e962fb438b8a6f012e0f0c03480f88d131b245c6868914ce12aa242c0d3052e0992059c485016525466338a0917ca1ccc3c28c7f1731049e502850b024d226e44d87de92530314574479f8f8a1e7a01bc03711ad12ee5c6896501d50f7e509851f0975030e45880c307b322c41ec83df1711247e50689b90fe1239e029860a915f1f0451e48ad8e0a1a1a44bc4ab173121f6504862d13720a9210ac951142504ce09982148a0f34c43f1869b155e35344878bfb1a722ecc28340eb81d62e343448a670fc921864f88c350d1225a460c87e48277281460b8723027520d637d8bb318321c8c4ee8c16843b20d410e421f80161c1441c85e5043d2006005870510721a1c10f43b793e20eda34dcd670d351ab66b386ac8d8f359c36347b99aca1ab2276ca5f09d91ec652f8d528ebf294c276448d993e1232399cc9f13e5064e0c98c748e17064c63b43e987d231d2382c3e918ed002e1f4800a81ab035438546fb81aa31ca364cb7f0df51afe5bf870481d703ac37d403582de00d2342cb2510f9134622584d084170c3448f405780ae082a072c0e5141d162e35f858a8c67282c05089b68acb25b450743cb8ebe281a1bdc5a710c10bfe1e58a0285830bfc16042a186de24a20d4c1a905410c161bd8a0280a30c1402842c38b120b0a0b6c16d0ac90c4606783110322010a270c37113790de60f589948433283c4fd85a309c208641bc88ac8c3b2adc17445578b52283a058cd31016113ae4f2861c887310c4400421d9072087219ccb670825087e65583ec843b259c1f641b791c6232c25a40e5861618ca058c0e50d9202c460c8ae707d2319c63a853706722eac07540e58162306457383e9001620e46338c74816302c41f48705175603aa058c00b18ce31d441c84d90d9232a429b8a0f0162279465440b1912e03943a387b9175603ac38284eb0aae25a460b88e701621ccc50440e5941631fc6458ca10872282450180e517f6324c20e89fb036e27ec10e8a08836f1cdc3678a110d0a2eac07584eb182e00ec13b816f0a1606dc18783070f620d0456e8a130342087c43e46858aae2eac075443992d210e4382421f873e0f420dbc7b713aa06da10ec30b0b4e0a443a080c9175603ac27588af182e08344ec821f043a00ec3bf812b0d0a284244bcbab01d61c142758969182e225c2f28a0893f700c40c3830d179d27c607587048e6f27944658736915f1c142758969115e305a399c9e50f661ccc47386cf15ba19142c585ea92a3053c5ab45e5941631f43c285e48d07039400e87310d051d36165874c8d83142c4a841fb8d82168c11383d10b162ada0fccc0103f207ec65e46bb847e280a2c7c9a3164115960a586ba8a8f28243168806891f2d54508448b8b1e122a21eca03086610f221dc43b141a283c1858a03149210ac32286470aca27b44f282c9141110ee50689ed11aa27944b8819911b2203c50442a9854e0aa2151c2a30876123a245c48b0a8d10f65018053087927b611f8a028827104c5074777966216943bb86e2836306c42a5467f8cfe283a121ca0300a6090a4f4c9570729047e16b811f0785135e5058a0301420a4c47d8af8817b280c05e829309ad277e5018bab0ff603ac60b84ea8b270af42c949dd83ce281a40ac81518d515de2c485771335065650180970bd228da02ec05d0329275e50486f3101d020e50180a1086e28e404187348fa3237c359405998d6016460687d093ab2e3c50646a791821a9a4dec01500262c3a4daca13028e13141e9487d93b221f41c8475f8ebe2aac55049b38f8a1ecc13549a9977a2eec598866117c523c647881d68b171a642c548f991f208ba4d1c30f081526560fb8a4693232e5c2908aca931b21142fa4985812e2a9407c83c3020a15c450e497f8a760e42103c20715491b4e2c489cf0da525b6218836d0b6525ae5068c650fdd16460b78590888b270c2224969940e30ac391892c92cf14dc655496398ce14da17ccbc90d190bc617c82f10e25257656b8bd08ecb280c26184c50a9610c40748af10ec9256650780d3140504f609e870a92af282c04c8073045106be0d78a048ff316243fc40f581ea0d0a498c0690685216e56a8a1085b3284c16c84c30975215663f8c8689db215442d8c0d1aa112ae5bf84aa8797014c21984ec84a309444f941118222047c1e5492d986a2e3247dc8fb1415239e3e588e683b3))))) (q (q (q (ReplayFast.packedGroup 6 0x193c33b85690eda28920b6cb4306f2097c0b641f7940a280c5078431142607145b380550e8227945068ac71092212c26481c5141a21240fb8a051406283c2188a1300aa1d044f2803f0f6a11f43d7857f07420de2264ca1111962f143158297076605bc0698b4308be282c0eb81d5022a04444584379824625fa0fbc1c50dc21b7c55b8a0c838b01543a0803f13ca1ed40e28a0f04922834501874113ca034c21885a30592089c56e859b0c4507165068a0f0e8200fc50189e50f6a034c124862d00aa280c21886410b5e0dbc2cd84c9044d008e64a837919250086011802117d107060f481eb176d006e0f981f7176d006600c801b17d105c65098a03017e1d044d881cf13d6181c34f817113161d940e281c10d851a7e5018431017e0274066833d038a28b2341cd31031918ae38385f90d3d17663a0868289ef2eb40f641dd83ba1762126caaf003e35645f1831d0c561e2c0aa4249849a09243d744a38be2128a21cc9cb178108064d882010766282a119c4391405066646a89e509ee066440740078466001a358c49712a10d2e501843106951a6e02c8d80897730d425d468393ca04aa33fc53b0ce902ee05d86748cfb28345078a1300aa279409a83b314150d2e501829f13e90aae63f82aa806f0c041a580368c9326a4635463f861a19d2246cbb30919185e3d0803e8baf31ac356446d861611b2249c4930e2d123663f8c870bae12322adcbe50d062542217cd31085d063669c818c825331fc5058d3117e6141c094872f12a234e2034c97100d110be1ff833f0e5e2e621ffcd311a9a0cfc635883717310aae5d9842e854f2ecc24b41678e1a0162077c2ab054e1bd201fca0f00aa00fc4f280ef07fe13ac46589af133e156c50781671419156e50982010766282a0b3c8cb135e27943da862d1092212c1fc83b314161da40b387630bf6169c130894d132223c21ffc03f0b46283a10aca130b060852077c9e501de283c02a83b281df282c0778a13141a04d635d8c1c81df28345078a110246015414e8a030862033401f87090c5a26c407789b10c5a28444f2805504c61df43d285a30c46097c13081350732089c1e88ab70aa21dd42b440ef940a142c29d8171171e23740ea8135096a156c4588b4d08be0ffc077413591ba0e4432481350fd914563ab85b28767280c21880a111f903a633e8514807f283401f8a0f140610c402a89e511aa15444e68a0b014223f201fca0f007e03a43eb8b43140503a65058a0f00aa280c21880a111f900fe02a870914220a745078a0308620334509812301a62d0c4c48ad701d2202c22f83b3075e00fc0e787f28b5f292432386450cfe202c113418d8f6204a2068cab70c7102ee507830b086202ec068818d0fc216bc01e8a0d114e244a2ebcc67173117564b7895b129d13de4b888d88173282c04c875309fa02e2184c30909ed166e051898888db0c3c4b8894a800b2eac0758c6718e2321c5048a03000a11b42bac5a51999055650489b902aa0f3c3cf875a81fb30ac50381590a2603f22a8c6bb0c9d147e5048c670e7231c442a41219b3a367c50d81211142227449444db818a2c1a217cc8712a102565018a0b012a10ba09fca03086204fa25bc5511415081e61f8c410baa081c0f6445580aa239a217cba3147109161228a02867b280c218833c87bf28243a08546879b12ac5cc85f11a8a197c4d484148423228c3f74119941608445018119052610c44ab4345914e185a1a1c0d517322cc43a8431784de298c13542dd8a56014c21986b08547383c4938e1083bb36342ba4163895a044c363415b942613140ad415d8d1225a460c4037883a00da0adc1470fbd05666158860828b076c5cc41298fc61a6c089cc0d1a9903c6501843301e101fe03f8a0e8213280c027842e820b0d143a6407f8b4e0c540848105140601fc0698987051d0416082818f0dae044c52782dd0d69044e36b85a7085a0c542d94109941a0c542d38959157e012446a85d709be2822082c45308aa293c2d3842d062a01fc21185b281eb0e5c51e85ef0572199430a407f885a280c050804f11f9012650982e30a3e041422583df00fe13fc50184370092028407a4105862a283a03fc0991426160c0848a0f085a0b8c03f83cd06e20412084ca0f142612cc082c5a70896048c562830281fb2ecc53e86fa81f31d2439d40e1940603f40ae40b794d6266410988fe80d714e408284da805b0a5c01640698bf62aca033c9e5183900b6069836f005a284c506837300a628244d88c55085e282a016ca0d06e60dc41b68053086e0b8c295806901a62b5c0168a11119626b4033821310f201ac0a5831308460d0c2dc8323179d01ae034829706da0dc456b8a0d005a28441b9836f119626b40338213141226ac4f5852b05c6014c0ee806b016e077c3ef8a05120a03e2035c52b06da0dc40348ad700a60a5c0ee8a0d06de00b450889ad01a60dcc43c89ab04d2282418080e1054614ac1718053086e0d0c2dc806b02b604a40b48a1d0212056c62a89cb141626140508c49121104263ef811302c60e5404b8985139e230a07cc95f0e35019e1b6837115ae034c14b837306de23fc13285a914d500b61b6837100d22b5c06982970a560b8c506836f06e6014c21b80f9021200b40a2810900ce28341b982e91411051650489b1135605640a286c882b3) (q (ReplayFast.packedGroup 6 0x68c0d44051801a0142070c5a9170d02fe01f80bf08c6283205fc3b714060a7c50780bf04322844509814f04660384078843d0fce14ac17f80c709fe237425c82d904421242070ca0d078a0e9c01f88451426086450881cf13ca2d4c4c683b70e82283c0708170846708cc23a83b684670e9c01f8a0d108a284c10c8a11039e27945a9898d078a28141db874101c326c4509814f14060a7c50780bf142208cc3b288ef110a220407080550b2a0f3c5cb86250d490f1601f83a7169a28321dbca0b074e00fc5a68a0c825f112c086c521025d001e0868006874f283c2d18a03141e107428b438794260d8e295849286330edc5c64219863200fc2ec821914050d2e2ed88648633281439b8a0f063200fc2cf85d886331e5c50142a38a660a8c1d384cc85770aec37a42af889e23744ec86d282a719142a440bb9352122203fc3c50e7500fe506803f141e169c1578a0300fe054c3a0844b1422116c22e811708ae1eb405d42af941e280c502803f0b4e01fc0a9845b08ba19fa0a9c03f141e169c5068a13140627940a98b42826b26c440b4005847a0012070ca0b14060384050838680ff283c09a807f1406034c11f880b09d5050e50783190ac904d601f85a7141d01fe03f87ad007e283c2d3813514221d5c50182af0862050c03f8a11007e04d43ab8a0f055e0c3c2d3843a8287050c241407f807e283c508807f1426148409742af9426160c4778655140623d42ff834b01421704026808113b2200a03fc03f141e169c3ab8a8b007e283c2d38a11026a01fc3a0875703121ed44f2830b141a25c420284d1077e26c431681530f9a19f43ce82af0c821a5c0c28363170104d6506803f1422283c26d81351415136e5098521025f13ec09743bb82960eea09ac9e5026905160a285f0882f0f041c840bb8cea013405d43f9935212021d9cbe50a26169411e8ccc870f15e446142318462150a1c1c72f0e6213da1afc2e312390cf66c6889502263652139cd8d10ce36546bd818c82271ee408986ac847b2ef43328bba842f31fc6a28d8d05562e6469c833f1a9a1ab46ca8894824334c46a28d9d1b3e111c090889d1ab2136a0ccca03014210c43144195883a040a0bacbbd177616943328b6082230c1c088416d88622d7a023c04703a9050e0a98a0c822300ec28582c509dd03461b78373115100fe50680d113ca044401f88d512e22acc1878a0f14060ecc023814281a328140b7803f022205d450880d102d9054e1b783730c71034640f8a0d13ca1d043da819902a603420bac03f140a142c0888a0d171e05d418788ab028727943a088d513621ea450781350f6a280c14f80a10862066431c8b670c8614541318195072a050c11281d78af210a20ccca0f11aa27943a089b10f5204d44c0811882eb00fc50689ed033105b608889e5007e28340cc89810e8223544d887a9141e04d408c410397ee283a052c273020500fe50680a5142600fc501816d16ce1aec425823902221b3c3d98583029e1d044f2855102ea191c4eb416d9426280c50781110766013439b8a11007e048c0b681d7038d05b65078111029e2794164816d042d08e63678add0365071e4ec88fe836328bc2dc41338af20f3a052ca0d0222284c0528a11026606c45068a0f0f6a27943a088cb0aa213ac0a782170ee610a20d8c7b513ca21245b38741119615442c1814f140605d40a9857e82eb02843d7877907ae2d0a099ca0d141e18b43da89e50e8228444658551140a044450986df0dc205d455b880f130204cc50180a1086214ec1c185bd073e071a08ac387088614342d5868a814b2834088803f0e82280c50787b5014a1ed4506874113ca04542a887730851029621480d31426280c14f80a1118608f411c84310b0623ac42085790efe02944774171940602fc509829f0eca02842188ab1140a160c0a781cf02e223bc48b859503620cf4294850902d608dc20b43258db214d2120c14b16ad044650589e5022204d45064111941600fc088824103ae2832120ca0b022205b450641d7936227943a08add1192237c47086cf0f6a0d7c21487670c460f442fd89d1048106ce47083d10bf6187a0b6c62d170a27943a0855114061b3c3da87690eda1ebc2b4823f0c8e203a088c03f1416044408aca0314261aec4658a110eae28140b78a0d171e283c31689b115ba237c47087b50e82279428581150c5a26c456e88df0f6a1d044f283730bea10a436587710f5e188c1fc4115822a0e7c0b6411587a20fe42fd8b690f5e06b4129880b0d9504465068a0f140610c450589e50e8226c412c8a13178a034c0ca8111140a05bc29d89e50e82284c4d88bc5171e142c45581b304a62d0a088c11104a62d0a088ca11140a05bc069843113ca282c4d882590e822f1411f82c90b362d0c0eb81150f3a0c9408888b1036906ce2188a05142622d40d9839509ce0b6c1e088dc84b30dbc1b98a6a836b307c0da41c78dbe09620b8ca03017e10c431889b114261d044f581cf02e2181c02381c68b5f34ec6a688148b37232c4f282c91092212c4d1859b0c81071e0e38a2d0729166e0eb83f91321132613b803b0d810926351834084032a941ec41f794260b6c26187de838b109c1e3403f80aa00fc50789ed0402283201fc1c5140601543a089e5141e07dc3d9803f076623241248a0b15ba08fc506847d956e) (ReplayFast.packedGroup 6 0x284c0868e1f0b8e232c6f78e0115a602c460b8ae7140a32a46988c67134e0fa45f185e510ba32ac0e28374839b35646ad883f03990dd66a28bf314161ce44d88c67134e31c45f1873d095a34e4139854885131a0c25c41f5911636040cc87ab0789071660b8bab01d5027e502809f0952032450681bb14161f54372841308d20dcc2d48c6316a601a20ddc9b1082611a42d48258813f027c20e80c9140a1b940dd897115660c3c40e881f0b722e7c50686f30c3906ee05f86e5013e107425480c900f228145098123141a0dd414882750b06053c2ce8597051207d41b98845109621240dd86f30bf506ee509858315662c845cb81bb0082026403a81c5097d0dd62548a0d1362284c2e38e01017e1b9470f8daf013e34c46a280b1182e2b9c5028ca914161ce45358b4d133e045c42588491b1a27244e18def08221acc4ad8d7b03b21c142f28cab08ea2fcc2ed816085130a444d8873914d6267c3b9877b170a15a41de8ab7096609ee1cc89d907222b3c0a487c502720dd20fac9b1142626646318b530426303c3a480e082c3282c39c89b118ce269c63881cd02c1076660b8bab01d5073641d84f7176d06ee5cb897903b1027e20e84a9017e032403c855704ea282c04f8a0d136231544058a02813f155c04f83730afd027e25480bf00f2032420e855704ea282c5068b4d1b1a26c450985c71c0235146988ca9182e2b9c63383e90bca32ac5f980b108ea1e1463e8a8b1c3e36bc04f80b50aee11bc5cb851b0a5229646bd85db03ea0a5c0e681bb17521f9461f80eb17662e6439e85f11a7209cc2d78d81067a3644570812108e107d650289b11416269c5a68d8d1426171c7008ca9182e2b9c63383e90bca32ac5f980c91516387c20e85b9061e36bc13482890f8a09ec4c784c5197a2edc1e988630fc60b9434e8ae10a7e0c0c30d8def0dde07d4354446f945a363425489b11426171c70080bf0192107413a8a0b1516387c2dc830d1b5e02d46a280b1182e2b9c5028ca90aee0a2414b89771752108c0758d7b02961c142588c670bca0e6c6388cab1b3a1cf423a86830bb6219434e8ae10a7e0c0c30d887d1bdd0a266c689b1141603245458e1f1b5e02c460b8ae7140a32a41348c67131e0fa455784350bca21746558bf3095a218c6bd87e30d3a2b8429f83030c3621f46f742758b7228bc5e842098fc614ca0a2c0c5028907460f68208831311bc1c8411b852e0742070c5fb15662e5c4bc811b117d027e13a828880f328140c4818b0306061c506809f1422232c4af8a0f0192108c20e86b301c21aa403c887d141510be0c38a61024609262b18ad6813f283425480b1017e062470f818714c2060c0c58a051952283c6d780c90846104c04f88d51426171c0918ad7073e158c124825d00f635ec5058b4d1b1a1ce41e888cb1bde23547008ad31a8a26c450289a717c621742ed842e84932d0c501409f8306061c5078423019210742548a0d136229840c58189140a11f42cf8341049211b440e881f04ba102c2dd8b9f0c3a282c3d4856902a2088c04f83b90d6a2b5a23ec183030e283c2548a0d136229845028a1302462b5c2b18a0b0e72159c53584bb103e11f225dca0514c2061c5068a0f1426048c56b856314161ce44d88189030638042e38567178a181c5598b97145a02fc0c48a0d0952282c4d88a6b1092060c0c38a0f08460324209839f164230b4502818b0d66257c6f787391a8a36bc0588d311c3e32a42bf825d00f60e5400185090c5a12ea2cfcca51405166e69c8273067a0e9a2bfcb431405159e6528a028ac7027c2598583029e276447c82228977282c39c89b1169a363460b8ae7140a319c4d38b1107d22edc2f2885d195612ec5f98c71095a1cf44318d390a93208c6a6888b18d6066419e83c48a7b232c6f78c1715ce319c1f48d310bca32ac3af85db085d05863f1873d02c2116a217cc1715ce319c1f485e51956282c39c8c7d1a8a34c45028bab01d631c439e86831a72116c6a68d81085e31ac3f28c2d0f7e1e8c2f6846b176d12e643184b88a671a741e2c3ab15c20f12290c0f3075512ee60b8ae7175612ea03cc9711426061c53085630b06053c56b89d900f2027c47c847288e3300c29f830284130314104446788e2119c45941f583ea1042237caa308dd13de2b384f689a3134434445158f8a09dc45b450d9c3e1c0a284cd9f059e215c5884231846e08c2282ca11119a20c2254c23f1405048656f8821024212a227bc7890dfd106e59c811285772ce40b142b385660aea074c0e9083512e641184b889df27044c640b39422142c05944e7916214f41ca44db90ca1eac22bc4af08ad10f6445843c8877066421d44d192ca24b2264cd910382055a18cc0eb12ca0c62181c89106050f1630d83c489731a7422b449381e61282241c891053e171c6ff42339be608ca23acd310ebd116e10c8d911046074c22bc88b15c210f60cc861b08770eac1e2ce1705fd0ede34e83a790462b84445861b0607066470b84a105ff1c0c07942dd8a0a223a16cc5051c110a7e556888e84672ab470442219b2e36a210ccd9510cd074e6ca8da88017002c41c41999c922062079ce491035003600680f2806b00d450241538e7e054a008c011033106560ca8a0e835305bc264416d82da283a0d3c30105b9068e0d381d30c6905c6225830281e3))) (q (q (ReplayFast.packedGroup 6 0xe7c3c587890bca2edc655885d006a238c23389991bde2124590838f18e21cf441582bb10c6208c4458199075603cc3818e170c362b8434e86831af500d60188277007605bc47281e50a1609fc57a84c10352284c25480930b1215c453c86bd17120f2427f80b3006a0f6423b816081270fdc5528093078d05861a782fc826726c4505873918ce2c4463884350e7a0a2207ccbab13e103be05f8031150e280a060c11712e901e605f855700622a1c50140318182283403c803111c612a407780c10aae283c064841d0b7103be507841d12e226c450286e51566207440f8b9f13322d9c0818a02818302fc03c803109e6281450780c9061e238c4b88ab30aae030420e830d04ea060c2cf40c1806212a44718079141a282c03f8557136231545b38b43140501fe39c89cd0aa101e601888e3140a12a403c807f1422283408b8b5318c617ec05f807f142201e450684a9140a045c4ba8a0b052226bc01888e31332257c340850514f6238c109874504da13c4426407f80fe030410a8a0a818312a450689b10062284c228844f018201fc03c88e314d62d9c20940b58e1a20546c0407f941e12a450689b1016a01e401888e3140a03bc05f80c9016a0a442548a05141a284c217841d0062112c0a7807911c609d403f8ab3103a207c5cf86f30c3903be5088b1f022e1fa44548b5318c617ec077407f94262a3c2c18b9712f21f7c0fb807f04261ce407c407f8082107406489b111c6160c4888999133e2d9c03f88e30ef61dcc2b48b85156e0ef40b0407f80fe28bc20583b90c5a04cc1124161873212cc46e40ef817e084c3a289831099038641582ba816b12a450587391a8a01e47008a130062238c60b8ae7140a02fc65480b1141a26c42a881d9169a29ac6d789c913861c146c68117109621242f286e5142237bc2088cab1c3e171c359847512b634c45f98d7b0bb6058203cca0f0192155c23480bf141e03242ab8a130062281403c8a11089e28340708739016a282c5308187049103865068079142202fc50780c90aae284c502841d01c210bc13a40e1895202c405f8ca9141e155c6338c17142600c403c8a1101c21144064841d0b720c346528ba901d614dc655847518e228344d8844b1c3e171c6f78d451b5e38045028a0b0e7a2d344d3882b057634c42cd8d391a9a31ac5db862d123103865738c6707d101e605f8a0f0192155c509803111c6281434089af12be01e41098739016a1d84505818b14c21f140a7897d141a03845078a05017e155c03c80c9016a1ce45058a0d085e284a070c9250fba1e645898b3280f328145aa8a0c806303bc5078a0500f200c450888cb12be26bc34087dd11a6184c070827d141602fc13d82130e8a1d0c4c1806884f703844b880ef140a01e40188a110952232c4af89af0d021f74469861304fa282c05f8291141e03241ee899f06ba240c1b9856900a2207c2c988c481df281403c8031142212a4465895f135e1a043ee88d30c26038413e8a0b017e0a4450780c90aae02d4134827b0f8a251449f82f501de0acc1528a0f019211a2152c82d0ffe24041b989aa84fb12a44d78681017e1ce462a89cd06ba1af4507855701920dcc14b8a0281c3283c0188a11135e2814340861301c20d741ba895f119601e405f82a514160af41098745173e177c4c1827c857b02fc0648079054a282c14880311422281407089af0d02184c1ae837512be232c46987dd06e6169c35986d108220af4462427d88222134123827c854b0a9414b8a02854b0dd40188a11135e232c39c8a0512be1a043ee80e1017e0324309835d11a601e41b985a70d66104415e82a481c30dd40188a11140a01e450784a9119622f41098abb0b1202fc4d78a6b14160a44509814f0a4e08ac3a18745130603821bac0311422281403c80bf0aae283c06480b516aa28321b9c95f04d209ec49582bd082109ee28a8268806300c450741f58ee601d20e6c62d079d02e6109873908e501d603e80750171043670f8302813f2194635882303e901462d385a9156500c6064841d013e235450689b1006210b402883010faa282c39c8373081500c6254809f11aa284c086814f0b0602fc064807905222834091841d140a09d40e68099075e149c03e84fd049627640188b48839b01e4086809f11aa284c5068a0504f612a446a80bf0522284c4d8812311c22b4c39c81cd133a2adc1cc856313b20e4456781490f8a1f6213dc27b042623fc501427b8192107446a8a13029e23bc14889b106ea0e6418683d1008a189413d83ce86e7284c1b9842313d60eea1d7c8d51426053c2c18291136223845698739039a267455b83990ac627641c88acf045e05243e2878f0ca50dd605f8a130522048c2b189d907222b3c0a487c50fb109ee5098583072a15e44da860311760ee41d78a2f0815073614889b10ee62e141de8625096609ec1e841c5940610c4318410d895228345058b4d1b1a26c405f809f11aa284c0868e1f0b8e232c6f78e0111c2237c56980b1182e2b9c5028ca91b5e07141d18a1b18ce0fa42f28cab1a6211d40e6884b156e104429e8d7a839b351460b8ae718ce0fa42f28cab17e6282c5a68d8d0e7226c45028445135627240e684ad10c6208c4458199075603cc3818e170c362b8434e87e31af507166d784a9141a282c5a687391a8a26c405f809f11aa) (ReplayFast.packedGroup 6 0x5520fbcd4519562fcc34187e317ca008c55741f5940a305c391889683e7048c33a41e38b5e36020f0cd8d067a08641d341d9940e25e436283ca838b0284232877b0ef216d20ddc8cb024106e6409822115c206ec3c0886515be06e20ddcd8d04e620444118821029737cc0a541b990460d1a035ca030862068c2ff8539051a01aa0d7c6eb0b9506a61da84a48347280c14980d311d505d65d58a03172a1a740e98d911b0216bc0ba848a833b050c33a41619a8a05820c5cdf305b203bc0cc84a1153e03ca0c4c1230d0905862d78c6b1352122a0aec5a5091505565ca8b99137603541a181f30dc5052e16c813385ba10ea090c95f0d8a254a07ccd31082903be14f88910c223802063c6e301a902fe2e38b3680fb281c36289790f9624343228add0bd6173c0d186990b5901066d783a6806b281c2fb885280631afc0ae401f939e0482003ca0f000e010425480f91422232c4d780ef017e00d4148803104ee05bc54c8acf018e24444cf89d90b12026400b4007806a00c405f8a0f1066387c0208a0d095203e450888cb135e03bc05f8035052200c413b816f141e36bc0648b7515322b3c174899f01e22d9c42581170b123064698803b083a28bc316810308162ea421380eb000e1f946168b2112f208ec2fd8bcb0ce619e415a815502a201d2003cd45017e32a401a803102de319c07c8a11095228345ba8a9911960ba408b8c1915ce0fa429b8cab17e602c423a8c7104ee010420e803b01de26bc4cf8589122216742cb8291000e007c6f681e70d6234e415d8273104601f46a28d4d18ce085c19e88990abd01f6570805f00fe184414f8199075603cc3818e170c3637fc0a7807c80bf284c70084cd0879010650680f91422232c05f8035006205bc50780c916ea2a641748b67082600d401880bf02de283c63380f9142212a45068b751532232c174811718322b9c1f480ef135e267c4888d8d10962d9c4198e1f01e216742cb829104ee2b3c0648daf1bda079c6548d451a6200ec058841d145e18b43fb840b020614442138ba90d6603ac11d853718e230b465587e508ea2fcc35882bb1a7235ec341804100fe18445e9835918fe0a541ff868d1b021eec22d40419096284407888cb02de045c3fb85110d6608ec4d7899f0b1224446c68e1f18ce37b41488a131c02053c02085fb052a216c34686a10f3a1dcc17d832f18fe0ffc6c0845b09aa078c02f40419426053c148816f12aa14b402085e30bba0e54267889a825b1c2c3434041835e0104288852c81f3283c09988d5017e00d4148803104ee05bc567820f041a2a645ba80ef0a16052c50689b10f5204440c4862d13b20e6430e80f90de606e4096414b806204cc077850b11aa02fc01a829104ee05bc567883315322dd450682e9109600ec517841d0fee1bcc0344133806a284c05f8291006209dc0b78acf041e08341bc8a02824321144ce40f9952618742c081f50d4101f603e80f8800f078400340f989fa2d22077c0bf006a0a440188557033a283a01ac0ef11aa282c01a807f141900d601a8557141e032423440ef806a282c50680f9142600d40778b57029600c450780c9018e108c20940f99422232c50780c9037503be5098a0b141a26c401a873913d62d9c50780c9082503a670283ab1c320bfa03cca03052e224a01aca0b006a01e425488d5141a26c403f8c550aae2d9c1bb40c1909208ea03cc0bf006205bc13b807901d228442608a130b8e37bc06084a9141628345a68d8d18322b9c70080351a8a32a405881a90a162bd4230813918ce0fa42f28cab08ea34c45f98d7b0bb6218c01d84a913621ce413b816f141e36bc372841d1046387c31687f711161d6c1d181990f122edc10440e98952283450580c112ea212c39c80f111961b9407480ef185903a66bd84a9016202fc654807918322b9c01a8a0b141a2d34060897516ce06545d480eb0e0a179465584750bb6283c3728e1f006218b46d78e011a8a05bc0f387e517661cf441586831a6234e4074850b15ea11ec64c40e99bda363410c88231a6226c46a28a0b0e721e1463e8c6711a22e641ff85f11b020cf46c8845b15c204847078e110c362a444488435155e03a2077c5d10a31030601a8557141e032420e85b8808f078c0234079941e00d42548a0b00f228340608a11006209dc064841d00761ce428581a902de04743df87d9099607141ca4047852e011a03cc0c9006a155c20e85b8806b01e401a88d5141601fc506409382ca2a8a01ac0bf195228342548a0b00f200d45088975022e03bc27a830f1196212c39c80f116420e3c6168ded1c3e3804018803b0c5a34c46a2870b0bca32ac5f98a0b12ea045c60c8ae7043e11d46d78b4d13621ce46c68c6711a231c4126873d095a09cc69c88231a9a31ac19e8ae10c3622440cc83ab01e61c0c70b8e191c1e38447028a911be610d456f8d911b0235ea01aca0f017e00c40d484a9016200ec50985c7141628345a68d8d136203bc27a8e1f1c0201e41878d450e7209dc0b78ca90b2e16741fe83fb0c5a36bc01a84a9141601e450680c11bde03bc6d780bf006218b40d480b11426171c5a68d8d136213d470f8e01061e351439c81e7195235ec07c8c67134e2c4437883e9176e179442e8cab0bb604cc4968c2d0d8a173201acc1915ea05944278ae70272319c55186a107d2)) (q (ReplayFast.packedGroup 6 0x2b4c4f089af0aae38045018297168610c4069806d0a7609a44748c6716ce0db45da8d4508ea19d43a78279085215dc2ed80a718fa1cf43c38299173220ac15185f101da387c185850102e5015e34e8c6b0802062a025ca071426012c109873911fe280a029c33f0235012e507804b140a014c4658a110a16284c2e38def0d7e281c61684d10e0a002c6548d3109b2079c60c84ab1766302c655875f1406011c0b78a0d136218b46c68e010a7604bc0918e1f038e319c02f849708c2254469c87b102c609cc6bd818d0d3a12bc4458199075603cc3818e170c3636bc57040538d7e281c61684d10e0a002c6548d3109b2012c50281e7183212ac5d98c0b19561d7c5018a1302de28344d8862d1c0202dc5e28a0f1b5e2d9c218853b1686169c2cb859d1c3e319c24b89511a721ec40b1827300e632a435f8a07185a1344382804b140a079c60c84ab1766302c6558a13140628344d880b716ce283c29d8b4318ce125c4a88d311a721ec400584d90ebe058c13985a71c3e36bc023816f0c5a363470080531bda142c09181c705f62ff46a28d4d00be11845578d7b0fc631ac02b405399522e5435f8a07185a1344382804b140a079c60c84ab1766302c6558a13140628344d88bc5016e2d9c50784311686165c2ce8c67092e25446988d390f62002c26c875f02c609cc2d38e1f1b5e011c0b782971c02208c6bd818d009a1354061811b03aa2eac029805880e728446f785c70a16048c411811b038e0bec02f8d451a9a35ec635818d009a2fa202bc69d00ad017e0ef885f02d501666688160809b36345098a1b012e01cc33683db0d3a201457083e300be2e24052404b941e01644718d7b142628341818a110b8e37bc5038a0305ba387c3df89b10c5a0a5c35f8c2d09a21c140058ca91a6213646c6843101a6048c6d78c670fb22464638853719561d7c2ed82d9134e012c5db8a1b00f20a5422f8d4506e201340848ad707221cf410681488097284c5038a03141a18b43df8059060628446bd8b950d7e30b42688705001632a469884d91362319c29b8cab0ebe176c6388919085236bc21888e30b8e37bc16e8e1f1c02269c3c78bb7070605742c18a790e7a34e43d8811b18d635346a2852b0602069c516804a82bb32a435f8a07185a13443828c670a6e32ac6388a130b8e380430381b9182e12ac24b89511a721ec408d8c6b1a9a1c346a2815d06c50b665058841038d06e65038047092101666bd8a13141a0c0c50885c71bde281c50182dd1c3e1efc4d8862d172a1afc61684d10e0a002c6548d3109b2193c05b82d9141e36bc5b383990da2207c21880d30246071c35b85d50d662eac14a8785138627242fe8513106a302c655875f0bb6319c21486f1134e1dcc60b838318fa1cf424584151a72063438680590371071e0e38a0a8607232c08b88bc85bb283c097848e85b326c44cc86f3156d015e6c08a1500ad0aee31385b0856b17c411e80d481df281c61680ee8493091443b83e484032fec5f241ef9406004421880a10b79062e570853f03160ad418141e5975605546158c19140a2e540f7823d05b9033e0678a0282d305540b780530575046e6c6824880db0b8c2168a0702de0a5c069811b00a600b4075893d176a09a40ea831302d2079403683c1100a15f410042bb98322e5406a815516620aea0f7cc1917562e54615815502ba333a099ca0f01a6013c18440ef83ce225a05fc315132d015e57083030a7e02fc6f6805681d3282c2188293034623ec4f440579be60b6409980ef0c22066470080e8804731fc5ca8c190d1231c46438a0b140a2f941288023091207bc2ba4005975631fc5ca84ab18ce2e64505800500ad0c56566899c86072b8429f8c030606155c0994309941e10b462d42ff8b4e1fea0aecbab140600740ae42fd8fc60634010801b15f60aaa140cb9507661ac2071c191141e280c06982930bfe068c21886d7048a038c2048aa702d20a02141ce011bde28343c084da8503016c141828085f7281c0298297005a05bc2ce859711da2a4c509858903aa1f1c06142f58daa127a04fc7e3013d0bc617887f485bb17c41018480808f05bc02342c185ca331207ecb95006203f45d98bbd17762cc43308750857b321c12842bb852e14ac2d284e6856b02fc6f640158a1600541628453004a0c22159cd8d1a7209cc0c68d4d074e31ac34e8a1b17d1082616788631bde28445418bb7041103b669d85af01d90a9634e8040852b280c04b8b15146d052e69881088083155c02041098d06052a075ca0f005a0f52063cd910032055a011c0eb18e22e546438be50e66008c06340cf819e0422009c2950026062214ac42d02460d7a146c845149909fe1a2885084fb36bc1a687b909b636046bd427b807a235a13ac3e90015052e69c869d1a9a2b846358c210295093611e8b608493044c417845a82170924085839482e3112c0b8818f062a10b436b85b30582293a124ca03020e2d8a112c43305c60cb2110cb67108a2bba10bc9a509c507d661581f5140d05566158a07140a306425581548297219456f8823029506e66c081b884131f8c1db414d80421252041ca03086e0b8c576829301420dc4041407d93ca1d1c03e40ed8836078206cc90f0869035e06b80d90311020e2c182e3085a23ac041810901da13fc2de88dd029a12f20aacb9914fa) (ReplayFast.packedGroup 6 0x32a40158a090e7228442858a13024628344d8862d0b8e37bc70f8d8d172a1afc36287bf1a62015c47080731a8a2eac6338b11134e2e143788ab907d209d45db894f0dce136442e881f0bf636bc55b839f1af6267459285db0ee61da43b685e5084a32ac02f8777086a025c19a810880e700940258a0d0056282402b88e10f7e1b144bc8a030e72284c5088123136218b429886f11572253c373881f104a17ec55b839f133a27ac1c8824109f1015e36289b114d6162c42585ea809f17b4489402b941e00940158a0512be012c3628a03119628344d680d3141225e4359862d022e1efc34088f70aae16dc4f3866b061e20742028c57173e1102016c71d0e4222ba015c04b141a009401589ad1196279446d881f103a170c40f810f156d00ae50180d3195210c450689ad004a387c0258e0114261afc6d780750aae1904405836d1af600b40158a08805b282c63f808d0b060284149874f0ff630ac0188a0918ce14c41868691042604b43828c71043a18b46a284050df2151c21488c71956321c6988bd906d2306447986030e4a1d7c2558ded03ee25442ed804e8057280c01280d300ea155c40584311a623804506802d1a8a19041b68371164a060422289ad135635ec4f189e1195221f460c80870d12319c638889900e61afc382800b09b21e14506862d004a012c6d789ad1c3e36347008a1318fa1794655875f17e6176c3f1873d043234e46a68c6b1b020cf46c8818b03ba2b7c02b8d9d1b3e286c22384350be2228444e8afb0e522e641d384ab1bda00ac615408785261dcc3a78691085100b6069880b135a10c4320836d06e22c940c08d7b1b5e32a470f8d8d172a1afc1808531005a10141478c2b006231f45048c6710fa2264382862d0f0a179410f8c7118320da46988cab0e7a1b8c3af8d39031a176c3d88219175604f42518d81067a36440c581dd15be036420a4075804a012c50188cb141a284c03a89751096212411d85eb0ba2282203ac9791196048406984311416160c1498a090c5a029c04382e505b60b840688a0b0526034c4d68213145e092c12e89d910f203c41cc8043109608ec1c986730cf2233c2c2875b02a201d41ca40d18a3a054406188cb016e20342f54087941602842c180d3086226b40528aed12120e640bd830d00862d9c0688213173e18cc47d87e9010e0e5430087f0814f245405386408187212c63140b78daa08ec2fd86ee811b282c14980a117aa160c21888ff0a760232053c21301a102962188a0b01420a4c5ea832c812f0c640184057935a1ce431688d100e634c432f404f9b1a086469c80971a9a288c557843500ad00ae285805e804b283c5018a0d0096284c012830b1406034c2188a13014e282c57780a105261b5c5ea8225009e00ac2f3832301c900960128a0b0142160c218830b0b4e034c2158a091362101431687ef0c020a4c5ea864119461b5c18886910c1e10a44a382f318ae180c1608c3c804b282418585a701a6101421584310c5a26c43c683690fde190436b80b70862034c2d3830b0856190436b8371028626c439c89ab1392250c316897912ea24ec4f08025089611742728b590186232c39c80a48187281403680330416121c27c82f70e5a1c9c3e040259196009439c830b02f20efc0528a04816f284422583be814b0b7405240a7941a280c0258a1312f22824171830b0b4e034c202842b13621e3439c89eb014e0c2c2d380d3085626c439c8943119625d449d886902e203ac1b880a5140a14042988b591509029e508844b02460efc36b83c11589029639c89b10f7e1a041e5847f05f22892039cbb708061ef415d404b8096281c01f8a088097012c50440599a8a0382025ca071426012c2ab80591422283c0918073140612145a1837115ad01ce5038a1300b228440258557141e04bc70f81231b5e171c6f78ca90d7e30b426887051c02280c5a18c6706e200b46388537043a35ec6a28cab08ea176c052804b1426281c2ab80591422283c5018b431af600b435f8c2d09a21c146548c67043a14dc65584750bb6034c14b8123141a084c4748429136218b41798d4516ce26ac6388431025e387c6d785c71bde363470080a70096284c503855700b228445078a03168635ec01686bf185a13443828ca918ce087429b8cab08ea176c091837115ae28346a28c71136218b40978e1f1b5e14ec0c481c70e7a34c403940a7982e0b644d387730e7a1a0c415821904120e9c3988174814b281460c81e70a7612ac24b8189038e254463e8785105603bc2f880ec80e72fcc5098a110b8e37bc700859b1a723534635850b042601cc3c18aae812f2fcc159859a80e7084c02f4059940e284c02c807311fe280a03cc6d113cd01ce50380591416283c509820f041a07ba036ca0f0a76329202cca0d0096283c2ab8a0710fa28140b78059090a280a02ccca90d7e281c61684d10e0a002c509804b141a21f460c84ab140a079c5d98c0b19560fb40b787390f0a35ec3168daf141e26bc2ab8d8d1c0201646f6812f0a16387c633889900be125c21a8be509da176c4318073141e284c502806d140501ce6a286830d3a062c56f8d911b0216bc50185f1168614ec5cc8371031231f202ccca90d7e281c61684d10e0a002c509804b141a21f460c84ab140a079c5d98c0b19560fb40b787390f0a35ec6d78a0f13c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4b44008c711956321c0268d4500be284c00e8a0b14060a4c0508bd5009a351463f8b95011a00c40158a0918ce31c46438ca9185604b465586bf1002284402585c71bde009470f8e010e4634c43af8bf31b5e2eac1408d3900b200e408d8d4d00a5017e23a8c190956094402c8daf1af61a0c10c845b1046360444585af03320eac07987031c2e186c570869d1b3a367c50d8447113a0742029c649027901362988224808303a45a08ab6807334e4029401d942600ac5088123141a28244d8804b0e7200744f286d90eae2e3c01f87b50f9614d450186450c8e2b742188227156e09645e2880b0742162c34c826104be096c1298caf16560e44212809d09c207f4336877e803b012c0128a0301a600ac5048739142628440918a0d136218b44bc801d0aae202c5a189ab06e22c9401c8041027204c43508ca500da2a8c3c487690eda00cc2028c57006a049a020cca90d7e012c5068025005628445048a130246280c00e87391362034c2ab880b135600e460c86890e0a2d0c1b88b2518ce14dc6558c71043a35ec4f58daf0f0a142c31685c71bde387c6c68e0101b231f439e84ed0bb60104508812316860dc459280d30862202c50487390a1626c431682e3060214c4202826711ba1e341b48c83096a018a020cd450d0620ac10c80ed008217c434e8a1b088e07b45cc84ab1856017c45584608073034c2ab880b0e7226c431687bf0d8a25e45c286f115721da43b685cb0dce0c3c38c84050bee13a200ec04b004a25e45018ca90056282439c8a131422048c50689b10c5a37bc70f86bf00e63064344870518ce08746388537195600e4026899d13d6007409c8131026e2ae435087890ee61da43b68771086a1cf4276807506e2108c5928379073200cc10583d1024e1c3c311872b0c9a315a03acdaf1426048c2e38d8d1c02025c02c88631046222c0cc83ab01e61c0c70b861b15c21a743418d7a803b28340158a0913621ce4026899d19521afc0398c190d121c146338537195631c410e8785009600945088a130246171c6f78e1f1b1a38040438c2b095636bc03a83711af6029c6a284750bb6036463e873d0d06116c6c085af0be22e6400e890f13761184557814a80eb36bc0438c2b142600e40158a110a1600940db8a0d141226c439c804d13d6238c63380731832280c2188ca90f0a18b42e38def1c3e36347008b430b2e16746bd807501a103663b9868508521f1465740a79af636bc0158a091426009465486bf18321a243828537195631c410e8a030f0a28442e38def1c3e3634700834d0a62062463e873d09da176c6988d3904e606343d8811b104631ac445870d033217c41d58b9901e60074487870308c22df203ac0d314121ce4508850b02460b8c29886f70f8e01d4453878d06d2018e304839500c6000c24d4087941a00ac50489b11426009439c803919521afc0398c190d121c146338537195631c410e8a031422142c31685c71bde387c6c68e010a7605bc02f88ab010e11846bd8daf014e0dc40c484750e7a176c14440a781a610c414a404d804a00e447088df19521afc0398c190d121c146338537195631c410e804b12f2280c0158a090e72284c5088a0d0c5a171c6f78e1f1b1a38045b3884b156e36bc2fc804d1a8a11d405380d9027204dc3508789086a35ec2ed88631046222c0cc83ab01e61c0c70b861b15c21a74341873d0ed61dbc5b640d9942628340128e1f005628446f78a09140601cc01c8b6711c22adc069880b0b2e16740268d4518321a2435f87051952319c10e8537195611d40538c2b1b5e10c43c2850b0b8e363470081b71af6034606881ed040e2faa068c6890d7e1c1410e8537195611d42ed84ab1a8a31c424b8be50d0608640ba8456814f0e646d78ca90d7e3064344870518ce14dc6558c7101a610c439c850b024626c431685c71b1a05bc02f8d7b0bb60a545f48087027204c455c86a107221f143c48591086a083c39e8d310211021e0db8846809b00945018a0d007236bc65486bf00e63064344870518ce14dc6558c71043a00ac50487390c5a284c50885c71bde387c6c68e0104421cf46bd84ed0bb6013409c81370d421e2421a88631046222c0cc83ab01e61c0c70b861b15c21a74698818c809b00ac5088a09004a35ec35f8c190d121c14633853719560874638873d09da176c63e8a13069a36bc3c2850b0b8e37bc70f8e01036e2eac0b485f11a761ec408d8c6b1a621c3201ccca90d7e01cc60c86890e0a319c29b8cab18e2087402580251406034c218802b14121ce45098a11024628344d8862d0b8e37bc70f8d8d1c0229ac12c8bc5133e36bc425884910162c8411d85970b3a207c2fd8d310cae0e8434c85f31af61d7c09c85db012e35145f9803908621ce42858d8d142605bc02f88ab06f21184557809d10c61f8c3218823009a0e5201ccc2b175600e43e284290f4e1dcc5db873d010e111c0844039985625e42858d8d195e0e4404e864300721de42328b6c812f0b8c2988416810f2e5435f86890e0a302c6558bf318fa1cf469c811b1a9a16bc635801b13522bec127407582ee1c7c5924039972a1afc60c86890e0a302c0058cab0a0611d42ed8d4518fa1cf4341821908b6208c6c0888b0b5e06641d580f30e06385c30d8ae10d3a36740fc82070356093c01c824c80e7012c01289791406) (ReplayFast.packedGroup 6 0x18b43c08e010bf600cc70f85eb013e0f4438685ed0d5612042358bbd047a192c2ae4043940a1b143df8bbd17761ddc334866712f61062019ca131422169c0b84025941601245084015800a28345a6801d14160854508400d9416284410a8a06800328340028b4d18fe282c422801d142226c431687811952284c35f850b0096280c00088e31b5e011c4bc8d31001a387c6bd8025073e1d145d589ab00660014506801d169a280c29d8014806730ac018812d100232ac021801d1422142c50689b10c5a0014422830d006621d402b40438d0a013418382c50c12010a02bc3290fe100966bd8a0d0c5a26c400e8005169a282c0258a030002011c4bc800d1c3e34c44228daf11c628442858c7f0f0232a450986bf07a20e645d58057000a283400083d1073200745a68a03142600945084057985600c409688011956015c026c4750bb635145f98a0b0526034c5098a110b8e37bc7008d391a9a160c4758123031217fc259809f13b201dc01088fb0729005650980251421003647180d31422142c00288450b4e0c2c1bd82ff02fa0efc3178941002a26ac3ce89d9068a1504019800d10de21c419d832a808f00145068a03169a284c00e8a11140e14ec01240019406012c6a28a0d000a2d3463f8a0b108a2d4c509801d1422171c4d88ca90d7e2aec4888c63055a084c1bd85fb1c3e011c4bc8b211566000460c8d3118ce1a245d583e90a6e08740118cab09da01644158d39009a055419f8d7b022636046d78282809b282c0a7853b096e1a12023ca0b052628442858a13140e011c0a7853b096e149c157868509fe0b14302860905aa0e52025ca13000a280c00e8a0d169a21144d88a110c5a012a021c04d14222e543df87230b1a0aac261804280af01345058a11172a1efc0d087230556144c5de8b31047a169432584ff199a1e342c6851f17c9013660c84ab01fa0af2025ca0b0a620a4c18080a1024606241b8838b17aa2dc4306401d941a001400e8845115201142918b9e808b28143df8078803b00145068845003a284c5a988a91196084c3a285fb14060dec02288ff140d01161688b20808701842894041890202d2015c0d308622104012c123038d00764e78739017d0016507801d140a012c0158a09004a001450184311426284409187b5007e1d0436c89e5141a26c4316807d141602843ab804108ca137c2fa823915ba188c3d787cf05860f3a01cc293019e0292002ca0f19521afc025801d02761c14005802b141228143df8025142628440918a0d136218b42e38def1c3e380469884d9140610c406980050aae202c5a18daf06e235ec01c85571af6202c5028a0d141226c4316873913562eac02187731709010e0158a090f0a1ce40128daf0aae32a45ca86bf009604ec382800b140a34c426c8c17141a26c43168a131422171c6f78e1f1b1a380463e85e519561d7c2ed8c671622269c638873d1a7206343d881e104120ad40b34039941631fc456858301420a4c6558c6717aa1d7c6388ca51546176c643840504ce0da430080c517ca34e40c687b103c2128c0fa80b915ae230c02281d6800b280c069843119521afc025801d02761c140058a05004a34c426c802b14121c8c60b8a131422048c2e38def1c3e38040218a0b18fe22b4655875f18ce0b640418c2b03ea35140028bf300b236bc01c4041941602842c1843116ce190c37980408087280c0698431009600940158a09003a28145098a11024628344d8862d0e72015c470804301420a4c0d185ff009a160c5b38ab70c8617a41cc839513b2051c117878f170901364d587731709010e0128a0d003a2814025802b1412015c5d588e30f0a1ce45018ca9172a1afc09d8705001634c426c8c17136218b45098a110b8e37bc70f8e0118fa1794655875f008632a45ca86bf0096007409d8705001628140128d3109b200ac50485e519561d7c63e8a0d00ae2eac47088e30f0a1ce450186c5182e26c45098a110b8e37bc70f8e01156e36bc2f6846b18ce269c6388bb70e7a34e43d881630236059c63585f11a9a07d406a8d450eee14ac516404393d611144d58daf0086319c58889a718e22edc39e8d390f62058c08d816718d617c46a680d51a8a2cc42d28386808727245ca86bf009604ec382800b140a009469884d9005628242f28cab0ebe31f450680571756238c4bc86c50e46305c5098a110b8e37bc70f8e01185612ac5d9873d1a721ec40b1811b02ce093c5de8bbb166226a42d286670cd231ac27f85bf1a9a0eb44a78d450b9220944858712803b280c509802b142200745058025009a279406b8ca90aae160c63f8123141a28244d8862d0b8e37bc70f8d8d1c021afc218808d0142202c3a787fb052630ac0188c6702f60c3402182130d2235ec096880118e2099c17984291956321c300860308ea1fac21a85db17ca218c34182a4809b012c0158a09009a1ed45068a110e821b64509801d1416160c4d880d700be284c0158a11003a282c06b804b1412013450180a1086211943da8a0d0e821b642c1805309be17d411c8add0c461ebc3e782c30851017e02984df16a617d456e87af0f9e205c1ef81150851014e5058a03014210c45b3880b0c86097c074404d942600ac508801d141632a463f85c7141237bc0128e1f141a012c6c68e010d7e280c04680a1052630ac0188c6717aa)) (q (ReplayFast.packedGroup 6 0x248434d80768083010404b8a0b10163152020ca0301a6202c50180d3141a26c400089730c5a315404387ef14160a4c3fd8213041a0f744d589e1137e027c2188ca5014227d403684650d2210a462b8041057202ac4a2893912462f6c1be8901120e0ea41f5870e802f005c4ec40bb941616a446a8a03168a1ea43aa80468173280c0008a0d0b5201fc50582930142068c21980d3136218b43c687ef12360ba42c48213012a23ec1ca82d707c204945ff40b581a626c455f8c551416261c3a740ab8572010400089730e2615344818907063e30f4414893706fa1e4a053c23f1405028e03980750a4101de4118d9103a62b8456f8233090601cc1d580f300ea01dc70887bb13ed027e507829316861fec069836d0426276434882f280331a745708d7b141a006430d8157090636440398adf094227dc03b80f2803300640e0809e810b2b7c119848300e6128404280f2813f0b3c0e480898d3a222c57080730c36022204bc7fb01a628bc202408980ea124a043c8d513c627144d0408580ea01dc2e38dff13ed020e46085eb0bf60d4c11d407d81320f9c39a40038006118203cc48d040606f2000c001140500c635f84d1006101de70c850c80eb385c28640739c3e0662032c6c70431018e2ed821880c31b1c431405f8d8e219202ccbb31815013621f8a12809721ec124404983ca281a023c0e9140500466518a0e801f003c00840458a0611d2021c7b515ba0c92020c2b1056d000611f8000804b198c30a40058fd2247a000ca09141e284c0028001004a01142ec8a110aae28344c689c70b12003442282c909de1d045a98add04c6097c12d80410f6a1d0456e86d90f5e1f244718a0b141a26c4316884514260c0459480950a86010c2a1830115ba142c5c784d3036e1e7413f839480872814021896112b625ec29282108087283400e83ad114e228c13d840e8083011c4bc87b50e822b7436c87af0f92280c2c48a0b141a26c431688450a1632245c78041036e0e7c3108aa3014621cc43f8883015625ac2a08b71114622943ce80430b31011e50281a107a2221c3104045808a281450380250aae00043a0800514261b3c5068845169a263426f8a0b0b122b740a788c90c2e0f5c05181530365011650380451422284c28580250aae00043da8741000a011c5058291141a211426f898d171e06dc130825f04a6161c26585790851011e0028b4d1419011600085d90009009650180010f6a1d040028a130bb2279450880250db21abc5068845001a18b44d88b53131a13bc0e784df141627f44e38add05261ebc3e48a0f008a1ed43a086d913ca2b743d787c9138e283442289b10c5a011c3da87410db2279456e87af0f92271c5098a0d108a26c450881cf0c5a142c4bc81a107a21884102887312d6150445188a50f3a25ec50f85c90b1a131c1d48367107a04d41cb404792f206841e88621040a21cc2a087ef114622944bd8a1f0b9210640cf839706ce0dac1d44045940a142c5c781b7008a283c149840708662ca4453810b0cb101164bc80410c42028c439888310fe25ac2a08b71114622943ce8a1f0c12010c187830b07021712021c33100ca0fcc41f83951052041c24c404192f2271c506884507a217ec2fc89ef06ca00ac4b58057114a0c2c1bf402b90de21c441340259426001400085d9142227945018a07141a0034505802b141d00065048001141d005639c8789144d00065068a13002a280c06980010aae00145a68a0b0526009430780a1024609145ea80270ce900f65ca8c170d121afc4568cab1a622fcc50287e3017604a2019c0450a461132012ca0d000a2d345018a0b0526000456989b10c5a2114509801501a6155c5e080a1024600945ea863e802b00cc5088015141900ce50180010aae00145698a0f01a600cc3fd8a2f04262834422862d136200945e04033800a282c5a68a0c804b10c443a8266803f19bc414401d941a18b420c819f0ab90056502895f135a18b402287bf0d0214145cf87588003283c0008a08801b26c439c801e8003284c00e8a110b8e37bc50689b1000a21143c08ca91c022e5435f8b4d18fe00045028c170d1222b44008cab001a351423a8015140e30ac39184ab17660aac6438059105600946318745175626ac6d789c7138234c469c8d4d1af604a401e8a050d8a1efc316830b09f624d41d6819f083200cc2ae403d9c3e027c14189a9008100ce2a988a300ae172401e863c804b003400a8a07000228143628a0d000a2d345058a030526034c4228b53142600745088025000a2834000800d002a2d3400e8a0b14060a4c06989b10b4e00cc5098a11000a2d3450580d30c5e169c1cc81f280670f4448882130c1e038c18b40258bd60f441cc80a111d6048c12285ff17aa27641c88aa70c6612cc02d80810112021200aca03141a00145a68a0b142600740158a10801b32a45068005169a2e5435f8001182e1a244568cab1002281463f8a0b108a284c00e8a110b8e37bc4d887811c02280c698875f1af6176c5d5800d0e46005461584ab055634e43d8803318c61d1447189ab13fa271c4e08b29008612040b3827d004a387a019cdaf195228340028b4d172a1afc0008c170d1222b46558a05003a21145a98a131a6235ec0068723002a30ac25582ab1a721ec43628bab10021d7c2ed834d18fe28442e38def1362) (ReplayFast.packedGroup 6 0x74c0638b60803735ec0c68a291af6283434e81d309920b3a00cc1591856281c5028c170e461f944ed400f9a8a156c5148018801721743af80210036076c24640019412280c0198a0d007a002c50780d3000206440c7819c8003003c00088d50c1e10e201ec00b0b4e283a019ca0f00160c2c50185a10ab1009604c87348047351441580248033008c0ab802100360512007ca0d001e283c504803313621ce400089cd00160c2c46a899b0ac2280a007ca0b001600645038a09007e283c2d3800e803328240198a0d136218b400c8a050f7e002c0008a0f0616169c5018b43166a158406986d7083e0da430788d50c3213a44cd803d0bfe22e2022cc6718fe24bc6a28a0b141209445148044808332ac020404582ae0d541ab801b046a008c0ab814d0be100665068a03006601142ab8a09136218b4005800111aa27944a489e113c6283c185843106f6034c0be8561080a15941338c551336282c4df80a10032027c2f0874f140e1f1429884650eba02ac62b40459406282401989b1141e002c000830b06f615841ee40418d0608040fb4033847e280a005ca09001600040198463141900160028a0c807b07ac15480f48067002c0198a0f1406000446a89e50e82034c50680670c9e18e42c48052806708fc50140318526033a012cd4500c234c4514401d9046022200bc2310455004602f8b3f00c9002e506800b141e005c503800111aa26c442289cb123600445a6800f1415004611f8a028017002c5068001002223544d8807f18aa155c5b38b431405004611f8a028017005c5038a0f141600440058a510485002e5068a0f0002235400885a912e2002c559881f103a2e7c379861c801700045ca86bf002e30b40188705001622b46548cab008a35145078a0b0022168c52885970b3a16a463f8d8d1b5e281c6bd8a0d140a30640f384ab0556319c341806314062eac0d18175011a2b8429f8dff006601ac4458073075603cc03a8c031a6228a40128d91003a093456f4033942237b4308802d8c360a7c0514011802e281c505800f941e280c007802d041a0042016ca0f1406003c2428183002100766c68adf104236746cf84471022227406280f8803305bc50780d3168614ec1b6828e802f283400c8781002e1b143918bab140635ec0008a0f01a6011c5a688d51362174c42289cb141610e4043847912360a4c10987450c1e24544ef801d1146107c20380330bf628446f78809093a351465486bf100234c44568cab0ebe283c0698a0b0526084c48a8c7f1b5e319c28f8be5007a0d2c411802d0306061c008402d982e2e5461581f5079a17c401187ab10262b840424025972a008c1fc8156803b283442289b10f7e1b1431687ef03e20da400e8889111a00b44bd8025072e01043ca8670808f08fc50140258bde0aa415c80248033283402389b1000223545018a0f01a6006462a807f0aae202a00cca03141e10c40698001002e174c46a8973141a00645b3880b156e0144142804f07e9006602380170002283c50180d314160a4c1228055014228344d888d50d8a25cc04380491146229400c85a905d2246c10b82130b121fe42e484a503961c4a00cc41f1a62282c050829318fe283c21880d31b5e36343628723000225cc6bd8ca90d7e2d0c2028097080e0db41b8830f145e0c345518c1702763514353895d0aaa197404788ad100228446f78c2b0d7237fc28e8cab09560e743af8bf3055636742838a290d9a0062024c017008e01dc50780010ba61b1402485a90f350126506862d008e26c41b487ef17b20004043801700ee283c50180d314160a4c12280550bfe02843df86c512e62d0c1b6837100922784016806d04261fec0408a0d0c5a26c41b487ef0f7e00044ae86b901ea07a41638041162502062e5863d0dfa0d6c4e8406d8002021c03689aa8093021c46a86c512e611644d0899912c21624109802d0091013e453804e8033208c00c4077941e280c0698a0b0526091402a80a1141a26c400088d50f7e1b144b9862d1096318c3a280870aae27844d58589137e01b445184050b9228bc024406d941e280c2ab8b4306da00044df858913c2034c5058293048a015405084310d8a25cc50687ef06d200b4024820d145e276421484e9108204cc055404994160a4c11181c30aa9011e11f8a0280831efc33d86ed059a0e5a011cd4503c5005e5028a03141a000446a89b1014e008c00b841f141e101c18080d3086616a4206828d00fe2d9c50582e91342068c05082930426162404a88fb0a860e5408f87fc802f283c5018531141a26c400088d512e618b418080d3086602d42d4828d00fe282c05085ff048623f402a80b910922d9c4258221164608ec00b800113261d0c5cf82eb057e091c32d86650cc20e5c34a82f0802f1ea400b80ba8047029c50689b1000228145018a0f01a601045018a0d141e034c05389b1000223542d4828d00fe282c21881a3014217fc149802310922d9c4258b230476207c2fd8b9f0a9e2d143d481390eaa17a40238395049609740548b2a80471afc60c86890e0a002c0008a0d11aa283c2d4807f115a32a465580451416280c4d880a7051a10c405088fd052636bc06985ff034631fc6c68d45175635ec48d82e918c62d4c2c482130106147447d82291a6228446f781cb08c202045f98c6700921b345f487e30046))) (q (q (ReplayFast.packedGroup 6 0x44505878518fa00640de8d31141e00242d180b1037e07642ab85a712f206ec6f78a111b1a2f946d78003074a0b3c0074011941e280c2188007140e00242ab85a70b4625e40dd8a11136203242c185ff03460a4c05082df060a0404008873903b2071432789ab11c22d9c55b8a7515f20654321839910d6051c5178aa7045e016c11b83f107dd004650780c9140610c414982df014217fc2c1841d001a2f543bf854b061a2aa416d838c801f35145f987391bde28444d88a290046208c01f8ae10d3a175c4d38bb6801b02841498583136223ec30182130399000e6a28bf31af6363451486830022208c01f8ae10d3a000c010400b941a283c20e8a130012168c2ab80c9001a282c00583010b06003c0918a030bfe02f40188293014227645ea88fb0722150c25980db11ad003e0048557141e001c5038a050b4e28444bc81ba8017001c6158c1715ce281c5028723125a28340048557141e168c006812d18fe282c42287810d8a02c46988a130b4e03246a28979037628446f78d7b0b06280c5d585ff086202843f2801901f61194246800b17e636bc00f80270696208c01f8ae10f56003c65485f50052137a007cc7f1416319c0074029910222144998826804f282c69887e300822fa4654825f11f5007e50780c9000e281c50680090aae168c0068a0b08620284232829314262f542c18979108a26c420e85a70fa21acc4a788e3061e207c0818b9f0762108c4ce89b515522204442801e803b1764465812b04261ce43a1874514162b0c642401b940e1b140d787108013002450780c908d1005620e803b06023042004ca0f00120dbc5a18a028013283c0648009002a011c0038a070dca1e4200ac0090e72001c5038979002a09dc50780c9007628344d8862d0036007436286dd0db61b540938af506362adc09c89ab0d422ae43c4876d006a194462b401d800e281c4bc80091406006c3728a0f002a10740648a0d0c5a26c402387390b9616e40b6830d08461bc40b2401b803a283c5018431141a26c46bd80c9008e36340588015007610746988ca900121ce40038a0712f2351413b8c2b142237b44658daf151616e40b6880b11ee0c341838371054226ac211874f04362c9407b8a131c021624048808b04d20a2c6338b2b035a0a6c0c9850f06420c740fc85e5005235646558595096221745f980ff07361f8c22484cd003500760048b4d141900260048a0b141e032420e8a2f0b71002600e8009004e279450780c9008e001c503889f1416005413b811114061f6c21881a502fa0dc41a084d70b06284a013c015141e282c064827716e609aa004ca0f0192001c503889f003a0054505827714062a743ed802702fa001c503800913ca282c1498979073e28344d8884508c618b4277898d044e284c3698365103e17e42a281c30056182c19987ef114a0dfa013c111034900765058a0f0192107400e8a2f0b71007650780c9008e28444658a0b002a09dc0038a0714062a743ed817d11b5006e366801c802b006c0138a05002a2832013ca0b000e281c502801b0d8a283c013897308421ae414e8055027d009e0138a0f083a145c5014027941e03242348049141e10745098a0b0b062834502801b0cf6001c50386c501922dcc2dc8a2f1366013401389b11762281c4bc80530095009e50980491416283c20e80c90b7228bc0038b73004e09b2026c845141e03240038a07140a1b1400d8a0b12f22dcc4d989b10cf62ec40268007004e283a026c265009714bc17782268093283c0648a8a8037006c50780c908d100e650582e30072280a019ca110d02184a00dc01b141e03240238033140608fc5018a0f0192283440582e6808f0c3c02f4033941e282c0648033083a06c2019ca0f1416011c019836f0af60462019c0471b1a006c5078a0b11aa001c5028c1715ce25a4615812d140e25e436280c90dca1a9c46d8a111bde36bc654841d016232ac2dc8475061a01240c2864106e2280c5d585ff0346028414980fb0a7219740194049800e281c50286c50036283c50588d50dca011c064841d0b720c340588c1715ce25a4615812d11b632a465584751b5e25e43538def1422363402482e514062eac2ff81a3014a03ec29c80339bfe00ca024c827140601542188304808f006c5078a0b000e281c4bc80c914060a4c025823f141e03240038a071406282c0508a0d052617fc46a843909be183c54e804701be009c0b681a90099006e00d823f1405006e0038a0712f235146158a05182e2b9c4b4870b0d8a283c064805d0f0a0f2c0308d31083a02c45068d7b169a0b3c6c6804f1bde2eac4b18049037a06fc3668065061e36bc411805115c2006c5f287911951019650780c9083a16e2030ca0f01922a2a02fc63b0b7101765098a0f141601741868307145e280c050829309ba19d202eca0f083a03242dc40519c02284c5088def0b8e0142019cd7b140a34c46a28c1715ce25a4615812d19562fcc63f8a0b0fca00cc283801b00c62b8425780518c360432013ca0b1406068c050843105260c145ea8027154e01740bf404f8f861aa2024cc2b182e1f945738a07140a1c8c4968c67054d011e50181910b4e032436b85ff028602844218ac513b20374065403f942638042e3802c807b2764642403398fe282c6158a05182e00643f2855a804336346bd8a0d0d3a) (ReplayFast.packedGroup 5 0x281c4bc800b169a1ce45018431001a2d9c42588491346065411d85cb16420c340cb8acb11c20f4450885f90036024c04e880500220a7412b825505da1c44472807b070a1a3c3c580188023280c2188af1019a09c455380b300b6057c2b6856a801b283c00485a3169a1ce431689b10b4e155c0038a0714d62d4c4f58975133a237c5088111001a001c50389790c5a26c4362801c801b00341cf823b1422059446f8a03140e25e406483d10bf60e642fc85cb072213e41c2809d0022280c218829d0ed22bc43bf83a5003100461768b6d0eda0062006ca0f022218b44d88b250d262bd416981390ca2201a005c003007609dc507841d142600240648a0b0016160c50185ff08620284008800d0a16007c32183fd0239007e07d854b06c2097447d400d8022283c5018431141a107400485a30b4e155c0648007140e28446f688cb001a030c5b388490b1d006e2e58a0700361bac5558712803b2e143b4876d0e2a1ba43738ab880331d743ad8389088615bc2534011800e30ac5d58159025a283c0648a071416280c21880a108ca17fc07d800b18321f94509858318fe25e46a2800304ee283400485a3016234c42ce85970b4e155c3c08845003a28446f78d7b1b5e319c49780790ebe2fcc013834b104600fc57087ab008a32a436c898d09be00a400f400f818617aa006c007140e283c00485a30b4e36bc6c68a0d0aae232c0618a131416160c0058c1912f235140018277083a032401d862d136202c46988e010b3a165c6158b53117a13ac56185eb0bf6084c65480b7047621b413782e50fd22e741438293036a02bc5d481f902b21f940968cab0ebe2fcc6bd891f0d9a0bf40ff88230d3a2b8401684cd084e290c1e183fd01321eda005ca0b000e281c4bc800300762834507841d142600242d3855701921b140dd86731422280c00885ff0862003405084650a960b2c1938c5906a2274a001ca0f0012168c50689b1016234c42d385570192001c6158a07140a305c3918ae7125a1c2c0058d8d0006003c3c28739060628446f78037004231f42f28bab003206f43af8daf082635ec12c8023031a018c411803f15c21a740ec8b6080471e140048557000e281c5f28043195100865068003141e003c39c8021140a10b40038a070d8a1dec3bc8a03060a25e422a4021941e00242d189b101920ce44d5400f8016284c0018039141d000e0058007140e28143628a0d141e002450985570022282c0018ca90f6614d4007881f0c8a07ea007ca05000e284c506800b0022282c0018ca9140e283c00485a70f21000e0038c2b182e2b9c5038a050e4624b43858bab0fca01645098a0d0016)) (q (ReplayFast.packedGroup 4 0xec46b803713621ce450989eb05c629ac471801509fe02b44fc8337028200bc21186f680230f9c1e1807100de039a006cb670ded00165058a0f00160c040018a0d1362001c50380110d8a1b7436c86db000a142c57a8c9902720b4c3288bb107a20032002c007140e004436d8a0b0016000c13b8a0f083a283401d862d0012168c4d88a130aae28444658b4f117a030c2c18b9f0fd210b400288750a810016002807d0d8a1b6c5cf8213156a0c04509859d0b2e169c2ab8017173a207443640119416002c0018a130012283c0088a03017a29c400c811113b2004a00cc007141e283400485570b462d4c2d38a071422232c00740138076107418088d70a16282c13b859d0b2e005400981370ae631b40d540178656004e5058543028e02bc12b80168023282c507800b0602000c01d8a0d083a284c004859d0b2e280c05e8a7105260044088850b11ae041400a89d90d0a0d240a3809b167a2164116401184ee283c00485a31362155c0648a1100660c0c275879d042632640cd826e801b284c2c18a0f001610b417180030076107418088d70692142c0048a0d136209dc31680570b3a165c174891b042621d4009817b005e2b3c19b828702b632ec01280148017000c13b8a0f083a2834064803b0c5a00242d189b11426165c2d38557000e) (ReplayFast.packedGroup 3 0x141200040048557000a282c00188d500fe2832002c005141e00242d18b670aae000c46a8a0d16a6030c4d883710b4e001c503800d0016003c561869314210016507841d0012168c00188d50b4e155c0648007140e2834061800d1422003c50282770222280c081830f08da0c34002400f8ba601a2006c8d501860bd400780c10105002e1ee87450f3618dc11d40058e021b7401e40039426283c00485a30aae032420e8a0d1362000c13b803b0c5a002c180800d000a2d3439c897514220b8c21689eb0a16015c0088a0f0006002c18080c90012168c20e8a0d001a155c00289751422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004009000000000006000000000000000009020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004009000000000006000000000000000009020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004009000000000006000000000000000009020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 84, 87, 157, 158, 204, 207, 218, 235, 243] 0x8080004009000000000006000000000000000009020000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
