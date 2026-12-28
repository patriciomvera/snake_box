import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc56891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb2d5e2ba)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140850))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b634c6589b)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcad8e240)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4f01e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbbd702de)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd9dac248)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b452825) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc758723e)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c457891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c678af)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xd5da4346)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac728e3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x1722a453889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xced96242)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x73066)) (.fork (leaf 0x16a2cc51833) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4c821) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbfd782ee)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdcdb224a)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10e1bd) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11f80e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2bc53827) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121892)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbdd742e6)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb024a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da39471865)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x420740c815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb8d6a236)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239434865)) (.fork (leaf 0x17e2f45d89b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xd7da8248)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22a452889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11e80c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16224447889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12689c)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2d45683d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc4581300)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11a804)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1181dd)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762bc568ab) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x123816)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcbd9031e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x5a034)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x12589a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xda1341680d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c457831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb7d68236)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11718d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62b45588b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x124818)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439833) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738e3)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1622a452889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x122814)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15629c51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc0d7a2f2)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdd5b324a)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822fc5d8af) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15222414809)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc658523e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x139842))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1de3ac678af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd55a3246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c434831) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15229c52889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcdd94242)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6a054)) (.fork (leaf 0x1762d459833) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11d88a)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2c45688d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6989b)) (.fork (leaf 0x14622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc9d8c240)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb9d6c236)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xd8daa248)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb1d5c2b6)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d22c454889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x143856))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b724c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e234466891)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x1722d4598a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xc3d802fe)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x109159) (leaf 0xb355f2bc)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x15a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd2d9e33a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcb58f240)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5602c)) (.fork (leaf 0x16e2d459893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125643484))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3345688d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12581a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235464859)) (.fork (leaf 0x104a07) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b806)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x10f18d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45a899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762b45582b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xd65a5348)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22a453889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcf597242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x79072)) (.fork (leaf 0x1e62d459893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14227c48821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc05792f0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x11018f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xdcdb2362)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc5382f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d452895) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11f88e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5563234)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x132834))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c434851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcd593242)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b846))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11d80a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e27c4780f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2c4568a5) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb035e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ca38c62865)) (.fork (leaf 0x117195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2ec5783f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x120890)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b236)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5589b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb155b2b4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722c454889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd159b244)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e88c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d639c718c3)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb4561234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2b45588b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x123896)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x118a2f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x121812)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x103145) (leaf 0x5b036)) (.fork (leaf 0x1762d4598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbd5732e4)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2ec5789f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x1822c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45a839) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778ed)) (.fork (leaf 0x1762bc558a3) (leaf 0x141852))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x124898)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61dc39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722a452889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x122894)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x104147) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc59893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629c51883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc157b2f4)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0x14224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b3364)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45a895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b452825) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc6d8623e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822c457831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45588b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10a169) (leaf 0xd5da4246)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239c728e3)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x1622a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xce595242)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6b056)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x128649276))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbf57723a)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6589b)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xca58d240)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4e01c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xba56d236)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5989b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd95ab248)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22e454889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd1d9c336)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc357f23c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639471863)) (.fork (leaf 0x1a224446889) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5683d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xdf5b736c)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29fa23bc477147a299a260c8790981130e45b88b114fd092e125884b098321f414344bf94d2129425384bd852a0a0225dca6708e612e604281dc896f168c487857888eb11cc23a86b6896b145c52f80cf096703f407f82848963288c5078458895f299c0f38aaf03c512b60428a67146229ba255c1430d5e021423d81dc89531f74535424b94da211c125884a894f29a452f84a506960a0412a82a8894b297c1a58079018d128e2d085a314ce11cc53844a194be0d2c03e80c6893f0bf417d8280893b0b74171828489373c64794435b86b6356224bc35b1aad124e1ad8d5489030d6c6a9447f86b63542073c0e718d911f60738c6a88c7039c634444181ce319a21dc0e718c90b0e1618c5e885f0b0c62e442d8586316a215c2c318b110a61618c56858b0b146204427858a30fa212c2c51879108e1628c3a88030b1461c43f186be2f7a1f1c35f17b90f7e1af8bda879f0d7c5ec43cd86022ef21a0c34117590f2e1a08baa86870d0c5cf436386862e72166cb8f06c60b345c043c986c62df21d6ca5d09dd0e7e52c84ce873b1d9c49f43958c7a161c2fe439381e629821c8cd6b1ada0d863b58a6e86b735340008d4e866b1afc36086c30d8a0a1c400880314fd0c7603c807485cf24444898282858f14c453742c5986a0a6461b42c398a631540a1c5a90b56299c0a18a708583310c5558c4481cf31841518c6281a730240698c0a8017002c60d8c0918160b04005835d06be306c0738bcf17be2fc40058c1d17f2300a160cbe31549039e6058c09178a2a7c5e3400b8722039c1af8be106ba2f4c1ad8bc306822ecc16282c3058e0b9c18e82c100163c9c7928b428017002c5a842c185822d7a18ec31d16d10b9e1738b76858f0b1c5c342c385862e5a162c3351749039e1af835d06020d041a18bf517ee2f8c5ef8bcf17a22f145e38bbf175a2e7c07382cd058a2dfc5c08b7b16de05d45b640e7971e2e245c580e706c10e465fc8c0686c70d8c5b5828916d90d8e1628b6e86c3157c530435f97aa0a845eb435d86020d6c5e0430186ba0d7c18082cd058a2e445c98b8b16fe2e045bd8b6f02de2db21afc34317410d761a08bae86b70d6c1a1833517450d6e1a08bb086872e640018b9a86832e9c1458ba8866b0b0c1808b9485870b1c1618b84858f0b9c1638b7485cf0c741738b66863b0c7419a8f251e462d0219ac00b169d0c761608b5c86030b0c1668b8285870b1c1618b72858f0b9c1638b6485cf0b9c1808f231e422cfa180c00b16990b9e1608b5a859b0b0c1628b7085870b1c1618b62858f0b1c1668f211e3e2cf2166c00b16950b1e1608b58858b0b0c5b082c5058e3c7478d8b38858f002c5a342c585822d52161c2c3058a3c7c78e8b3a858b002c5a442c396ae0b0652d8b528017295c5a2400980122b8400542bf80122b7c00542bd80122b7400542b980122b6c00542b580122b44005400780122b040054005800a2a3c00342a3800a2a3400342a1800a2a2c0034003800a2a24003400180022a1c001429980022a14001428b80022a0c001428980022a04001428794ba296453d428594b6295c53c428394b2297453b428194ae296c53a427f948a002a13eca43001509ee520800a84f3279c005427793ca002a13ac9dd001509c6474800a84cf1e0c00342658f02001a12fc77f000d09363be800684971dec00342498ef2001a123c777000d09163b9800684871dc400342418e6e000a11fc735000508f6399800284731cbc00542378e52002a11ac5bf000d08962de8006842316ec003420d8b72001a105c5b7000d08162d98006840716c400342018b5e001a0fec5ad000d076e2bb800283b3151c00341d58a82001a0e8c53f000d073e29d8006839b14e400341cb8a6a001a0e4c503000d06c627f8006835313f4003419b89f6001a0ccc4f9000d065e27b8006832b13d40034191897e000a0c7c4bb000505fe25c800282eb12d4001416f8966000a0b5c007096200120afc007095e00120aac007095a00120a9c007095600120a8c007095200120a7c007094e00120a6c003094a00020a5c003094600020a4c003094200020a3c003093e00020a2c003093a0002097c00309360002096c481001104a623f8008823b11f4004411b885a002208cc42b0011045e2148008822b109c004411386c20022088c28b0009043e144800482130a1c0024107850a001207dc281000903b613f800481d709f400240e984f60012072c2790009038e126800081bf092400040db848e000205dc245000102e61208000816f08fc00040b5847a0002059c239001102c611b8008813708d4004409982aa001204bc153000902560a880048127053c0024091829a0012047c14b000902360a3800481170514002408982360002040c117000101ce089800080e30264002406f812a0012036c093000901ae048800480d3023c0024067811a0012032c08b00090186044800480bf01cc000405d80e2000202dc06f00010166036800080af01a4000405580c20012027c05f0009013602e8004808f016c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf7e14c8671037e15e42d08a66807b2c843e1403b807a00ec53484cb14c50d0e21283df185230ac6108c1f17f2297c0828a611812303c5fe834317c615521efc3df18121d8452f8bf917fa0d0c5f180a48eeb08b410947739c26177c70a41898312298a3b8c29b053a0a023b7cca30c8a32921b8c3710501123e004848f093103d607a8a608edb27144c68b2313091c263848b8c87bf0f7c60946ef8dde3bb23b5c6ef1dd51d861ef8c148dd71bac5dc46d78dae2f223adca69006e015415547398f8229a239bca650d861a5a399cec71d921ccc2108a708e6b10742068a7c8e673b1c4e38ec88e5f37041728dc28e5b33dc3638cf88e57384c43f8e148e53021453788d114c11c9e53482a901f60aaa392c653036e0a1c391c00505091c7e699871b1a611c766828d0719ee33e46758abd19c51ac66e087ed1b85106e3588a66855b0ab453440c594be031c55080c4882b106c53589d3082a29c2389c14107511c3e53482b10c632a4c15645e1933a1aea2eac13f0e22299a2e6ca09140e29fa2aec87b10ee29fa266c4cd14e5145e28b84d194be033c54980ca87c710640ae83ec879b1e5426387be874b17342ea828286bf2924268435d838e071414043018b4e18c216ac33910fe29b2162c2d514d50b0e2f285e705050b061d28a7081cf17842ec828281a7299450685850d25034640b8813050502be6e082f11b85002e160870f01ce0b0c1a08c51058a0f8c1e6800b06020d741af8c31183e30cc5f18bf901a22f8c60f8bb5015e297a068cbbd17a2034c5f18c21183e2f145e380d10aba2982069cbdf179a2f745f98c0301a6305a1e6c3cd17da2fe460043e397f20f8c6018c19001630ca387c5e918f50b066478c8d0e1e31f41608c7e8e1f0d04626842f08fa109e2f48c788683109c38783df18320d041f18c048e1f30bc1ef8c131812302c6168c21154e307a1efc34117f230021a1c2cd17d10d0616683cd17dd0b361ef870f0e260d041a1870905991c4e3758bba8e1f1b5c5e547098e1229845c584eb17111c265c4805317151c1e69f80071a811c066bc80051af51bd66c387a51b1117ae72785eb1c991bce3798ebf13623af2379ca690de63af44d98ebe8de7298c75e84071d7d1bbe774864d1dcd1bb678482bf1e150fc678880091e250f8e1e68bf307e21b5c1ae8bce879b0f8c37686eb07991bb636b8bcc8dd72ed45328bb709fa297a2f4cc6f0bd231c21c8ca6f0dd635b46b5839104e629c2375ca6b1ad61da46b641dd83ba299a374ca65141a1b8e2c686928daf2f140438bc68da70a1c15082848d9b1d344274243848e090c49446cb8d861b0426a46a98fde1aa235dc98d164e261a357c69914c91ab62c686988d531fd414342f785ee1fb453443b794e20d9c1db83a48d4b299450786948d3f3a741de8e9e840318d410081c9050d1a464978b1912611a3e4228a6c8d071a4453241b9837229f2100c631040218d2340c2f905e60a1233dccf719f21b5c532465b930e2c244c7445788ae29ca283ca6b093a0a1402285068cb329cc516890513f1195e47d88fd050517e62fc8a628c9b288453243f987de0fe453e46498df21bf452f8a6300720322323c13f03b90e1e3cc879f050502a61d983b50509029e05380a905010e161c38385050118ee3ff8807050d18ce536884b16322132314c49d0555188e4238a6c8c2f119c1b6845c8c0f3a744aa8e9e8c07224c44b82868beb193453f45f393361e3c4c344ed9192235453f405380a613b453545f199ee07dc67c45ef8cb6196453f450b9056142a2f6c78d050517ae4698a6e8bbf223c4448286805700ac52f45d390da29ba2e0c909120e0a0a169c2d314d516fe6548cbe8b7b1d0442640f781ee29822ddc84f14d916e64398aef10e116de2e585b58b0615e22d9c5a3127d16c676882b91da503e6530823101f116be07c8a608b5b0a1c3a4884e81e7298454e80f2858f17244c54087810e0b1c53045ab9bca37e22d4ce5b056a39722ccc9cd132115ae779856a8aef298411780f288b32b3c22c45758d76299a2b7c36d08a515b6535841905a515062a08efc8ad7150477d4569857a29fa2b3c8e314dd15963c887be8ac72514538456194d2093413287bc8abf17444c645518cce15e229bca390a6d151e74e83b71d3d15163f08ae90fbd150e4458a7e8a833bdc15e8ef88a7f1e34414873d0e7514f62088a708a771a0433f82828a73135c4fc45378b4e1ac2292c8250a4914d633e867b050514ce3ae82828a6317444c6452f8f0e1432295ca6f119a21c2294c5c91321149641182828a471f9c3f48a7e86c30d84538452194c617dc58085f48a07140c533451f944a28ac53f451d8eba1f5a28dca6f10e22cb4435451999ee07b467c45118e9e282c495450f8ba21bc2125c24b14d9143640e88cd1159142e41482828a13268c2e489cd0f122622283ca6b05ae2b1c16945058f22262216bc2d714d5120e15e8482810f021c533853314dd140e33c84f88a03115453944ff85260a3c14044fd80fa145c53644bd852e12f227dca63099219042ff44f994ce28c435844f782820e8227aca730cde13be50789fa83cf299c09a81e689cb195c32c84c089c70a642c085cd0af1137e50489b514a1136e5078a110651135e486890f050513563f587e5050d133e1bb84cd88e61142262c8c7119e) (ReplayFast.packedGroup 6 0x37b470448919bda380a408cdc71bb9203e1c88db0900f366c6d847079b3636da37ac7070de9200e67e8d10900333f468b47f58dde339a3f3ccd119cd1f966688cec8bd317a465f44018802326a3f1cc8319351cee2008c948e3f320c64a470188fe204470d447f88fe203c702447f88fe201c6f7447f885a200c6ef442d879e1c7c6e443cf87221c046d9439187220f3c216847f1ac50e461c88d9c879f1cec1e788011a511cee39287f51a251c9637987e719fd1bce37787e519d11bbe37787e319a51bbe2f4873b198117a621d85e9195510ee200843b192d0c761458013093e0c72200c42908023212014c00f001a0a2402584ff00511b4e17c87f30ff60bcc36946ed8c9606bc39245518bae23d414c85a30b0a15422dbc299120619fc2db44f38e060afc45f89b5143a29421e4ca4b09e50b361668c0f07921bcc6134429859a10a43768c108b6316c4377482f905e1bba419c5b11065222e4178832910f3a6c75648819d323ab243ace9b1d5521ce74c8eaa90e339dc744486f9cee3a1a436ce390bd521ae7088e2690d3383c71348679c22389242ece0f1c49216e6f28dfa90b336f46e948539b7e374a427cdbf1ba921362408da686b734741ad484b9a3e0d6a424ccf51a11211e67a8d0a908b331c66e400b801632da41fc00b19690b3641f82cd17d520fe5f38bfe87e33c041f8447d9dfe0fc2217cf011e09109e77f8f0486830d0464f43cb86823272005c341001632821a1c3cb190d0d0641f842708fa10bc1a18341189d20fe1e58c8a90770f2c64443f19e060fc22a0cef50a811bbe77286ee90673b8c377476b9dc21daa418cedf0ed516c675d85b0905f3ae42d847099d6e1c22412ceb50e111bae75986ea8daf3ac437545eb9c961b5a24bce49092d16a672385a90bd639522d4c5a91cc52046700880f9bd6201e6ed88039b8a1c7e6d7870187223662240cd690901118e6b384628883359422046f59ac210b21c8c47f0dea1c046af83911add1c063808d7c8deb1bd46c5435b9a5e0d6a215cd2d0855108e69584228e0f349c1e7447f900211fc3838d250e3e34d2383c7071a85200668787f599f61f9e67287e5999e1f8e65e873b994e17a6649843b88023202214cc250791100637985e9087610a46238c23080117a62f48c728de73034376cbe717f50d8e5bd836289372de41b143f189360fc43768f0e87e30fc478b449b89361bcc3768f0c8de70fc478a45b18b623b3c3798ec48b6316c476c47098e123b343798ec28e1316c476b46eb8dd63b2c3798ec08dd716c476a46d78dae17ac72c46d78b52399a24bc4970bd6395a24bc5a91cc9124e24985eb1ca5124e2d48e608903120424983911aed124e3808d8489031bd46c9446388c612041c88d7489031c046c144638dea3642220c44108c60e446b944638e023602220c6f51b1d10b62168441072235c2220c7011afd10b637a8d8c86b70d6c216871f1a7910b63838d4a8857125c215871f1a7510ae3838d488847124c211871f1a71108e3838d46879f12041e7871f1a6d0f3e3838d4487970f2c2318343189610b21e5c5e918ed0f261e484410856108c62443c98bd231d21b1c3cf0dae1bac1e5836307921c222c9c59314c90df61be88f714e11b3648185850cde15e22b3ce3f1c7a159c71e834d1c7d159e45c8a6c86b3159c530835914d6237c53745f590f621dc2fa84c0823f0a640b6813b023d1aee00087970ebe1cea34dca6d11221b322fec6bb131a1084535436b85320dac092811e80eb0a2c04f808500e91646531899d0b2217f22dac2990b69093e000825706d2093a004c00914a914fe000853e8d3328b45388a31146613dc5334395872a298a2b0ca73141a24044fd44b7853212da267c4cf14e500f61268a6904ca00f42b0445b95e622b222aca650d362bac34c40f794e6116c55d845481e703cc07b45458a8a29aa04ec2a1013911462288a728e63116c53943a1874229c235cc6b914cd1ad635a8a668d2f1a5c53246958d2a299235bc6b714cd1ace3598a66800f001c39845ff8bfe298a194c32914d91f86000873a8fbf250453847dd929229c23edc94314e10af615e8a468f0b00143c247d9927e29c23ebc94714e11f563eb8a6a892b0afc24a40cb8196297a2a4c2a10a911f4e4268a6c8f9f21c453747c990d629ba3e3c87314dd1f164248a6c8f87000412747c1909629b23dfc2b511d91ef63e38a688f771f1453447b98fc229aa3dbc7d914d51ece3ed8a6a8f630a6408f4327864e29b2195c32b14d90cb61968a6c865f0cbc53647ab851601d2067c0cf14bd031e0638a5e8193032452f40cd819a297a154c2a914d11ea61448028854f0a9c534428d800a0a323cfc3a314e10eae1d58a7087530ea453843a7874e29c20c5c18b14c5018e0018062830f061c531418d831a298a2bcc2990af107860f08a6683c7078c53341df83be299a11dc007047507960f28a6685a30b4453542b1856229a2157c2af14d10aae1558a688bf717ec531478b8bfa298a2fbc5f714c51e0e3df8a688f030afc528477f8f8629a216cc2d914d50b3e1678a6a8efb21bc537477b90d229ba3bcc9ff14e51dde0048a548ec327e453946718d262992265c9fd14e512664fd8a7281e303c453040ef81de2982229c45314e50efe004849887730ee41df8a7c884b298c2e489a30bf5))) (q (q (ReplayFast.packedGroup 6 0x21be542886e892f0ec424b45eb876238ec2f54af3950a39ca576ca851ce92ba652f80ff0066033a573c13f0f61279e4f38a6e95cb05040f2417782ee05e41404ae18e3a332c66a4adf9326266453f46d18daa1b441434a91819a2a440654add8f8a2c543e04adb94c617fc57b85f895b337043698dc295a729a4017892095a329a41718035055d17f62fe898d1583271453844fd89fa299255fca730cf228c43b04a8191862a041414abb9d4e3aa43038e8d1d212ace74e896b1d3d2ac674e8e9f12c6259c2624aad938227a421d876f0b7d2aae16f82e114f92aa624e826d05b12a9e6d68a6b1b9e3744552c72f1b6a36546cf4aa39b9637343978d95100d285e3998e97142e221c4198825153f150454cc8310ad62a0a547c6b31616106a546c955078e29c2545c99b131d2a2637c8a649503282c41fc7451255002e4f4883f151232445438a8100152a261e5800a950f069c63e4a859cd20e0c73549e99886164c62247338e6629ac4e68ec893830d8c52f4567938227a453443b194be159c1d88a6895073c1c1f84a8186860d0253dc0a302ca295253cc16714ef10441f64a758ede31fa52ec41107410106020802b0f5125ae4b58969050d1cde5328a670d861cdc0e586b694b728bc4828a0294b330840828c1e946728cc3eb474b94d21d2c3de826512510f7e141858501ce2994141865707bd295e3a1892a848b097c12287c8884b298c32085c9084906f653488b5037925664ac8a6694ab012c0164a5391f2280a528c9cd0fa900b601687a8949f29a4143890f0e9609943de4a4d88260fb2486ca650d822432525ca650d82162c3574a49934614a2523ca63135e16342904a4584b2290a2bec28301ce16542be420b8ce2082c34b4a4384de1f0a520c25f048a174a51fc0310f5128ce12387d8944f117c22e47bb8f761ef2174c2e90509288e239845c9443298c31e8587072a2b8c2ff4009945600223bdc63d050d073e3bd89bd0f8e073c1434a179d4e3aa42a38e8b1d210be617c82a694233a447514a099be2381c70e42cd97f20b324efca0d14c9126e10b89df14c90d8e24d803b06c5281e6e58a019b3e36d24ffce9d12d63a7a0d3cca3034e32924bdc97b14d515f6173857c93fb29c41608ac70751262e73f8e908d4b299453681d10a2a1a922fdc98b0bf5278618085a713c127ee6518653194927e66668cd48c73299c2cd8639042215d24faca670b361ae410886388c0703fc53041d99c26180c70a41d183b207443e04009939200223a9c9a3130d07562dd81d50c4506f63a981b0837706ec0de8280813b020c04e47b394d61ecc58d84a893e3328c3258ca493db29c4746854710e63a54753897693d3356c3a88d5c93cf28b423d8a7092af255c53743b19c7a230471f43af87620eba4f2c4b3019115ee2bd857893c7169c4e2830113c3066431c49d78d7e275a3ddcae30f75167e53386c10b3d277e2c68a628d5b085c531821d0d5a29924eec5130505043627e80c68217308460f810b021a0a124edc5790505083610686ae93b32764530457d850615f42bc49d9845e03ba4ebc6c514fd274e7058e20938f01dc3d5420182a6053c0cd82009383356c1318d5c937b29ac53787570f8e097c3dc495792ae13043be49b794d6135414389b58eae1ee24abca6f15de149c4ab499f8bee06a43c54997932e268453f495f92be29aa212c42513172bd42fc497f938a0c024bece951d4d25ee3b389c30f710b5616a828492ef222c41285411062109c2b5847c875f0ebc53e496f8eba1d0c47d87e092db1b0c1434965934617244e289888b8f170c2e3828292c33354675495f92ba2c6c53584e1139a12a239cc739162a1dfa4aeca6b09c227343d9495b8a2a21424acc6c30a4e1ada4abca6f09820a1c3ab87c692a324ac1068932929f299c2cd86c10d71253611a82050d7125263a781b18f0606c43de45ad94da092c26085150b59251e1fb83e2928b29b43a78a1f0c45046e08d8a7c84930a1c132824912511fe633881d10d5d1fde3fc87f714fd098e3a9826314d9250e3a386ba928329a41fe80390551167e2cf86b8927f27243bb493b94c61c9c46e818a8bb7176c2eb8282922b058c140490b8faa1ecc12282008b9f173c2e58282870724545398383121629c249cc13d0f6124de2ee89cd130924861558ac5055d247e5368513143e245a48ec5cb0b69245e536874f1155243e49989310e96162c143424d92620934495490d8b161a52483c8f311ea0a0a47fc7430fc10dc6479837091ef25444a9828686fb0df41bb88ed941a126203ec07d14bd23ae2e8899d13210dc63a286ba86df0dbc1b848e984aa1f0a473c1c303820a02472c257050204941ba81c111c704ec3d848e187020dfc14048df830e2ac40c448dd833e068c14248d994d2098420182a891af0dd446ac46708b908ae115821702b2084a2f0c5d10bc1234e5398a0b11f21262465ca630e4e0aac0c4804f02420a12462c02f02e61ea2460c351118229b2461c90112060a0a45fc901117b1d743f0434d917a22e41a68a6c917b22f453448af917222d45348a5f07fa00e41554241847e09043ec48ab94da22d431144df8b8a1be437842bf91760afc38184de9153297c0678a9b0191229e09f83a08dd73a8437548a59cf63a4a451ce7b1d1d124e7378e430925225e70c8e2c9127) (ReplayFast.packedGroup 6 0x10445388a6f145a1f1c120833d02862c0c08e84d08a571f841768a6e823b1ec45938a630dfe17142c7809314ca19ac08e438b8ec61f82176c8bf0ec614f4535411d850a2cfc53780eb02220b0440e8b46822728345014047808e013424884850916110c21c844902260f9408e41858ab602c41e8411d823a29944478a63030a01cc53186f90cd629bc40e82990b8a2c8426f85530ab615642ab8a670e36297c53082ed05061d1c0ee82850966021c00183d114d228842ef87cf0a560d641c58a6a911f2cfc3d8475b92020fba1c6c7630719163e58086f10cf2078653381e5153a07821c5c04507250e260288a6085db03ac58783a1141a14920c2ca650cd606143d88a6f103a2d2208ec11314de1e94532811d11e21ec20c1c55b01622a4208ec66b0ab20a642ab82830ab620740398b270162283446183d10a4a29a453883a104e61cea089c18305da29943358a630f2229bc40e82991672156c2a985590aae02c452f8a6105060b9c5488ae9069a087c4568113023a2d0c1f742ed8306298c176818314c6058c534826111f2098c5618a6f103a0e243358a648713299450688f114a61ec45168593164e0ea44968003006e1d6c4b58b130ff10bb652f823d94d20d2c4a04183914e060c37c8a64830729942e886f10e36156414c855714be29bc176808916422c040ee8087050629bc40e858d141a230c2928a7107420ea413980eb01320a1400183890f1a227c11e851b111e25ac0c1892c8713230c39d87e114d2098c01a838885db0a6440e82e711e21ec45a4858f133a283429283a1075203ac1c582851262000c17648a78cd629923a3c7630eca229c53844db84c61d1419443ef8f1a23fa1e8ca5f006a0d2c066438d8eca0e821c4c34b05510bb63fc896a830729a401a811786962c22089c359119a29ac02282d302260bb453e409b938a01f63c88a48808f01342488485091610c422184390892111c1eb83d507a22d143d8818314c60a64537881d1692156c2a985590aae298408b82990f6220745a48a651696155c2ac82830aa6298452f858f00fa0424142804701362cf203ec07d1366230c5068a811256295c3a38388822f299433582831186283408b852514d20ea408e83ee822f20743c6873b022e04745a1438994d20d2c194407d903a0fd41c6838914d20ea43c68a2d09ae280c26d834d137e14bc53582d3163601f25a5c66b14c92d2604a8a65075219ac5a3ca0d16452d1659f8a649637011458d41178f1a1cec5a28117168629ba5a2c7430f1a29f45378113117e1d9403e4b438ec61d941d543ef94be0fbc1fc834b16060ccc06680350509295e14188c314ad2d063c687e0967f23c4537418582622c845334183967e29940c188f114dd060e3d88183030a2cf259fca65164e1ec44788a6e964f29943358b26967b156c05880ce91e301cc0a18a0d0cd6207458c8a0311e229c42ea813f09f2299c2968559118501361ec804c9677156c0588b1e963703ac1424b0d961a2992185c7590ba5049e2e2878a80fb29ac16282d9152e154c530404d80fa110c21c844916362cec18584430892049c5448a6302c6299452f80331626013458f80a4824f0a6458d807d167a058c37485590aae15540934b3d963601f43748a6296772cec58d8b3914c92cee5318a890dd12ce60b18b27141a2ce459d8a03103a29ba59dc163163229ba59cc7b102860a644f7890111e229c42ea8ae70836299c537852d0ab20a0a58cca31145a2c62593c12100e60a1453780eb0222283440e82c1164723c4301ca2d140502c62a9860314bd026e058809b03ca2c8638884de824f299403e829914c6049c50688c3140629bc2928a31163329c45738a66824f29940938b18963f297c37c86fd14c600cc0644b1b8cd6299258cca0d0ce12c562c9818c96271be437e818a961f03ac08888f107552c3633586e8873304cc0b187b0825704ac1da839880cb0e4c03280ee8aab156428540a5814a15545304525945a14945014b0b9b5629ac6e58dcd0d62365c403425f8f7a06c412f8286836f29cc4f38a6f103a132a035c0c700d603220d7cca3194a06bc0db8284961329a413083f5055102460c4809103152c16534825b05612c0e080810314f91da6531858d133a17da2b7ca7308ce15ba29cca73145e14e21a8c34b06a222b43c38a6884e71da41398a6a88530b342148a5918112c0638d871103c92a1653482a715960aba4dfc34d06b222b24bbc2a3050d1cee46188fe8e6729ac4df87e90f6517a63998e97110e2aec4bb436393d2324452f836317f21cec2df8a750bd127b639989ec90db1ccc4bb482f8e6620ba1d8c3b110d9124e54283b109251bae39986ea8daf1ccc36b45a9876216a241dc9e910751bd62b386f4872327a42b389c1072236da220c56708811c964f489c10e4a345a231c56708c521362b3884c879727a41e5434393d20d0a200c9c113d210021a0c9e906810f3e4f4856713820f3a407c9c113d2159c40747f593d227043fa46f393d22704379447f9382159c4f4847e885b27044f48567085a377257fc9c113d21cea57ec9c113d21c946884af593d227042f4443b93d2270421d442993d2270421442cd93d2270416646ef93d227043778cec908b002c422488b8e66222a2d8c7330b6120ce39988328e131ccc38448258e662092438ca8510e1)) (q (ReplayFast.packedGroup 6 0xe7453841b788e606da1ccc1210731087610b821d09361e2a4a1c0a114a90da61b48a44918b1e3c4b748bf91e6250a411c823117d1c4e14b88c4879b0f34534431d94e211cc389400d801a0c7259cc29b16bd2b760248b388c070dfc301475b90521d6a281c37b0a05248656e8a6c8013236c00447398e7229a21d1ca7101d2043c1d145cb8cce16042e5857890272484534437190260dc23f1c83b0fc512be2578a66951f2a3c5334b738f461e8414143df87be29925b8ca0f09952dbe51884ca96db0de41bd828096d719ac24c40ab81561eaa5b4ca73070a114a5b3c3850f8521463a78a1f10a12d962c086708b7316e45374b63916a2d5c5344b618e9e29a25afc37914852d7671a849689eb29cc48984f496b7101424a4b598506039c2d0866116a12d5e52f802f01992d564708a429217139c4854b538b422d425a5c80d16952d462c28578969f051c4058763159912be11684ae943b28743c04b4d8eb2278c1434b4b85ce235a2bdc5950af5288e0df8a2291af283c46ac6650e8d0dce46a88d706e60a025a4c0ab015a0a02052c0a514bd2d1e32b865a968b0ec44374b3f8f2229a259cc0a102b600b2593c60714e12c6e17a8ae914f92c6621d8af50b7e069c64845af87fa2aac292433f867e29bc3958a6c81eb298407a8a970b5d2a0e47789c311d5229673c88a51d5220cc2a08a830ad620c43848ea31d4a181c74688a2961f3874580caf31c6216a24b1c08314cd1dee4b18e9e8aef298402885768c8319043bd4af78cee19d41414225844a0a1a19fce13067e3852085c021003e042c52f4abb9cf239fc74b888711161504541856b10622aec4124a1994321e02574cdc105de370a566c6570e8a1f8217acdc31b820bac17a889794d61ac453442f79b822b346e142ef85ee0bbc5354493912e124a54cc5c50e221bc250bce811d2e285c4438e79111622942a08ea915312a864108a6e9533209454c4a9d8f420b0a2f6c7930bd92a462ac85570b8126d653588cd13691b2653385270d922a0635b8afb0d69295e53883b5027227f21cec9c3073929260b081650501277e5488a5e935716344ce892a82130424142495594ce3384396893999d63402214ca5f17f210a238ec8b514d117c617387a10fc114662f8851914f90276259809c8dff0e8407683a88cfb162449546319376272c2ae45378a6e299a27cca670a5a19f427c46299036207c141460385f609541478a428aab05e40068297005e029a1dcc02f0551030e0808103077212ca060c0c101861c9c259453d9a0e1c746708cea814f0a0405387a88a73199429c436199ee1b4467c418b94c6085c0c5427384e60d82292ca69055a2b0c155441589ae180a120ca6907ea0132059c8a90127027c050828081130d1c53e4047808e2074537404791f2111c2248439088610c40238a5f12720904044809313be19e45018a3114dd024e2c9807313be0a642a985590aae18a4530828303c21bfc0498a6b093a14f405987e112ea24aa091caed1d0502ce148839707ea18c409140898482111c218804714be24e44ef8299090a122c21c8449088615542a985590aae18a453088c305061bfc044866b14c9022653582910532280c2928a71082229bc58c8a31011210540f080b313f914962928a6e8dfb0d3402641638df21bf45318163023524e653482408b1f1bec4d587808483297c02382990862110c21c8449088e15542ac85570c520a0c3c6858f116a16f4120855705321564480828284831bfc3f08a6b048229ba2c7c55705321564141878d088e10e42218431008e18a42aa8939089222b448086ff0fc229ac29e8a6f0b1e050c039808910c621945388ae70baa106a49cc66b14c923c609f89fc914f29c420983a0913f29c420983a8911f0f144aa8a708ecb15642ab82828a0f13f445540f181de2a84078450382da24e2196c34d116a0cb2059ca6b020e0264094849d09660a142838045006a0d540598062848314f43b187550eca050c039808914e2090458c8ae7082217545338b430a0619e408385270d720a1400182870d8229923a8c6790e8f28c4501441594d2299c09f8ae703c227f41d083d7013203b424e8415050914f6537838d0ec614f237fc7970fc21d7453746298ab20a642ab828314be098c3a285bc84c7098c3a88a688b7b29b41978a9b0655163e3b18a6e8adb01442b6455b808a03ca27ec4fd14bd046e53183fd023514ae4b580030509136e3358a0f1405105601a82ac871f24b457b8932824729a41c7839702461274158411b80720622026ca69052218a2023c04714da15642ab804d09ae105453240b38166046a20ac2990cd6283c2928a6e809b013402384430872112453885590532155c1418a6d102a230c505841500e6022409f8a670cf2280c58c8a6e882b29b43a2881514de21fc1c6811d11361f82026c047009a29ba205ca0f0ce10cf653688b50b79010e021828485db000c143424194e204cc3d8823f812a0b0208eca6d0e8a282c2dd404d8ab2155c536887f05320a0c5368a65141e29b440a88c30e8a16ec44d82ed0fc1011e14c8491090a122c218844308721124223804d008e10541ee85550ab6154c2ac855714be2984141811d0ab20a642ab82830aaa1e343a1873b05da29ba08eca69030a0d2c08e84db14d10476461852b0f2e08fc44f8a6b0816) (ReplayFast.packedGroup 6 0x2fee5ec8de092db2f54662495397aa330a398cbd91bc500fe01f87a88b3b29cc3988ab908a5082e105824a8ac729c42ce89530ac510b6360896c806300c40144125824a1ec21e7cbd517b22ee41e7881117ba10b254fcbdb10662a7a5fbc9f5054225aa5fac99d0ba2261a5f9ca73102a234a5f8c58510e12fbe3f388019002108a5f4ca6300722fa25f6ca73141a2daa5f5cac9054d0626039818897d3298c09284030311013e038804f02112f9e264828697cb1d3c5d8413382662f8e09087b097c329a420182a697bf29cc40a8b7097bb36ac17b8dac97b729bc5ed8a711dde28ec7784bdb9dde11ec7784bd99bae2a846ec453d99e214f249ec14308f624f44fe456d8ada29aa106c23504192f5e36381f514cd238e09288e297ab32e40d28cba95c3299c6718cef15c12f4e4608a6897a33a4470e89c0979f00dc1718524979b00dc0264bcb82463a523cec7970f3a0a0a5e4c15f02a623da5e3c4c30b750ee61a583b8858f268c163476d8bba1db248ac16912292f1640186f4848329a4142803504812f0e13082b0978333dc0f88cf8927307d46658cf919aa24e25dfca5f00f60d2c4ef4bbd845a059c10b80a30922084a3e4cbb914c2302c52c843a8ba729bc2e98b2b0f912eee14186290fc110a62148bb997c602925dbccd719d62e525dac80914dd2ece3828db89683119c1b6856f15721cc23cac81b16811e3e3c7879505052ca6333866905051a3e536868f16521f125d8ca6d116a16ea369ca6b0da6151258ec5e50af1158e2b18b1d0fad2ebe52f80ff17492eb60278ba48d0337043408dc293d3108c6808d1493832c0473f47018b4e252a037c32900de0cba2d4c13f06d5159e51e85a913d2159c4e087011c65108e51e84228deb28f437a442b947a10aa425ca3d10950d6e51e835a879f28f41e7480f947a203a216ca3d0859279652f809113c926c65368a0f0c45101e4d8840714d12eae4e680e713212ea61b783f507d92e9e2328494974b297c01988a8974716843664747903a1d1a5d0c47b14de207450144ef94e620542774b9f94c201444ec476194e620743b04b9d91fa2d425cdc72b1bfd27e6682853d0e5a27e24fac88f151a0a12368c6d114c918e6533863915de27d2485c79d12152e66533871115ee0a0c2d085748cbb328c32e8ca4972f37043fd8dc2972b340c66587e68f9f39e473f452b951a14aa112c99f044a1e2a0e5ca6f10fa072c3e748378f3a139c3ea4835906e20d44954b9394e21f6459787de972322d43c388ac971f197c59040af9b82370c05782e8971b282c5914ae38cfe1d922ffc5ff15c61e2a25bc4b70b6a15e25c5ce9d078a3a7a339ca650a2619cc3384b89869a22d44a047858c7e190c262424389820a1c4b5874d04861e12295c88f0a552e0e538885708222a5e04783aa94bb14ec591485794ba29c22daca7102862972071c9030b69037e071800101be02e417d8a6d14de1e6c52f850d116a0d343b28913139a24dc4a088eb14c517f604180f481c729bc0718a2d120a208417d8a6d09b62992071c0e314c2154a11fca71027208fa21ec791116a116a16cca6b05b22a5c16240e394ca215c00080e301be036c05c844f087a2e0c5358a5f0bfa1d9242bc79105f629b45378821116a22b40718447087a113c25880010eca244c52288570e9e16ea5c3c6f70e1a1bc24cac99513762642337c66f0ce60a0a2feca650cd6177453889130bfa244c2ee8a6900722e1c0a186cc8bfb298c2718143074210444ce85fc970f29a45388a6705820e840f084110bfa02640948407055a0aa416f849d06a607ac39a4b8394de20845188b8314ca1994529463b9b8218ec6e14b8594d6107c02882ce840308044af4b8385f629b45078a6481130d4c0444b818b4a15e252dc66514b52df65be8a7096ff1e6c28643d388420f4c4c64b7d883e13da203c407133a298a51ecd23044634821a0ca3d06822adc64c4341868232c255bcca3194a2adc6484b7b94ca28343384b799186276a2b9c58d0e9e24a4597892a8ae315c42b9828684d709ac3e14b7794c61be43b444f794e211cc27b4b758f2223bc4e2899b1321250e0b4894296c7297c1a5803901892c5e049800c8cdb24b458b8930834b19b453241a1834a068453e4b5f98fe1f8c5318cad195e069c648871e96b329b445c87c095e728bc3328a0d14a514e6000814b06ba06ec539853914cd220e70e8e1f0e5637fc448463d939a14a22a1c8830a8513ae531863d0b121e2a029c4eb00a62982139c27314dd209e4138a6e95db29bc26082870eb21f1a416c82d12552af6751870890931e843d18534908f21244238cf719f233bc6718abd19c121c6506892a90df1e8c4c3454f94ca28343fc427d925609f4497454b8a96153c17343b1876221c22f5c5eb10e111062f5886e8847108c22043cb879632c251ec341196521c6576887093ab2bb474244818b523864719446388c6159c2408da89367118c6d2470588c6368a2d4c5a915e5125e71b8496884310844e28a7088f729bc51e847b14cd108621089d514d5088e382822314bd1c16531870514c909265328a630b1a26cc3fc878b0d5e0724108824896ab195c5ac4b4f802a2d52566c14b15990276010809c94ab297c07f809301991cee0a5873a948b205426d496f869a2d8a46bc14b169d126e40688d6873b)))) (q (q (ReplayFast.packedGroup 6 0x85c0ac8c7299370b3438f4c8b9b9e25b262bcdfd11212c760a186cc8ceb299c2398b0309660f0409c81ef058211340f0459791fa19d42bf859716392e5e62a898f172e201c1b08bc495c739e44514763971a2b8c3c687630b8530ce2a88c329747155c3b285db174530de4668b9080c701140314c3386e21d92616ce0d1c4106ce65181b319492ec60e18b0a927f28dc49f4b95916a2ec43e9caeb0fa506b60d6823a870f17941c382c29617299c11884ba9273338c5338b0b12722e52602cc5719452f3e74e852b1d3d2ef65188a529773180c2528280962f12d4311464b9946192c652485b93aa2ab474a85471d4e221c61b484990921d1a426c863119e2ee2425c013002a2c5a2f8c147029617c22aac011001e1552231c84b08c50d6e1ad84628a83212c426442f8a8210ba213c541084d1cc6398885a969f1cc46fb496d8e6237d21e5c3cb12d90d061a0896c8857346c2154953995e254a5a0c0a31935297640e8a5c9217242c5354539828e14e22bec66f0af92b366198a6c9017202c60248e3979e29a21dcc3b914d120de0df8bbc87132d0453942d3919a29ac1ac88d107120b4a39dc83714d519860a38acc8bb300445a741838306297a04ec01f0139170e0a3873a86eb0dd447145a591ea30b22bdc6610bb100a6050802887a7170c2bd4399880e0f4a1bdc37b07310eb633a88f50b4a24720b2c053075900c60b280308deb322c37a4c2b94c22c0c6158a7c8cef299c33b852d0e2214da2adca6101fe156a64dc2170ee9325e0428280992b1c6c1c9426984d21f0a17cc4b3072500de01b82f89927056c0ab828095fb2bf437a4c7591ae0b0a5fecbfd18c530366868c3c97f7299c51c871117f507960ee806703c928d651a8c0c98133404400497b98ea2eda392cdfd1c0d108e39284228cf723344bd430b99ee33e433d8c08859728e421684c1061503be16482cb01dd2ee65dc8a6692fb3a2c5388e790c0e25f2647c5bf0fc932363f38c410b7d18ce45c834b0c65322e6658afc991322d43c888ac990f21fc4904c858f42235a5fdc5a7151d1e3e3c78b3096bf2d7c4a9498f9b9a2fea3c7c99b0bca179c3c7898e9903297c01c86491901320e38d86f09903032410b86f098f7164c34a4be987060d9c5b5477594921dd20b0ca63042e05845f44c79966231de2ab8b7298eb31bc6804a09850206ec57345e99c4236d45ae8dcb0bd628242f449398b7e001449c81ae815b1e8c3d08b54806302b401848c9916223244564c73845e084a638c0ff0346018a637c72d19c531b64cd88ef1319200e40186f498d700dc5f04c0199ee33e40f88c0091c7055c4714a0997f628245804b0b99c634045ca8b0b06c131a63cd8b3098cf275474a48039892200a632cc410de530b63308c2c98c7365c5348a6b1b5a1cbc60c49f193e22b6258ccdc11b862e5c58c4b0b93f616fa17bcbfb05ee2c2a630cdb518a9263e32b898e98bf34642154c5d9d3a27d474f4c5b8586195c4c6410980aa042262cccad12a52cc64c48b3113092c1616e8b0498af1bb46524c559b962fea0c5c0390315314e38f85be98a30d644564c4f916a116a626c03b00721e0a146c2dd0519312e2df8cd68fb309cc3ec4c498b7e1f9a3b5c6d70ad71dac2b54c4795be2632622cda11b69310e6e58bfb1be12a8e5518bfa9883328c65281af0542192a61fca0b140530f668a8422987716fc66b8cea987329a401b82e3055930de4128a9e986b101c4c64a95952a29a2545c8ef151522f645e8bfa952b0ac454a82ae92fb21cc091897d10d930ce3a78a0b03a92fde74e8bf71d3d30c653587fb12b930be53587f3136930b62d28b50809301240508712985708a41c948e38382238a52dca0f14b530a60008764805300bc0144c27919a1e6c4564c2598322242611c4b301e930762d185ca90231d3c4cd8a1f1255203e40783cf1022306e3978d9489b7241451684da9833201c40846638cc2198c1414c1794be29a438784d1021e12ca078c0f114c12dae5398a0f16d530563c88990982712cc07946e394ca287c3714c1199ee2f5c67c4c0f8b46138a606c7190eed2a6633c8a988af316842bc44eb94c617244ce84ea98131b3c53f4c0791de23aa5fecd0d1789281e6488bfc917b36b45358a691b2e1cbc50345d98bb216845ce4387870e22f25fecaff17f922f63a288fb117930163a288bc98071c2454f4c0197ae0a125ffc99b0f1226425c6c80d17192ff62df8a7515752a8e6d68a6b1b4236d45514abd9d4e3a4455e8a9e826304c45f14bdb8e8a188a325c64b0ca60a1a5ecccf71a0100fe09a81e4805700ac01f4bd5901e20425dcc8c710ca275c35a4b198fe60a1a3f8c6c30d82275c3f88286906320c42b549ed882e2aaa3e7c75d0a8917a65ed89d50bd227b43e74abb97aa2ee458c4a1797b6285a452cbdb1149159e5ec8bd51772159a556cbdb15750d8e5dc8bd506c528f65ea8bb9155921b65ed886c90232f64408439197aa2ee451e83908e4b2ee45ea872490b72f6442d45ab97b216aa200cbb90801203e5dc8bd5101d1fd65dc8bd50fe91bce5dc8bd50de511fe5ec8bd5177228f423f4aff97722bfa57ecbb917aa2bf257acbb917aa2bd221dcbb908750b365dc82cc8b7f2f542df46ef97aa2ee4377484597aa2112005cbd50016331c66f454197b615022b5cbdb0ad5) (q (ReplayFast.packedGroup 6 0xfe2e8805f14ca1be41318279007e095c12e8a5f02da08dc0d2865f0aa62984024858d14ce29841188a65072e287c08f82810126079c042868301ea13f4259894f026a10dc0ee423794de20242488a650df20294378855915e21c6c5308557009208dc169858903ce249c22a4237892229945c78a6682db29942c68a6500be29bc13c803f046e0b6c33486670cbe069412e825704c21be413184190aa62984028804904620be4530823100a21244532815d02da05cc04981e7010a287c07a80f10d0612cc1ac84fd026a0b2c4a742f996e60be40428d0714e2235c3b242f984ae0a04472813b05f11626140829916e625c41418bbb071615a61398b7c88a72a7c272870885f31e2c175c64503390b6e2488a650df202943788af105a6163453080490e36097412b845503ce05cc47286110f15079e5308085038603d425981f103cd0b4e5c78a64846f017c2488a65171e299a01fca69134629bc02f880914d2154c5308051186e299452f88b5090a122c1318419007e017c5328491171d00fe5338231046e069433386690bda0be43de856d014a0bac16d846d03de00fa11bc80914d2154c5308c3714ca13cc52f88b5090a124424586f904c602943788557046e16042f682f90f7a22b42b688c7119e2014175870d0ad108de53286f909221bc40528a6909e6297c242848b04c6106422a8237101229a42a988b50f221f843de8c5105a6231c46788050ad20baa13cc263133a29942c68a1f125623f447d876484ef23ec3b2405f94be267453286f914de106413b85d104f22b141f6817104ae05cc14584530aa62984028894700b2017402f82611012098c2e98713046204d40788359059616045b98765171e12ec2c48a708ba70fb40b88a65171e299a165c2a300b2017c537880914ca267c16584c109760774538847715da145450f868e8597267c1654453933a09dc13c85d114ca1be42a9858d04ae106456283ed02da2984049817102e609845378809128e2994131899f0596299c6648713010a070c15184530f551626548838a89cb29c474685471421114e26084fd0f890b2e537880914ca197c65984550de205ac43c86a10d46174c3be82cb04e61d5c1ac8b8514e109e62e88a6f04ee29a44d188b5128e29941318791037a1ef452f858d1012154c53284f30f2210644d186f904c61e2c13c8453060a2e5443d84e5098a1f82229ca6100a222d44048a6504c622b4052835905a61ffc6598a671992304c4ad8976879b199c5b2427f8b5a13043e9427794de299437c82630832267450f858d125224ac59785d1079a34042c4899f0982202411c81a513ee197c2298a670f8a0c7428a896a847329bc404878b04ee267c5328a1f0ff21abc112896b04fe08e4123831d14ce16e446784c5098628721e6ca650df229bc4048263133a29942c68a1f125626b453488b514ca287c4ce858d125606943718513079926b653488b504c623e41e68453123d05ce0b989ac8f771eec53447e1916a1e4445642ef94ce08c468342eb94c2014417782eb18551ad62ac85570eca03445b987e08bf31c2c37843ad875a155c2f68d0a8bdf17bc2fc46b38d661ad45888a668ef71dec74e4d0b90120eb463943cd879a195a541c79b150532f665e879c9a132f14631445386420c142294d0794ce11cc0a081dc95cb299c2398ae49a030ff41f14ba98fc61dbc62c42f9916a17b462842db94c20b6c17c471394c208c402887130522106412e8ba90966021407a4c1394c2304c16dc0e501f60b6a2feca6101fa17f267eccfd14e133fe07280fb05a133f609b83b513f933ee33c88c317b116260aa816b0b1208944944ba984ae2ea44d6c16d05011e064d6878099eb23e43a84cf38cd61be45784cb1901a29ba59bcccb19aa32c453244cb89962cdc24c4af195e21bc2676cd01085533a6373898499cf0b0c63447c994be2fe43e44ce59b9e1cc248ccbc50e5a29923faca650fea24625b0c6b11b2d24663968bc48317062c531478396c21e0a3ebc9190f0507365338a710b4e278420d86b9039a1f5a3f8c0ad16611fbe3f787f099bf29842a94cdd8e22088c3784a3792b20a1a519c0af054218ea4aaccd512a91dde5358dad0e5e318231ac4e10c6a1572390c8cf146e1c843bb47d78fae28cc4a68286885f1bec37843f1885e0fc24aec79113110726535895d09c20722669c35d193933460d2866b08a1333e0e085a899931934507859c998f299c388865f0b3531be4008c6f0845194621584628c6b194431a4cc583aa097c2dd4cc39c3a125a64ec0a3193933064d98db8997f000c260494f838601d2360c221174d166e533859b0d82253a4adc87d12b526de53584d5136e13843d94cbd85160e124edc5db13b515d657785748c6f241c1f782828393072431b4cbb80961ea265cc585125532de1ae8217042532d62ac8a5c9967197c216845499631f944bd490d9496243411184fd01890c062ed830105051fee53584e10ff61eca405c5590aae230c4058282995f07042674cad8386133a180c4e70e220c02655c091050931ce2ac85570eca241c3a2838a88fb197c216869c884f109c23e4b938eb22e4a5a4cb4918e52f665058746927324e45ec4ca993be2304626494f8aea2bbc4a74c1f92aa30f22b8cc210ae2307a653cad508a53286018860306b9327e47d880a993b) (ReplayFast.packedGroup 6 0x297c53484bd1712309a2d1c5a313b519f62ac8cfa841b1fe41068286816f02dc53945ef84461be45b18a628bc72f5c04e457795920b422b2ca690e9e29a44cd85648a972cd44c3451b94be0d2c03544f38bc60cae4e2898c80d333545708cf113f1018603080690655139653588cd0f361d9c3ea44cb94c6297c534803900d624ea23ec4291076326462c8cd70dde25ec53244779d4e209454f447594c617145104453933a261a1dec58513b90eb63798c6e872f2cdc215439399c62bf219aca611816296457f431d94da205c48f42f986ee229a0d7c1af0ede298a174ca73145a1d8208bc11714d10ade5328a0d0d290a8645687970ec909967468e811d222294754845284733a3442d8a7083cf22dc50c40f987fa29e2079c4e515c63a92078c91507fa0fb201fc03f052229a4532806507060ef41b68377072e29c2032c06514de20240784065807e0a445328a5f0f4a106453880f9102a19ac50780a50aa614445308359047201440328a6f007e0a6c07c80a514be205428883590aa603cc53385590aae33ea032cbdf08f633f4032823114ce0b4c53740f994e60a84532803f05360a4453488b50f4a09940528a5f0a220d6422d80f314ce197c530805114e213cc20c8a6f186e231c46782b705d2079c3708b9f0aee021c17c80f883cf00fc14d829114d222d43d28a7304ca029452f851106b2116c07981e685f311d467e42e993ae1ff419a42b78cbe1be453488b50f761d043a487650b0232cc22a84c913ae26a439c42a194ca00fc14d829114d222d43d28265014a297c288835908b603cc533865f14c2014453886f90832163450f874f135e13bc494874b0f7611f43e58515050e29bc151820501f232542f74265901229ba11cca7106b2154c53080510ab2155c53488b505b6282c3a789af118613bc3b2838f0cfa1eec3ad8265050e1f2c13982a105a20ba409b8a8d074d03c601f851106b2154c530805114be0a4453487a5075a31cc533829904621dc439480f081f303f425982e904da0b42079ca7114c2014420c814101e6156c118831d08e61bfc07e80f10d460a1205bc4730a0100fe11c8a7314ca00fc1c18b6b101a29ba01fc23914e6299401f8cb105f101965308a7100ca0e4c07f84b300cf02a413683aa807f297c0528a71047229cc532866b0df2019c01f8419056e02945388a650df208e453980670832132c533814114de203405b89e70d3233f437f889f04e603e411c8a7314ca29bc406854b16d503e65308051046212cc2fe80f301f202a43478359010e000c28d84c1134617141ca42b794d20fd42e8870f05ba154c5308bdf08f633f42598477056e1a6453744cb847229cc5328a0f09960b4c53746a3810a05cc35142f194e6282c17844cb847232c453942f19186126211cc23900ce0db4532865f0cce19a45338b7314de20242658764859f29841c982cf09650ba617882e88e27318c44844718cbe299c245847119a115b64048c36859f0b3c2b646a3812e023c0ce462d997e0a1223bca6100a215dc6418392859f03a416742398ba2299437c823909221bc42ac85570c42267432b8b9d16e618b44c842678aae247406882670ec908e62ac85570cae1064033836d133a29942c686f9128e267c50f87f904220a1c3a6893511ee08e2133c8b50bda0fbc4568c5104e61f4416741ab88ee29ba050c0a10f51019e4ce8a6500ce29cc33586f9161a287c2c688f9105a1262033c5d100ce26745328a1f07061634495874506ee29c42a8876480cf2674351855314c20144532858d0df2099c0d2865f0cd2299c118806714ce10644778a7109ee2b940a08d0704da1c4a033c78b00ce241c2ac406794ce08c4028841914e20c7427b8ae50282341c137826d00ce026458581aa8e27019c34741ab82e60a140d5819c84cf299437c86e30a26156432b423994ca287c3fc822504ce08e2351c99d14ca287c2c6892b0e8a1a8c33387648d47299450f858d12561d3c5348745049a1a4437c87f9044a340424886f10eca18842e546a18b56217234ec03516791a3e0ae868391ba0672308c943050117be11a85751299174e28986e28b131be42c6878a8b0f145434e45738a2a11f22b4c809142621ec5f245118f4a0a4438e88ac84bf29a43a78a0b0f06097c26388c30cf913be4a48a68837b21ec0de4397943e0e5a265c66111ae15a225cc26d0509084653285870f16084422a4437844a24c21deca730cd613ba1cbc9af0ae50dd65b98c0685f329cc3358a0f09950b6e4d7858312061442169ca730cf22dba165ca710282227a13cc231097100fe01f8a7314de20345328a730cd6234a11bc99d11f224aa0f4c3c3077a29f20dec877098213242f740b794e619ac5b8403f8b8a00fc537829114d222d43d28809115a2344530805106b210640de836d14ca297c05b86f9046e08c407887290ee205cc1ba81c1027607a408f423794ca299c32f8419007e29bc404829114d230dc45a87a5115a0d644688a6100a233fc46781bd06da098c3dd8a5f09e602940f389d90aee1b8404384b317f629c467e847708ea290419a41e9833a164c32285fe83cf29945c78a66837b29a445a8a650df2098c50f858d135e15cc3a58929125606f41c18cb314ce0c74537896b02db20244ad413583d22aaa01fca6504c600fc1c1836d143e26aa02fc66b1719))) (q (q (ReplayFast.packedGroup 6 0x29bc2a98a61002629b40198143103a19ac50682b914e201c4518818314ce04fc02a407194062404038866b057229c40a1881d0baa04fc2ac84f9005901c602a828b0ab21a8a019c0a508722b5c3358a6f002e122c242844914be2074012855314c2004c5368033122a015409282b914e227f450687b10b26011c03d80fd04c6277c1a2807114a500ce335828b03061564016401395ae0094537855314c2207452f82630cd6005c22384390892283c03b8a710822156405285570026155c2ac8449002e009452f8a6f0aa601dc5388a6104c6111c0198557014a283c40e8061011e04e44a784fd00f2188c455889914d2144403f408f8cfa299a019c055027e2d2c533401387520e84139808f00c200cc0528263103a15642ab808f00c2004c5078039041622d44ad81e9054a098c05482610a0e2952105c03907fa0184507881d0cd600b467d81830176078427e80990dfa188a019ca69116a256c0f480a9000600cc18d88ab04fe13f44a78cc6806700cc001801314aa2cec27e8079041507a63ad852b0e91023e02a82990be20a0a03fc49d115d01de33582b880e327bc518892d14ce07840f581e880ab1dc43084025804a29ac02a807714da01c452f407780aa0d340128a6b002e111c2188a5f00e20ca40378079008e1dc414089430aa62982038c81517122264288405580aa2074537406180fe271a02aca5f0aa629840128a6b00aa250c00b806105020a643b285570ab219ac01680710e8a2dcc2f888ad10c629ba038ca6d047a17b42e18a6f10c622b2030c0550aa6298452f8557014a15640128a6b0cd6111c21c8449141a00b40c184ad017629b44e384fd0c46245c3a28a690eca0ff42c280d30e1e1a5436d849d16f2050c353805f83c207c453340558aa6298452f80a5004a29ac22384490f4a0a444568a6914de017c537802514d60a742a98a610aae156400b844708620154140804700c2020c67d8a6680bf017c2ab85590cd60a643b285c310c600b202fc77110961eac53684fd141e245a02ac55314c2155c2ac866b095a00b650688c3140500960128a6d102a023c01687a5004a29b41f283db07aa111c21c8ad700aa0a644058a6e80ab1e942a98a61097a01541a6850d14dd015652f803914da283c40a827509fa01dc18c8917150a01540388285021e03a41d5805f14dd09d61458a5f129e299c537855919f5023e5348c3714dd01c604b808d18660ea2013c66b0df21ba2012c02d14be111c2188071005a0f941ed83d50f4a297c00b8447086210e456b808f004a009c13a881d14dd09d613a8c3714dd09d62a98a610512297c3358a6f119a155c1a8832909fa09d43ae85c284eb1d9415c86a301a6050c11186f90dfe2792047c08f103a29ba038ca69069609d403d8071066109d602384bd051601e4194855314c2253c5378a670ab233ea0c1c4ad109502d652f866b0b260254259864913be13f45bd408f811e29ba016ca5f016a00b411e40bb895a1eaa05aca6d14be2e245bf8a6e805b02d40168787028e052c46188ff0eba29ba016c787016a154c5308a5f0cd6005c223843114de15b446685590a1a155c1a880a50eca22ec4598329053213f403c8281122a250c01680530e66283446180d314061bdc28f408f888e10c42b688cd06a20ca4037808e816b2074537408f80f2011c1404017816a09d422384310b462b5c218844704ea299405a8017030629c40478a6f119a20743e1827304d62ce45368a5f047a0d443c3852f00de151445d88b30fd21fac2de86f71676147c14280bb0f8d16f60008ad70862111c13a8a65016a005c53788cd14da297c40e8351065213f43b2866b01a5168e2de8a5e81770a8c2ef408f830629c456b848b090a10e4218844704ea299405a80170cd600043d280bb07b60eac1d0808f0b460444537850d0aa602943b2834d14be2984194806f018613f41428b1f01a5168e2de8a5e8307060c53243198cd62c4c33886e91629060e33582b914dd005e00b801514d61dc45218a7103050ae6506867484b3173450141f38cd60a0c26b84150d1a168a0c1c0010aa21d9205aca6504ea29b4223843108722b5c0c18a6504ea29b412c8a0d016a098c335800108722b5c27e831914be01ec5378cb50ab2155c1418749118616140698729167627d20c1c1f304aa29a415c830900e2060c2ab41f394d602d40008a0d0cd615643b28557120616145378a5d10ae050c4ed409d813a07ac0f98a7c8d4719ac14188c30d1716144ed4675903a2c8a038c071014a277a0c1c30904b2283405a82630cd600042ac87650e92230c2c2818313ea1ca452e8a6e857329bc196852e84eb299447c86a30e3a095c2488a6f00be098c40a825514be19ac5058251016a000421c844915ae280c5ec8a2b144a09d437d86f70eae1a2c45c82b900be19ac5ec8a71090a122c2a98a610cea1924052427594ce19ac50588150ab2154c3b285570e9229842c285d713b624ac39486f1028609d438d870d03ba130c041874a8d17188c2dd868b106a09d449647578aba2f1a3a5c1d50a551d262ac87650aae230c2c2892c8e7329c420883aa8e530b040a189da8e3b29bc53486a3016a10e456b856d14d61c7440a87628e3b215c00087650286175c3b286cd14c91a8e53786a3102a136c53246a394de205400b8015088e29c459c8a6b186e) (ReplayFast.packedGroup 6 0x9ae2c68a0d1261099e53483f51785093e137824e84cb29c4470825f84da2df212cc5d10ea5082e706886b168a21cc44583f1106220940f9cea71d2a048c5ae81f18e4a388a0e5c5d314c906ae4cd865a823b31643b78b5e81db32445318c7d0ede314a05aca97074101fe204840f160500ce20983770ab21d942ab811d0066154c5308765023a06ac209837702ba004c2ac850b0aae230c52f80a500fe104c1bb838d14dd01fe3ad8a69069600e41fe8a65149a2dcc335802d052229ac537869900fe03b405a802503e60632019ca6d03961d141bb815d0026142c1fe8a4d16e61984148827314d600cc17c41cb94d21d6c1c68a6e83572834532411d8ab2142c2ab88c3035603145324111941a2992075c885111a29fa05eca7108e623c205dc8ef0655023e53482e318d501de74689d51d2a0992033c7430715004e0098a610aa5004e009866b14c9011e3958de8804f29c40338284802703ac0098a6314ca155c2ac86f914de171403b8447086228342c68027118602f427e804709f6288419685ac808f02ec248801314c617142a98a5f14ca2e3c53385570ab2230c2c680bd14de0ae453586f9014a07dc38d85fd008e111c01384fd129e1dc45368a7100ee00b4512843908922b5c53483e9133a00a40f3878b05021e1404740eb817612440098a630aa6297c5328b8f14ce29ac05281f70e3617f402385570ab229bc03b844701d628342c6802711860ae405e84fd14e229b44a7826f10fe0a045f28a6907d200a2075cad7087202ec5378a6501d612440098a630b8a154c5358a5f014a07dc38d8b8f14ce17f402385570ab201dc223858d004e230c15c84fd017a12dc5c1894f14da1d94259887f000204744b7828081d729ac075811105721ce205dc20b14ca004c5318a6d0aae1564461858d0175023e2ab85591186299c00087650a7616dc2c183d3028607840f88a0b14be0294001803501fe1304047834d0c6616ec131874d0f860a1c13981ca811f033427e808e83e309641428a6503e21be422a425984a209aa105ca6f0922004c53185570ab2171403b8a6503ee1c3438c82e70f36273452288c9132228944cb41f78cd6137a0f9c9cd11d507b645186ea83d3297c01a80ff0191077623e8c3c83b70b9c4d1863c830729b453488b5141626bc5f28acd04bd039653788cd0b71034e1118c16811f0004532866b0df21d942c0808e80cb01945c88a6a8183233428e40bd8026298c2e884910026298c05d8a6119e6299205dc0bb002612445328a6914c626bc2e2866b0df2137c506855909f61e2c2ab860516f21d0c3ad8935048e083205dc01314c610e4224849101a627ac4f981130182299405e801314c6034c4f589f3022611240608a650872011c0728a6703c202ec0ed813914e20ae453740bb8026298c52f80d313d627cc0898449086203045328439030603940f081430b9612f401386f90ab20d2c22383290ce60a0c00080bb050229ac025802907ae0f7413383b8822713f454486708183112452f80d3030627cc4f5834b0026298c223843109162b5c53286f90d5e2f5c363804714ce12f40f881f703da076c19881130f8603ac060411394be0d2c04982810226013c5ab41db94be095412d8093050a12cc1e84113897a297c1a5809305022d5c017810309660fe412d82b281cb28c453740d380ee2994062c66b022503060c28284817b1be454c89630df219ac54c84df0e36078a05dc79710821434537408f8816299203fc747145a0b2c5334077903a29ba009c01314c901c6142849d04da0b6200dca6907fa006400d8bcc8027004c537405f94be024402f406d8b1a21c202fc4b3115100ce26b82830a161aea012ca5f033e2374259801780f6277a009c01314d6207446680170542009453582630eca226c411401780e229a4019849114be156440e802504c619ac00b844708721124242848b15ae05240a685530bae298405286f1044607cc02f834d158629b44d8851711862074131834d158626c427e8a6d053e0a6401c8a45093602ec03b891505020374050405f94e219ac2eb80a5029a052452f8a6900720ff464080c500da13f4351858517460adc0a1805e80e300cc248801314d61564466881d004a098c33584390a5e1e1c45d88b30aae01c40a685d70de21bdc0f98a0d005a230c35185851456289428f81430a4626942a2893510e209cc1db407194d61e1c13188230ec900ce0098a6b004a098c019852f0f0e22ec459807114d61e1c38c870d160e2074335808f0d9901c6411876480671c6c58387110e2e29840198a5f002629ac2ac881d004a19ac00b84470872112453480e50292034c03b807f09fa02f40388a71145a1d9c4e884d70b6501fe52f8a6900720ff40498a67129e031c5068915050212f40608415014229c406a807e81a7297c01c871714c2024c535881d01a60d3461340d38cd6192406684fd01a503960098a6b119a2074012826305421d9444d8822811f18740ed87330a3e096203fc13903b901de01c8a67017e0a7c4a789150502028406a8b1d03b901c6534803907fa0094335801708721124242848b15ae01c415c806c80e3299c09c802709762454048406d8966030c072872707b60eaa019ca6714be004c53588cd103a10e42248299008e0a8407e8083069a078c03689df0149004e00b844914be)) (q (ReplayFast.packedGroup 6 0x59c31b8a690922297c2a98a6102ce18444cd86e70dc202943728a6f0ce2003452f852f0922299c538837702ce0fdc4cd879114ee26444ca829b0522272c1ae8a6516a62d5431487430f2a1d5406b8a6509220dbc4618a0d11aa29ba1b7c2fd06dd035e09281430a7610b435381b0801b14bc10b84a30eca17b431480010e861e5426a875504261b2c52f8079001a035c65488a88d971b2c02a46d3850629ac3ae86d314d61d743a187948da729a41a5803914ca129428d8cc70e6629a453587a5097a07141bd8285119a096c3698a848e6708f43cd8263177518de1fe86368e532d4c53246cb94ca29c41bd82990c520ddc2088cc704e626544cd899113961ca452f8a67118222ec459801713ae008429d8143074e1ec44fa86ca8e5322b40d88863146d1b7623d8a3108b11b2e2c9892e8d4f22ec45989d68ce3155c2ac86568c2318445398a5f14de00cc37286e10dce154c2ab855914c220dc2e089c50a6d18e631485b88a6f299c29b85271472169c31c89e1050e23dc3ac894a8c6f0a4453b461194de1b9415c8a6489af299c670872d17dd03de4e680f689ab0d7430844a3814a297c10b80b117490bc6539880d05e10dbe539835d0add0b4e4618111941a15a207bc65717fd00ce01980f714de00cc08884d714ce0dbc53886e50dba1b8423d84d50aa6156444e88a105a629843148a5f06ee18dc64e829914ca1cdc0e3850b094629a207bca6f0222135c533836f14e21b9436e86e10aa6156444e88a1103a2084530862914be29cc64e829906ee18dc53281c701ee29ac2c2850b0c9a1abc53486cb0a8a217c538827310c219c445344d58066193423d8a6f0222135c533836f14e21b943708559113a228440e882105a618a433c83770c6e07140e3850b14ca29a44ac84a394d611ec66384a309aa2a3c4308544859729cc1ae867880db26bc0364111892229cc40e8a6e8067135c533803309220b2c5374033806629cc31b8a6f06de29c40198a7306ee297c2a98a61193a07140e3850b14d215642ab8a6b0d4e135c53385590aae0442353c8c5050518de52f855314c232740e381c514ca15642ab84d714ce1b9437380550002195c3b285a116a1142e1fe84bd0bbd04460a68b5514c900ce31b84d714ce0dbc53886e50dba1b9c2ab85590066230c5328a0d005a2d442c286a6806700cc0a08a670ab2142c2ab88c302221d4453746a78d4e1aba31bc4d714ce0b2c53744d78dca135c0df85590aae299453988c3141a15a453744d789ae1b94532855714e615644618a0d0ad229ba26bc0a5092208ac52f436f814a135c248836f037e08ac52f436f8aa6299c26b86e714c229941b781c5038e169452f872914be299c37384d70922298453285a506de071c0e28a6f0ece1ccc25e8a690aae156431b473395ba334c00087648e5329ac02a80010ec918de314863687c71dc41f1436f89ae12445308c9d14bd0496140836f0249135e372855714e6156426b82e914dd1c7653483fd00721c9a37eca69116a1e0a375c58d133a0932374ca7308ce0d9c05b46db8f8a13f406340e78f461e843378b7301ce16145bc46c794e211cc1b38a568b332aa4142426b8f36166210ec99d0439089615b858d044a09aa360c03f0b66298a0f9cdf11c1a21ac5a2887303e621b235dcc55172e1fcc6e046b996021a6662b8e1e8d2b28c433a467d8f32327a33cca73194e115a33ac80d11f230fa339c8ad014a0d3400b46718286050420d40bb8bba02ea31ec5c90175173e53185cf0bed067611880510339005e52f84b3002e0a12308cbed14c917c60e081c30ee1177e0ae8a4c87f310a41fc45d7947a2aec531447b88f629c451d8a6e8bab2d6413182a882ab29b40a78155098220343e2457182be055452c857114c10f2e1e58ca306820d0c63f8c7d156a32921cfca5f00760e7a2e9c75714d906f60de8a6283b71e240ed43ad875a299213fc27f14d917364048c72884711f42114431828a10c223ecaf508f902665388a670272078404c89fc83bb2bd40ee42118422298a2e1c67917b116f640e8bbc858f0db41c1836715820b1a13aca8904e916e6479806689e7059c27945b3852234022d1c34f0d81160e6568a728aff32bc5394577939e28d226dc80d09b515d61c081c115cd1166539845908a115a65398779165a12622a5ca8114cd0a7e17e829e849f0a3c1274061813e018229dca670aea1ae229ac56914d914be14e894285ab0b54709451d97522d7a288c01d003206ba286c023003e06ba283cb9514d913ee13189b089f323e40d544b791f22fb2256c8df14c510e61cc82aa886314d42bc4415892e387470f872b1bd22242151c2a30ee5102e210898c87f3281c07643dd87ba1e946808b3e87bb1e6c53543d794c629a41fe8039069601341488091047a095448a43d58b2a15fc4ed43d194e20eac55783a680131c6400443519cf20d421dbc47f09250b5670a833f05a90d4673f835080bf297c531803900bd0d465388e8b0c0e2af2198c26317e10cbe12a8b38865b0ff4292425f84be29c20f7c4b303de2c0a195c54b13110b2e1658a7285a729cc3b0881d16660b4a18dc99d1336298c01c8a68863329ac20f80510aee2e1217cc8f917e904260378109065d0b2e1698b33157d0ade532866b14ca163437c854e854b2d9c140429f80f2253a13ac4fd1619) (ReplayFast.packedGroup 6 0x30c2be8b8707be39e40738a0d14a616143c48a2b086229945068e791d5e365c53482e714de1b6438c854f0c3e316c29589991d3e24b407582630f320d2c6f38dfd0dad10c62178c81069603ac5328585141a379c352852b1d3e1d821dfc9fd02861b32110c35304422d6a1abc357083a0efa1efca690806295c3a8849d14da1c3c507826304ba18b43ef41d7840e299c0df8557032229940d286f9086229940d281d7057229ba0ebc20714ce29940df81a509be1c6c2a98a61014a297c227843f089a1e94538841107be176413783a1075602d40eb810718450f7e1038a6714ca06fc0d284df0b8a1be42a98a610aae07040e18a5f00aa2dcc4ba83de88632dcc173850f09c6187c2af43df94ca16043c5860501c5081e103882b14ca283467a8a6e840f081c54e81a50e221bc453287a3153a1e845b982e708621a344248a6e840f1124227843f089a10d410387910a9a1b2c14483de8a9b081c532844f0f4a29a434a854d14dd1a5653885d9049e098c3d18b7305ce1684366897317e1153640e8af314c9081e3ec882b14ca113c0e381c5040e0a0422681a50f4a1534538860314da1a5453747d98f2229a22a6ca2f0b4e241452d89c514da180c3ec88e8840f1534530820714be00a43c88a6887bf1e841ef487994e209bc5be4871829605243b2486d941a19e22d4c7f70a4614920ddc1bb0b520a022e7ca63028e04bc4d784c70b9d1b4623d8a2d08b1123e0b586d088f308b4208835708f2123a430c42108262cc242fc37704d11d6e6d68a6b1096216460d870488ef048c23b43519d1621cc1a8464794ce11cc32345498f4a1d6a2a1c5430a911406648876f100113360348c5e88af115c56b8500881f239c26644098812103c53e43f987f21f9a2e3c5c714d2177440687ad11c5214e2ee89c51321213e2ee8b7485470a8c16a43639816298452f8a5906c51cee535876713a21cea075c0eb1c250ece538826d07660f42202c81d14dd086610c8487080a2e9a425c84f10a62f746dc44d789ae29842a944d798fe298c2a98c0b059a2d7c26b884b034e1f242df485b999601a2425c55318160b345af84d714be29641b1483594e228e45c986bc8e3f10a438f482d852a0a5c4024821884227144e686ff14d623740ce480d938a177461a480b927230f2402c35d181a239c24a480199323162353cc5f08561a9c68647c38706261c4c883771581135e5328ccb166e30f426b81bf1a1919fe76e844d1db50f560a28149029a19fc1ea46db96e617043ad45bb852a1f0a1dcca69052e0ee2193ca6d0b7622e436d40fb941a06dc53882b914dd013e02784b301f60c9a3ffc36714451db6482876c8fbf29b440485ba8fb729c43ed8b350fbd1ff64e6879b13111fce0568b468fdb1e6c3c88b7314d629a414c860305011d4e14887528e7f1d5439f8bba85af09b416b47eb939a31a23f4ccef1a091f8632b84528fa71e440d547d193361e623e5ca6b1b561ac4630465594e606fc13442d794d60b5c16884210f59193e6518ca50c9e195453f47c7870a16ca3ddc25512811c064e287008f631e445454531933a14c22afc99d0abd1ebe4cd8c148f5b1e941488b30844b29945068a63133a1bac37c8224855f098c15747998636101c3cc8a688ec337f436bcdad136636e44278aa70b5625b4705886b168a21cc7108b5d02463a5475388250b62109c2b586d71d463a4473f8b011c3a1d8470347ab880e0ff44c647a983361ee235ec287085a149c35e4375938a0dd23cccbeb0f2d19d647c86750f12147a134ca7308e61162129c25304d1158e2b18a708c730a0c2f686388e670b743994797880e0c6c15447899376264c4c6477d8f3624da3bcc93315f224ba3b0cd9f0ec118062c686008ec7332c1d645a58bca1692088c11114e51d863bb8df081d703ac70a4563938a158a391cbc10e460d823adc5dd138a2612195c9a306551d5e3d787ad0bed1d4e1fa8a768ea329a41a5803911b10fb61fa841907d9108e3338909181d00162eb8ccb0fce10a428e8b3714ca20042118c1106c200140d743cd879a29923a5c3770c6d1bb653186f9148d072e53286f903950f065378dfd0e56381c7108e1d07772d7458082f38bd608e2061c0c307760f0458142038fda0bcc53441fd83fa080a36acca5194633dc67c8c110daa1bb22e3ca6907fa0a44471420384061aba047ca6904c2023a2bcc5c70af11d262c685ce8e731b845e242e985d229c239bcdb50d77315435d8dc28dc3304437044779d2a21d423b43a394d2096c1d18a848e67096c15743519d2a0d42150c34d05411ca601080168dcf00840118a6b05221274136841105b105a60b48297147d1b964068a6e8dc31cb41b08a6700062f0414244a394c62f9c251432b8f220caa369ca7114721d9c3ef432b8ba20caa365c35d08b91a9e0df849594ca332c4aa40c1818229aa10dc21b092919c6141875d177518460d2866b099917ee32b88ea89ab10b429d411191f2044207eca5f01fa2efa0c5ca6302b2062a251ca630b9219042fd43a58ee6000c16a436f94c616344ce86eb074a10da169c809191100362ac800d14de1b942ab8a6505370b4c53940d791862fb2006c00d14be20dc2a98a60801b15642ab8a670ce218445388a6f09461b9405286e714be085c39486d30dce1b943388a670e52184453883770922))))) (q (q (q (ReplayFast.packedGroup 6 0x11420c6c605087d0236538879f15aa0e9a045c08d01160632399c73314d12086530855290271424624810b1809201e326886c8ffb23b453947ef8e86208a3f4ca5908021ed462f8ced0d4e34346758c9d18fa12da340ce9d12ce3a7a31dc63b163229a43978a6a815f02bc34088968a0310a42808c7e8e0b306421f8b008d6f3244382420b94d229ac39784290a1233545e28ceb18c627a445e86511be63a3410542ad99161b3c5ee8db482f329a416e825d055901060bc80408d6722e422d46218d6e188435947d985ce24da214c42918b2254c55b871e847339e4705886b168a3a3470381f104162d7474e8e9f13fe08e454687d88abf332c53289e90abe1cb46718c488fcf299433e8b290506161422a47e5919a073a3f1c5d116ed1f7e24e803510251f6658083a51c391ed662c8a8705990de61bc826f10ad1ea6538841107a11e9e53388e705dd191e0e086468b1329cc2f886e8898f298c4d784c683d7162453141e3844e07ac04181e28daf29cc2488654848b09144da44c7898e1b5a3cbc7ef08591dde0918aac885f29ac466842e8ec7104c347476184ba0a323a4c81519110a6e335801305351cfe3cd8a508e6329842a942cd859a31644a98ab719351c163798c9912a6140463f8c9a8db312dc625876f18fd133642284cc8017002c1a088470cba1ea2200c6f308011b3e6e8896c8d4b37445a746719ba21cc2328cdcf169d175e4d9884a8b7f26cc6dd45998e0a212a2c7c7051b7510ae681842a8abf340c61e43cb879633622a0c3cb19b50d061a08cda80170d04005451d8bae1f92284c5d70fcd12de2eb8cd6885310a43f14495885220ea166c2cd0fc5123e33786a488fb1cfc141446388fa1d8a22bc59914d5103e2078a72837729240dd43318cc60cc21f6c29107d90f563ce8670875b11f41d6439793361e5a1b5cb0514d10d8e47c855e86b7286c2c74349896e29ca195c15706d5096622b8a7284330d2410c415992060f5208ec151091d03b6214883b06820d8c28e81a701da31fc5af86cf0aa61f242df86d9072e118a076c5530a3a0d6c1b18bf9085220ec1a080ed14e615046cb8a610d96047466d81590cba20dc19585c50a12268c3c88a7114d625743e1874882b303b4539836306b614745308bf9085220ec1a086cb023a1b3c11780a302b2085c2a08d9708c61944353821309220cac4d185d10f2229c44ae825907061ff453584950e9329840ac8473028217dc410451d97f210a441d834118fa1474367855314c2302c52c85d70db22cdc328435b97f2154c0b3cd0d085220ec1a08a6118161b2c52c811d0d9e059c1ad865f18be1b642eb8b2118fd0d8e214883b0682324464c811d0d9e154c1b186d9166e19422dcc78d103616e20b3c6cf02cd1b5e53186f90e9103b6076866b0ec21714214883b068234345fc8cf316421b2c36b811d02cd1d860768d0d18fe0d0c1a0800b19963364423835b18be01a42148b5e81db03b42a98a60899b211c266416786b61ddc62f40ed91f2283433580ed0e8e29ba076c7610aa6302c166883b068215046cb879914ce338c36b87a702ce05c428080ec8f4f08b43b0866b0f6a283405187d9042e1e9a3ecc213037e15a453740ed81da336c5708bb70ca11ed62a08d970ec21e643da881d14dd1ed62488bec8f53317c1ad47a7999621142a98c0b059a20ec1a08cd9108e1dbc63e851d00d2118c2158b370f9216fa266c4cd06b51e662e489a30f22261a3bbccdb15c11d862a98c0b14b231fc1a18341059a2d7c3678a6317f22aec59b86d90ca11c8e2ee87ea8de70b3441d46d999b6335c29e45e191f2178232eca6719c21cb43f445119822144432e87228daf002c4238ccb19b11b3e0058cdb108d1506214883b0682002c6658cd9108e1504034811d17f2154c365ca611816296420046a585ce0cc234cca7106ca0eca34bcb7313210dae09e836a87271bcc1c945ff8bfe298a065ca5f09a22f4c065469594de1a5415c8a648d2b19ac532468d8aae1d945b9838a8ceb1e9c3da88ac839f10c40e7439392320e4a329ca6d0ea22a24531462d8986131445646059126220a092c915027e0492180c9d1060115ae37b86cf0d2d07b60f6856a8bef2984051822d0bf915f653080a30ab515e646888ac8a9b298c12d83fd1955138e01d80390bed117642f8a72889b297c04984b300f62d5a21fcde911261a6221ac67d0ec910c63d487d4885f29ac3c389b687bf328c65285110ca62fda17bc77705ee31521dfc95119890cc614185810af1081e47d8a650cae2ca40e541d788ae004c1bb845c83a731544c78bdd100d039e0738a65034a0ae453741918aa21b6a073c1d714c6081c533855314c2155c0c88a650382070c52f844f0f4a29c43c88b7305ce29a4073805512ea1764127833081cf10d42248a5f03ae298c538879114d2088401c820714ce06fc2ab8a9d0aa6298453788a1014a299421f844d034a039c38d81d304661bc421789fd04461bdc06180cf019222a427e8a6d141e2d6443b867481cf155c54e8b7314ca10fc22683bf087e11241038a67037e154c5308a7106ae297c05285fd1d5e10d40eb8a630f4a1e4453482211b2e155c54e819105ce2dcc3d0879b14de3a3426b8bf9085220ec1a0800b199633644238a591816100408e8ae11a1a317c231889b11422994714844d034a) (q (ReplayFast.packedGroup 6 0x65c6108a67183e0194396865f110a367c1568bc51dba1c1c0e98df11c1a21ac2708a7114d229ac6318dfd031a3abc228c3770b650e8e26e832b8656154c1028a6f17f2125452f85530d96302c3da8341007a29a45308a6d199601a464e8d0d18be33545388d9700a60e8c2398231053e23040f2837706fe238464980290efa29aa1d1ce791bd2297c07685990b5632746868a6d199629647468a7117f2299c60f80650e5a197c4428d9f055a2f1476e870703a637c470681f110d611047148b5d02463a5444383a305fa37f411c8eaf06ee16cc28586dd1b560dec13c8ab3014a3a9c07e8c03015e3a8c60c8e91087e27021d1cde91be2299c32f88851dba00e45388a6d0696201c486877308a20ddc7578dfd04710cae53186f9133a16340934205807a29a452f8a6d0ea200e41a5826117c22b246d58a6b14e229bc195836717f212543658c0b0f6a0d045308ccb00d232746868c5f19aa365c029820504620a7c0f2420594e2100c536846706ce09840958dfd14de37a452f80ed0b3216ac6868a61199629646058bf914ce307c032872d0cbe22146cf82ad178a1cdc76e86791c1637c417e82fb1c5221ac0f884bd01263abc07e83bb015e306421f41e594e211cc460814114d200e41a58459040a07941d18a71028211cc20f860304be11ba1d1ca6b0efa29c420983a30d1d11be649868288a339e4706886b14da07c42208b5d02463a3474a88871dba299c6f486dd1bfa381c11c8e1d1d5e2c042d980771b5609e4249863b18490fde3f18a6287c71864317898c807b00f44278a70879323bc4e1818f0f5d09e6533865f0a4e1b0c310422994ce18ac312862f0b3620d2032cce114ce14245c78c7e807b00f40bf87911336155c5a3403d807a299c239837700ca299c22e822914ce1174537866b06ee104c533814108e6014c2a982b914c21bfc43c8279046205cc341899b0c2618640f5422994d629bc3c3866b06ee104c533814108e6014c2a982b90fde1d9453086ff05de08c4041876314c618942db406594da08a42288a63007e019453588cd14dd00f601e823b8f22155c317878e807b00f41148a63007e29ac2b68a6e845308a42b68a6e8453266c1bb83dd116a1d3c535803f0d821dfc3c1816f073e134c1e4816514de20242bc403d807a29ba003c6f70e161afc003403d807a298c2c686f9135e049a01ec03d0fa623ec47e8764807b29b44cd8229007a13844cd8a6d045200f41bb83dd14d616cc3bf874309b208ea126c6f90ba2180211dc87116a908a64cd837707ba197c1fb832b110a15bc17e8aa1093e0f8c1448a6b118a155c32b8baa807b00f411488fb11fa1d92114c18f04d5083653f88b31159063e0c785e50c5223143b2403d86ee29b4468820504d200f2102c65f141a1d1a01ec8d106ee29ac1ee8a6d0dba197c52f855314c214bc01e8807093e0a64388895902fe1d942ab847d0e8610b41438779040a14ea01ec37714da197c4428dfd1bd2297c6708e7911a2154c605872d17f2298424a86cb0f6a0d0432e87e914d616cc6ca8c9d1a1a14bc6658cd5183e0ab470581670b3216ac22c846f08d63b746d683dd0dba069c714803d14961dcc42e8b451c422d74091820d0b2616342818c7f093e1f2433c88ab08ca2a8c6f88e071c3a2c0473f8e97110e2294249889118320bd45748b1b0c76186466e81a1160608a4364823a807b197c126858b0b0a1a142a585270a5a0a1c487847d02de00f2126c65f125609343a1842d0a96149c14385970ec9234647d88fd0ec91dfe0cd877e91830e0c47c84588bd3367c42c85ab17661b3c42e8e0b0bd10bce47c849a831b381c7468891031a0bcc74e8e9f13fe2a341d248ab99c21cb45e28ccb18911dde2208776886f298c37c858d0ff210da106c66d049a0832453c68f06ee1bfa341c1e50d0510de53185d1133a163437584369143323c2af489f83a637c23c6cc990f69167e5338a390b3d019e3c6881b00cd227614f80548993338c26447dd94e21d9c4e187dd040a0e7244dc2630ef107f60fe87f9050d226633582b8824f298c30981268857312c215489798aa1a92446c99b0cae261a425cccb00d110ae6718ceb109610aa442ca0d0b7901be130846700dd220e536834b00f20ca243fccc10d9d14464f485110abd2126671884914cd0ab66cf82ac8993312c264486d9896323a42fc339035d16fe47380b686a3048c1a842ad8b7e0ab2424cccb12c22122425cccb189121262af851113d107ce6f481f2902f287c40b80d10cae32e22c3c8f516a10ca6536826108ce0ca20e8ca6d03a2161a423c34d11590cb61968a6890571084208882a908b30645e08c11015d026e2e0809a90772b840348b8f19991b3e6458aa50d9d1d7e3b78c4b0ede34345328b8f19c61326675855e884b132421245ad901216b223bc3590ab50636449818d1c46125c22084768d3329c4208869885e7388c70e8481092e0bca174c38306ca0ba21c5c72b1bfe381a0a5c14702960aa4131890707151396535875f086109e613c8a6681af035c53940cf93861392065ca5f09a2033c065803b0f0520ae2ee89848b1f367c2c7482394be298452c8bf918163434531876f18fa299437a8b8f19c50fb61b683ec8fcb0a0c1618b8088eb298c37c84748f3f3684383477f832a1dfa302ca6b0fca29ba228c819102a) (ReplayFast.packedGroup 6 0x29ac01e8371034a29bc2ab8765031a18942c3412b806629ac4e1879b14ce23bc53788cd0ece28e4218827911ee1c02085c0330b4a0dc43b240a18682216c35340779892042c57f4033806629a43c8899b0c3218bc4c888fd11f61d92019c1651bd229b401e8a5f00a603b40198a6b1b5a1cbc42c85ab0aa629c453584511d5e180c6d68a5f007206945fc849514c2302c3658a5902b61ed46658e2914de37f41ae88e7100a0d040348d0d14ce0194353872d110a2f146608edd15461b3c6f88e0b03e2381c11c886b07760d9c201846704c204ac70e833f05aa1274638403389d229c401e803314ce070c0e080a106ee142a019c4e70066155c07b818f14dd00ce714872d007a2fe452f84950d96302c3da834102ca29b45308ccb00d21a9c52c803901da37a47468a71034a365c2cc85ab014a03f4050845100920ff40ae8377006636ac2ef8d0d105a0a546cf82ad11ce36d403286bb178a37c470681f110d62d742f58a6f1bfa22147038edd0c3205bc0cf81a3015e317416a8c1910e638744488b01092601da0b7cb130c561bc20b2c165007a297c0b78a71033629ac228819511fa23ec2ab8b73058618bc5984195832a154a0b7c55314ce070c5388a6102de299c31781bf157206940298a6714c208c4538814114de202433e87650aae309c1028387014a05141a68021003e12cc041865714ca19245a886f10fce1aac0fa81de82df29ac0ad819682cb154c534879113361bf40b788b509de0664535816509e20d7c1cf85d1007e081c229419994d21e444cd874f116a1ef43e6819911fa23ec3b2419994d218643d7419791c221e4473419594be066c5358a6102b600f40d28a7114de221476e872d17f212543658c0b0f6a0d0442d86a708a23abc0768e290476079c0cb8199032a093426b41e794e2066c5308a6f14d6114411d8e29007a06944428edd0e561cb45fc849514be1b2c60587b50682216c3538eaf01da014c0f38a6b0e5e36b442c8bf9092a0d0442d86a71b2e2ecc6728a711bfa297c52c84511d5e00e43d2829315920a3c5fa8c7111ce0d744028c7f17ee33846658d0d0bd2082c6f382291cf1079e56e819709ae26741f1415b82b600a20cbca6f0e5637f4535872f1b5a21646cb8bb319ca217452f8a5914e22fe445e85e90ca2379c70586030782332c473835d1be601945fe417f8df626640f340a18c321faa047ca630df216344ce8126807b0284047803d14de155c2a88b730b9900f62a98a61011e00f4534805314e205fc01e8a69011e066c0cb417f94ce0bbc1188473028229bc041862f0aae081453584510c4a1864598817f0f4231dc32b8b290d1508164048a710f3619f41c38ce710c2229a0cdca6f0cfa15ec3b2419794e229ac22885570c5e18643f8418d953a31d2050ca630df216344ce8126811f023c2708a6f1bd2023c0a781510c7600f46cb8dad092a06540cc824d18fe10a41a08ca50336312c29e8a5f032e298c535822b1a1a317c5d98c8b14d203b442c85ab14da08a473c8039031a23bc303805311323b7405084dd011d0286530829f0142332c1958e8b1c52323c75781f30abe22f20cbc08f09c237a452f803d01da365c533872d092a023c0ca8199032e093463f8429068219746708ca50336312c6758ced0b3216ac5318eaf029e054431d818d1b5a2ecc6458a6f14be29b453582291cf236b4533872d19c2053c0a8863b1bd2365c4108899193a3b746658d0d1c52312460f8bc5117a30646f8843f1c1a07c424b8b0110d61dda0cdc4dd0f91065e047819503320a8c0c688ef14ce1cb40478199194a065c610814f02a218ec3038a5f007a37a40768d9717f212540ae855314c2302c3658c9d18b2332c686834100d233540328c5f183e2f142cc8d9f055a1c1c2d58c551be238340f8886b03360ddc53788991472189476e839d03c9066e047803d14d206340cd85b307ba081453742a394c609364ce824c840b19ec535408f811e298c37c858d14c62674093408f94de37a452f803d01da365c2a98a61193a34345fc8495034e1b2c62c834114da332c0348c5f0b3216ac102808f031a23bc02988991dba0a8c1bf877c854729b4530829f14d200e46f48d9714d636b43978229176637f473c8e291916382c4358b4506563abc4be8b5d1c420d44151437f853e23bc5348049070a1b44312839c86a30b8c638432b80921f1a115c0a5045508a65348039069609843a88ac917c108165378a670cbe023c11441e594d229ac63183ed087e38a473c8497160211041a8408f831a23bc52f803d14d200e453680530aa6298404780a10cd60ae4537408f94de37a452f855314c232746868bf9092a069c3658c59068200f4665806918be365c66a8c1f055a03b42cc85ab1b3e299c3968a59181601945e2870703a637c4706886b03e2063444c8edd011e1d9c5338a3911de09e447b8700811f29a4536834b1bd229ac63184511bfa10fc4488eaf092e17ac7148b0113aa285c5568493011e0a8a050c29f04d211741bf88e119261524050418d865606541fb8a6f0746298452f803d14d200e41958a7114da014c0c68231053e18bc0f2837706fe238464980a100521e945358557119a339c3ae8430831b0e8c1028e791bd2297c01e80ed1b2e298464e8d0d17f212543658c0b0f6a0d04665806918be16642d58cd50656))) (q (q (ReplayFast.packedGroup 6 0x177459889c50e4629ac20f865f0e2202942bd803914de01941a58c810ab2155c5a38657080e26743e8826304b62eec259802504e604dc0c5808d19ba0254256403f94e2169463b8a71002a2714598403d802a298c2e8899d03d615ec30a8c78802b29bc0328a6903ce01240908a7108260ddc01f815d002a0144021812114e200fc534801508a212440f38051052205741fe8039082629bc32f8b8f0e22156443880ad0aa617742bd86f1014a18a466e8b13007a02442658193137e0b3a021ca67028211cc118825f10f2239c3414015824229c401f8a6906ee079c024841314de29ac466879b0aae010c00a803f14d629bc2ab88cd010e0f9c4c082c30bca179c1ea881b05420302021ca6709ee050423982730dfe02ac02180010e7e1d9431286671739010e533823108e605040ae84130f4e239c04180850d06047c02140c184c62502055c5db0c32186c06040878cbe00542488a69007e29ac0ae83fd0072079c1f3803d0e221bc201eca6f044606845368809184e02941a686f9099500560908a7114d629bc1bb88cd082600f40558a6f0aae005404340ab94ce13dc139873e810f29ac466857b0ab214cc39f403f824229c40f3817314ce05c4093803f0922066201fc05114ce197c53186f9082617744ce81eb007e04f438886f1045e0baa01fc37714d21774531899d03d600fc536860314ce197c0248a6f0502127c03c819906ba02ac36e80870e22182c20d4127824e12440b98a67171e298a0cccb8f14c5063613183d4824f29bc53588cd02e6299c531858d0df20484538837714d217444ce81eb133e049c3cd8557119a20240bf81510cfa1d942ac85970bf626e44e4863f14fe28a44ab412794da063412a82fb0b7609cc093418d82e204845388a6b14de05cc53388cd03ce063414c8765002a1d7439f418d94da29a453180490502127c4418b8f050201e41bb8a6f0cbe221424f8a630df217442c6899d133e29ac3cd88cd05960d745a480ab0c9a1b743568087086e10b44bc824482e305cc5338a6302e22e3a0b9ca630df20484538837714d2079c02484130282063401f88790b8a29b414f8173050206742ba86450b2106360908a7108260ddc27b8a6f14d623341398a630b1a1be44ce812794d6049c39f414b8ab218a4346412194d207c41488a6f03e6057401c83fd03ea048453385a502960684536855716e617320a5ca6f03e207cc0908a670b4a06640c68a690bce18a44c183fd00720a441a5814b0ec906360c68a6c833329bc44c8a7303e207cc0908a670b4a07d40fc8a690cbe0124148823d04aa066438886f083f329b42ab8b730b99068637c822314d20d2c2f7807b127506362ab818c83331244669412183e207d4537889914e607cc0fc848b090a04845368551027731dc2e6412184620144534804900720a4420c834b047a1ccc196812104aa0b8416f813b03321a3c0d0807b067602720fcca6f03ea226453981f314d207c4195829f14da0a2c2a88b730b9907d6530855283e7298c4ce88ef0aa2214c63b41f18aa229a40fa8a6d069607c453183fd007229bc0fc804903e608143cd8a6a840b155c1028a6f14d6233439d42058c520a0c1f3814a83f329842a941f394de29ac3b388cd113229cc00a81f313861f520faca6b06e215443b241f3997a0f720f8ca8314d5079e530855283cb29ac4e687b283bf29a413083b8838f29ac3db8b25095107161f98469069e086a0e1c2471269069e6cb8a008347367c3e5419f94d20c74536874f143e22d44cd8657102e0efa0cdc3fb0b45066620c815d113a04ec0ce4121853e0d2c25e87bb0501047e14083850242047a09ac1350939065e47d85f2832b332c1d6418f870204ca0b7c5dd139a2cc20b2cdab14d633040334037806e29a20a8c79b119104ae6d08db505ed04765b08bd482171bdc2fc40af99f2047467b40238046008405740a1829e054431d408f82be05ac31d406799162d841564015802a29bc032ca730cd6044200ac01514c6267437c858d024d00f600a808e80672e743b240158066213c0958065002a00f40e18a5f14d20cac2a98a6080cb019401989c50f6101962a9812b007a00545348a5f006629840ad88e7000215443b2405b91760d6a00ac01514d2213c01940158aa62fe424a803d14ce1cb40d38a5f0d963164050812b14c2056c52c8c0b0e5e03b401985a50c0e016c6d6875b00ce11440ae87c70b6600540e3867f100a332c686806519822f146728aa30ca2042c1458b7314de1732085cde91be238340f8886b109e0792033c03d14ce016c714812b0066169447780670066299c0858a6e80cf059453780670ec9059667081a717f2297c24a86cb18b229845368ccb19aa33ac0768a670e5a02843ad8de90b563abc6d6815b14b2302c397803911de181c0d28d9704522ecc6458a6f05723b740b28065038e07140fc820909fe203425341659cf2365c6f48a6d1b5a1cbc60488bd03e637c47458e0d03e2180c4358b5d08820d740918d0d155a2f14382410b8b4a155c5b985cc80b700f45338a5f025629840ad8039006606940858a6d02ca1f1c02d81c7094a186466e416591de1df2095c033025629a453583c914dd04ae2a98a6114be0594536834b006629ac01e812b0382070c0b78049097a239c12a8941079229ba0b7ca6b006623bc3be41658066) (ReplayFast.packedGroup 6 0x10ae4398b5d085510a65e5842888572f2c0cd842987ba073e0c983f0833b1f740e7401f912e06740918b451bd221cc395801e876f1b841db433f876a1a841568e131c2a0cfc42f84c8884f2d7450085eb1886381c58781dc87771e7c44f435d86ba2e6c1dd441f89ca0a1a20dc64f112a192a041cdab01050d6e1b7835b18310d06011808f0e71047e24a811f06822b84671843b068e10ac36a8cec883337f4703441396ba0c645e5898b1d4609e2203c87b10ee18c46234401979e0efa13cc88104f21002091c89718860e4416e8122878337a462143bf912e0b2c16e8b5d17960f741dd8e07168a21cc1df842707823a8c023898a88030f041df83f087f70f2413c83bf084e0f04751832b038909964c58264875b3a8c1f943919bfa0eea091cb4516ba048a102cb5d06320776633888103360fc40c983dd03ba09e200fc9d303362d7400f83f082472f2c09183ed07ba0812132cea304c9007e5e583dd032500461d683931b420e42007c01f001e0042103c495040e0b0a1fbc6b70de61e320cccea9033109e6754827887e73aa438443ed9d4e06621f1cea70b610f76753827887933a0474843c19d5e1daa0cdceaf03350efe757882e833b33940ce43bb8ce206721dac5ab03390e8e672885c873f3394433435d8ce2219a090c1210a79074e0e986a4866f074c6f942cb98aa37ca08ec80f023904de1cf8136856302b416540218cbe0cda00cc019004109a6490835c848309a4539414b9522052a0a7caf7029d08e6158824081f3124407c421b8032086a118c3770471051e4d08230825f051c097439f823e1b620f8cc5f099a07c21ceca05144a280a1c3c9cb0e410dfe5378a6b119a26f45338605050e1d74331833886f324543a541f982ae0eba0dcca6d143e2f6a079ce8d1d023a4475480f303f103e61bb80f88367328c65281b303710dc64c9837083cf37f40f3437193761a5a1b7cdab0dea211408e422f84b608ba1afc17702e10d762ea87c480ef338c5338c01050a01dc5e2411f823e0b0a07cc29101f10d6e28689f086a329cc47c86e50ff908ae46d822a869f2f044f442cb8af6195c23e424591f21f4a0e6ca670e2229c447785dd039907761658244800b00144fd8462815f12542148341024214f462f82ad191602bc0ee4347824233aa023cb0f008e0c620e6ca71138a0732060c1b101810cee5e286d50de904de450876f0daa31fc09b433994ce149c361854a83af118423581d6866f28e42d387110d790cce230846d04b109a6470826886570b2c73c431991261ae216ec72503410b16533828315ee168429d428f94d609bc14782c480e301c453542b194d20fd4148825d05ba0ac217bc39318c50bbe0118c8c815f008c0478c4080cf36ac5358c5f1766019c64589e9015e2b62041c0831be10bae4e688f90f360ba64ce852885ab26742e4898c823b36ac535811d079d0b3e09188810c0e3a32166c91b0fad0b2e2a38b268587125428042bd94e620a42b042b394d200e42d742a38a822b82150c9ab0e8a0dba14ec8f908a504ae7098e15067e0ce444481af0539020e0958082846f098c130858d141a08da14ec6e110050a364ce863c826f04dc4f44207840e10a213cceaf104909960c98ea70e11097e47d883e83f31c240fc424d85be0d1c15942459cf2262a0fcc19903f108ee3cb89b484730e0c2294231916e1c0c50e422f851a0ccc19b8a7c84571c5449f421b803e1ca2010c01f004219ca108c53b12b20ed449e420b8ab20b9a104c48f05ce128c3aa853e840f2a1c400420583260fc20fcc193084d07d62c0878a823f0b34543811e83e71c6c37841f19b5629ac42c8b610b31079e23f8e1f0acd078e70e8480838b228c75241a393aa21d2091c12310e906867068e22833b382c434419b9dba222a0cccedd1065064e76e883080230044226414f8b821f92012c14f0049042e32f810a80df01bc53641918cca22120c5c84914c905ce1b682e8825f04bc263417186ca1d4a0afc1210ddd057624481c482b712140cd4041853a01020abc1e314cd05061bc8a70827b191c533413782421472093c87f02c9048621484b6823f100462c40cf84aa1f42060c951149d02ae2d58866807f1b8401f4095863e02da043cc7f0851020e5348d95034501463a68969125101264cf87f904220a1a01ec0cf14d500960af8572802b005401287d311f623f43b24025802a213c2a9803d00920094538814114c20144118808306ee097c3b18042810729bc539866b141a20742b4856112061d92012c5dd0aae156453387110cbe005402d8a6f13361e442bd865716aa18a44ca88ff1322189c4e5853b109a00944eb4049802a29bc53587870ab2155c05580f68087154c05285fc807f0e941db403d802a298c37c858d0b9e1e442e885ff0c2a17ec2ab4025916622b200aca6f14d2005403280250e4629ac01f85530ab2155c530815b03220144533823114e200f45338141176100f61328a6714e200f40a08473083e055c0e08682807f1774531899d03d618544c68b3111fa31da01eca7111c221e414040258af631dc0f380150bba2cc44e589bb138a1854313803f0e4629ac20f865f0e2202942bd803d14de0194534802514da287c404817f0eca1984139831906b226fc4568c81116204144eb80070a7618b42ae814114520af44b3808c804b)) (q (ReplayFast.packedGroup 6 0xd9c0b083b3092e1b1c25982e3008a03d41478c96829301040a28a630072085c5368a6f101205740038a61045a028c0e18a73004a11cc2ee81bf143e1c8c5988a6b0f4a1e443d187a10bee00c45948c77053215ec47e8b9d0f56050c25d88e10502026424e870f0556098c128834d162d05160ae800714c208b401285dd14e606fc0fd81450292053410e83830462172c3be83310f4a050c535899d04fe12ec30488e114f607aa10ec1fb0b02199c37c815d14c2028c0e1800714e6009423985dd037e29b40208a1f0e4615ec47e8b9d133a09fc535809902861824271840b0dfe087425a869284ff23f429841fb82ba17742ac855718ee1f820b8cb730aad0576530800714e6009423981bf14da12441bb88370962298c37c827f0292199c2c082a114c2001c539883714c609fc0a48145004a0ddc53681bf092211cc25886f90146070c02083cd057e10442fb81710d8e1a6424b81fb02b90afe535879b139a17ea150c8fd05421454349427f94c2001c539883714c606fc012847306ee29b424884b104fe29bc012800714e606fc24884cf06ee070c2398a6d00821d9400082bf082217dc1af8171092e015c0fd869c857f19f4535427f933a163412f8764838715442ee81c3138a2cc45b9855684ef15642ab8a910875070e2a98a73000e2714530883714c615446038c76804b009453885590aae154436d4025804a298c5398007106e29842a9402594e227142a88c0718ed001e5368a67000e298c2e286f9143e1634012857b133a15642ab8c770eca03440f586570e8a19840e18640839f0fb41d681ce800f001c5308552839b1a241344007839a17740208039042e299c051857b14de331c2ab87f10eca26ec1c38a6d101205fc50f819f0e8a041419386310bea001a10ac5590aae1fca0e6ca670af629b45398041039a03e4535843514dd084e13b88ea839b0054533865f14e2073451c8a6e812b0c0c04a421191de0d2c52480cf09e5029e5318a490072085c4e288ef18da25fc3d687ab00a6232c05341c994d627341008afb03910826538847306ce02a43638497017a127421084ff0502141456941db94da1cac7148437161e37f470341b993460e2c0c141b199c6299c6488a6318fa0b6c64d8510833f29b428b80c9069a06e20b9ce2910b2049c1da89d302e5060e2128a6c82eb1e4416984770411018e07f806282e72d142154063806a0b8c031415d806a12d2020ca69008229b40ae8173063a1d3c12281750f2617b4461897517e105d60ba8a6902ba0104536831d0ab233ec537417594ce01040ae81730306298c5348245063a29b440a82f50ab2298441b80d682e70574335804114da20545078a69033e0574335804114da283c534817503621e440b941b1808229b45348a6b0ada29ba0cfc76d0f221d2421e8a7106b215642ab8be905ce1f646748ba114d610840ed8a6d141e0b9c533874714dd05ce53785530bee05cc40a88b5115a1a541ac8a710afa10440db849682eb299c0ae804114da29bc2ab855916950576020819f02ba01040ba415d94d21e4453981b1042201045368a690e9e287c45a89af176a0572108ca63106e29842a941b194d21e440208a6d14d21d3c45a8a6f1012331c4cd8a69036209fa104c5c913460b1c4b284a3131105d6534879114da22d418e87d313360b340ba8b46833f29a453688b50f22067c0ba856483b717dc15f415d88b633142308a6080db20243c88b5505a62154330404194de084440e834904221a540208a6f14d208442a98a61048a20dc0c88a66808329a41088a6308de0844534855314c208240368a7108e60a7c11681bf14c60294248861701be05dc109821503b605742488a7106ce298436385f708f21a6414280410ab60d3c1aa83af0179076e0ed8a6a857f15f424b41db8ab2155c0ed406d842229a453186f90b8a19ac537881d0b1a26bc09786ed0f16129c15f881d144a27bc3c2867500d9129e0168556841329a4537821108ea299c3358a310e2225642ac855714c6268c10444a38842125e52b8026892b259c5a142118422213c5344211892a29c424085dd14d21f4c0cb88fd0ec902863588a6b14ce0284108449594ce29a42ee857b092e12540064497832e1d9224aca6914de1e4453189a30716123a108c08f146618ec2168210891f299c388865f14c6155c2ac85dd03d617ec15884638c1213521a3c2c319222bfc1a3433b9922118c19d448996da19b42c98ae705022ce44cd889a890329cc1bb86d680fb11b403e446f8f3211b62ab84698ab20b9a233cc0b0d6e324419a8347868e29d461d44639922326c1fc85711025030653488b50e9e0302230c83708e9060e534831d0305109645a85ac82db287c45a874f02d90e2e2128a628683310c1a083ba869f119c24f87fe85b71adc6488a6318fa1dbc64d8c3a830729a4536881505b617b40c141a1985a0e2c0d042f5902a313a177c26f00a9059616586e11a11020e6658ce312c236ac5338a6510162804041406798be019a041cc4305ea2ba404785190106310c1778bc480cf05941a78066840f081c2a043f787ee1502229c3f30325109e4e9842688a321b42af444d9bfa10521e0c9d305ba1cac1e0441585960b747038414886f2d7421b443f919e15da21dcc1d0db504ae18c8b0f0256318a21bc5eb03b910c653588cd0e75) (ReplayFast.packedGroup 6 0xd8c17c858d0dd610843d2817103a201c41e982ec800702c43d287a30f42025c001801d096a092c0ac8c76812f23e4538828500e209b41cc80968163001c051866b17e6064453381bf14e2283c47c8ba1001a03e404c8041017a0d2c2ee881514a6011410b80390192154c2fb822d0e46029441589bf016215f422b82990d9a12ac27f40bd800e028c3358bf30322299c0df80f9045a20545078a53145623e41ce8a711742010402282170072003406485dd0f1209140bf87230062029408680a911c20a2c04284ab095e1b345b9856b0c5902a603581e90bba29c404c849d050a01f43d2843901b901f6538826d1056196c1d581070fa1009e051800701fe028c013834d0aa6001c40a8c2700820d4c03e8a71008a003407c8031014a299c1168101037e053420e840d158e038406a81bb010a12ec25780f5073607bc581812d0ec1009e00380a3015200340528045042e010401c80a3021a29c4003881517d203e4507866b036e295c2a985f7004d02a61798a66804f127453881e9018e009c0548285158e09743b08be1062a321a03ec0450082100c5388007014620545f480f9042e00e400680c9141e0294335855301fe299c05e85f7036e01f452b834d093a04040ba80ef0f4a05e438784b509f501f6003855314e2028c40a8be901f2283c00680a50082011401c82170cd617dc0db8a5703d21274538881517d2009c142842104ba01f45f04101902a13d45b589110ec903fe24d855708d103e65308552819329c433580f917e5028e5378045008200340518031000e29c43358a0d11f22e8453680a50072085c03281911942180c10c8bb914ce12944548775149215d40398381091a030c4fe40a394c2154a006c00714d603fc003800d0146032453740ff8efa244448987648193126c2ab820a8147001c00688150cd60114507873114ce20dc24c84f512221d92006ca6b000e028c53680450019028e3be891112261d92022c045000e0644537404594c61714003804506c60be44ce817103d618242db404b94c6171447c899d081607ac0648496808b29c453180ff14ce001c2a981330202298420285f708e606fc11680a30df21714335804106fa0a44208804b0dce026403884b3093a011403180f5051e191404281770b222822099ca6314d60406175800681ff001c202834881df29c41b3847314ae0d2c536881515261acc4df85f70afa0a1424b817901c317dc1168a7106ce028c07782c9010a15f407f84fe81bb07a4035807081b329c4239836714ae1f7c24b40978cde298c01c8a0d14e2025c24e870f04c6188c0ea8513077a2de4496852b1279025e5388139047e0b0404b818681ab037c12b85d8819f29c41b2841114ae125c2ad8359137e322411c40c98c8a018a05ec2290f2213e205dca7113fa1ea409c84b8814f29ac11d842c811b091c0e3403594da05ac0a981d9011e379c4e98c2d1bfe310c0c181a6804b29b45078bcf18ba145443e8155006a0b8c31982ae800f154c0208007069629cc53080a3004a02ec30185dd019e1c8c0468a67037e08b414f85f7014e298400380bb004a02345338a73053e033c02085dd0c06028c1a586f9051a16344ce84e301aa1234243820f03fe00a44708281017a030c06440d5933a163437c8a7308e60a7c0df85dd0caa09045a088c104620a243c585310f422ca4304891d18ed029e5318217007200c452488e1050204cc09e849d03d222a400b80d501b20b5a046c041000e298401280bb002a033c39185dd14e6180c051834b0cbe1c442bd814514c6085c01c821900622ebc64080fd194212945dc88e10202029c5248c7702662cc424e801704da0374210848d018608bc04683ff031103760808103014629cc22c846b196e1cd406e80e105a105164ce821481ff02a405e40cf8082001c01280bb0bba29cc24080f914ce298c37c858d133a29bc2bd899f18ee123a05dca6b0bba1fac535879b139a0094003848114ce15ec1098a63001902d6485837e804b29840208007069629cc53880250bba271405a829f0bee033c14688ef109e02ec3d68a63101a171c18d821704220dac65540cf94c202d45398a71138a20dc5318423180e31da053c7110bba0d2c05d80cf014d02d600a8a670e2229c42ee89e30b4e29bc6638a3900422f243ac87da8097012c2aa402594e2154400a8a7114d62744530800714e601043cd8a6f086223343b3803d0aae18a402986db0b820a0c2aa8491004a067429c829f070a1b42012ca6b119a29c44e88a67198e19dc5fd85a70da61e7418085271792107a003c5530386001c539802508e617740df804114c208b40a28a63029210844e68a6b006202d414c86670af62e740a184bb11c20a0413783a0816b01045398007004a070c0a28149084200544e6814d1cf236b40768a6b0e5e298c53080310bee272c4dd8039042e31fc537815d181608b40518a591d1a31dc05a838311c2021407a80ff18ba0a2c64883f714da20245fc812102fe287c3958de70ab21d9423e87451bfa0c9c43b841b0616057c676819502e502d65378007038629840ae814514c601045398025029210844e68a6b0bee31dc01c8217014611cc058ca6d1012287c2ac85570eca2d1c3a28661033e0c9c1398b430162215405a8285115a041c1a687d0829b298c5308a6b006217dc11680a308e6)))) (q (q (ReplayFast.packedGroup 6 0x9d440a8b870ab21bc453080a50aae035c01688c30e32004c14f86e308aa0adc4208839108609ec003801b04c20fd430b83b90382239c25e82a500022734133827300ea1fdc0e3401b94c629ac495838f134e08d42768a7f0d521efc08280cd00762b6c306860f011a1902006c01b0bba00344e28551166231da006c00d003600fc39180370aa63a3404b803714d200345368003002a006c2a98a6114de3a34076872f007e1c8c6d688591922302c1fb86b714b237a46cb8d0d171e20ec6718c5f1766322c6658bf9066a04dc5008dfd18860e4470383c11c52022a04bcc7f00fb000c00a8c91181629a4076872f1b5a216453682291cf20fdc5308a591bd2365c6868bf90242332c62f8bb31c5201f2045c12b086d01f664d8c8b1b5a365c09b8a0118860e4409182dd168a0f7c17b820480df177426f85590aae1f8432b8c7705aa187c48e403f94c600bc01b8a7314e229a40068a6d0c06000c00a801b0aa629845378e8d1b2e03b46868c0b0d6e32441fb8a631076317c2cc8b8f0362163c6f482ad0df20a7c2ee834b0e4626742c68dad03d6267c50086450722018c5fb803f1cf201bc104403f9bd229a43978c4305ba298c37c84eb0bba16344ce899f0ee61104439819b07e2064c1ee8bcb198637f47034037806e226453740378006005400d800d14da00dc114804518fe37a46868c910aa6302c1fb86b714c229a4665806918be365c52c8bf9066a04dc156858f0e4636b450080ed0e5e21641c88e7918860b74220866b01f623e45068039069629c47468a6f0e8e0444671833b18c611345e5803f0892110c04c804b0e661e9403e403f9102224c00180150e4636b42a98a6114b2302c534872f1b2e32446868e29008e104c1fd8e9d1d3e0f7c4ff83c5078e25a401f404b912636b46658bf91b2e38a4023841313163a7474f83df13fe09e44b483a5076e0712022c66b0bba07dc1b1829d0c3e038c63b40378cd629bc088801b0006298c2ac855705ce09dc538800d03ee1c6c0218a690aa629842ee8473044a0d9c025401b803629ba017c5510115006e00d855314c1006e5348a6d001a0a440228a63047a095401c832d069600bc44c8a7302b6006c14f852f122a239c00e803709160acc10f854d00f62d8a01bc25514e6298c29788e7003a0a7c1c2891505c20b7c0ad8039052203c45b4841713da0c3418f8036812b29a41fe804d026a06b2045c3750aad020e41183ba808b00bc2a8855706e900be537800d14e229b4534832f05220d2c0228a7308e60ddc017848b090a020c536800d008a00bc00185c50df22e3c2c6855300ce2982041ca6300720ff411e832d0aa60b7c1708a61053e14bc02a88e706f6096404a804d061a0272033ca73090a122c538837708e629a4197829107b20fa44ce802909c6239c292801d01322aac0ab849c805f29c4539837708e629b40068a69065e0a441a580030bba160c2ce857f19a2103c1bc864d08ca00bc531858d133a1ccc37c811303d61bc42a986450e362984031800f06ae024c05d80c316ad0116335881d008a004c47c87fc808b19ac538881d06fa00342088a6d14d20cbc148855314c201145348a6d001a0a442ee82370ab208f42ab82e7012e0892022ca6301e20a7c088400d801a1c8c5354037813a087c2a6400d94de29b402280670aa229cc5358a6906961d9c466800d086218a414f803714d62a0c022403794c600e41fe8083047a0a9c1dc87a5052a12f41c288e70a8a245401b82030ce6022c5f14083886215443148a6b117e1d92033c66b008a0ae45374045808a1c8c5354045808a29cc5388a6914da0d2c03386e90652220c0d281c1097a1d44584865314c600ec2c6811312461482033ca6f14d229c40228a7314da000c00a855314c20a7c0588a6b1c5236ac6cb8d0d1922332c1e58c0b0d6e01a462f8bb303e21e6c4e68e7906ee3a341a58de90aae028c5318c7f00720ff40ad8c9b0552149439382550ff630bc48a8361188221b4228806714020e445a2805f034a197c23880b703ae02546718083061a0b747098b5d17960b3c6f48d970006005464883cb0d6e01a45348d0d193621b40338a6d05ba2d745e58a591b562fe45b1836f043e0c6458d898b08fe066424983f1038a114a02fca6b000627343cd8a6914c600e42928c2f0ff60d2c15482630e4e17745c38a6b0aa629843cd89cd014a156402f8657044626441ea86f113322e742c287190c3a07f40f28a150b5102c61f3857f0979028e535879b139a17ec2ac40978cd603ec0888a6d14d20fd40ef834b0652004c441837304ea239c53182950ea101d6273861d0d45011653580030e4628343358a6914da29bc2ac88cd103a17745c389cd0f360bac47c8c27001202942ab8a63073a264401c83fd15be09c40f2895f136a1ee4029875d02d21d9435182990b0a07f411184be808324542a64031988a0eec60d8c42804f29bc2cd8a6b119a0ce405a401d866629ca003c7030f01000e0018695000d00365308552800729bc0228041001a03e4018800701460294538866b17e60644533822d037e154c05e80030896238403a8085017e03d2001c0bd069a01041a58007004e0644533800d0bba028c40a8a0f0cd6294c02282170072032447c85530bee2fcc0df8a711742091439180f9014a0264001866b141e23e439188150df2) (q (ReplayFast.packedGroup 6 0x1044148817d03ee16344ce80630e36010c3488071078e02ea012cc7f012a283c33581b7101229a41488e9d1d3e1a7c012877b0786174c316826301ce010c4a081570466022204ac0950dea10646318b0f13160eb475183e307e207b42498dfd1121025e1138063036a022204ac64f188222c434d408f80060054648855318160fdc35b800d0e5629a4008872f1d1a29c40038de701da365c6868a63171e20ec0d88c5f055a1664055808f1c5200ac4118c43185a2d742f580950a8e37f44398e07161e319c1f683f103260eb41e4849300361c4a04ac0071bce365c0018a6901da343400a855318161adc64883f714c620ec62f8599001a1cac0088b8f03620ab4055872f14c2023c0158c43185a38a45ae85eb0df217747468e790ed226740f58bcb035210643228881161e018c4c58bf7039d023e0018a630df2154c53085dd001a20245388011082229a43358a0f03ee06dc1be80a50e36010c0478497019e018c4ba8c770c8a07d2047c46d0bba0892046cd0d07ee20ec62f82ad0ebe2fe457f402b90461e7a008c01114d617743f5401194de29a45388011011a00ac1fe8039000e003401bc80914d6309c45c85590aae177450f867d0cae00dc3b28b290b2a2d42046ca7306ee0a5414b83e7081d00de53588cd10121e6c4e682ab186230bc26082870a2a09a2011cc430682008c01b40759b5629ac6cb8a69000600546488d0d06760d6a01aca011bce00d46168c430682008c632404798fe000c00a8c9117f21c7c52c8d0d199604da01bc08f18c900ae537800d14c629ac00dc79b139a19f447588fd0ec900460068a6b14de002600185dd11f227343cd8991132619ac5c3817f102a00241ce862c800f006c2ee8007138a154459887a10ec9001e00d855314c200ac539829f0bba001c5348a7108e6011c333866916e62cc42108037052613fc4708dfd027e1bfc008403794d2006c02386690cce2dcc0338039000e0d2c3998dfd0023000c00a8c910036154c60580110036011c334866716e617743f08558802331fc53480470cd2199c5b9802b00ce343435b865f0546317c6cb816f1b5a2ecc0768599001a338c0038a6114de1cac7468a590e5e0d2c1d18b731b2e02942ac821b0cae11f45fc8ccb035e1b8437a8011079e074c19b8415078217ac01b40678bba298c3f08558808f00340038003002a006c2a98a6114e229bc0158a7314d2180c7468c9118160fdc52c85dd0e5e0d2c0768d971a1a2fe419a80470006006c037404794c631fc1148039024239e46658c5f0fd604dc2cc8dad0b1e280444b835d008e17bc03d832506461f446fe83c10882019c3d282930f8616fa033c003002a17743f5855314c229646058a690e5e0d2c6488d0d0e662b440d78c5d072621cc631819b082a10a2023c0031a1a00542a98a6114b2302c2ee8bf919220fdc0908c5f1b2e0cd45348ccb026e163c39782290fd636b450088971cf21bc43888ce30676318c19b82dd088237f420a8e0703ba38a40234037882a381c0ee8e29008d00ae006802b09b629ba015c00d102a0d24001866b003600345078a71036e001c2a98a6114de17745c3881514d20d2c301801d14c600e447c817f14a6170c3c4839d1456147c2ae84c3098a00ac11185ef00f60c8c3e889870f4a039c54a82e5093a1efc04c8105070202ca015c003002a006c2ee8007003a298c11487eb0aa629845348ccb1a1a31fc5fc8c0b14b223e40068a7114de170c671833b18c61e243358b8702fe20541ce84c5141e294c51584c31b2e36b46488335026e28041fb812118be163c07685991cf200e414f81b71d1a1cbc1a580a50aae086c45687a518ee1ccc2c28e290052153c6fe8443080100a647c85dd0fd629a401c8a710aa629841a580e70fda02640548029002e05ec031401d8006011200dc01b0aa6298200dc00714d20a440158039065a0b8416f800d047a0c8c188832104aa006c1a5852f0d2a29cc14f815b11ce2da400e848b05662c0c04e8227043e0252015ca63005e006e00d80370aa600ac5304037806e000c00d800714c62e3c2e2858d0df2019c0038a7114de006c5398a6914c6163437c85c506ee11cc197800d071233242ce8611081e1fe408986af06260c841dc899d030a178c1248395133e090c05d403794c2154a00dc00714e21044534832f05220034335881506fa006c2a98a6114de155c2ac829b05e20a7c078401b800619ac0038a71082229a4148834b001a298c2e281f70e36010c1a8846d01b20892003c00714d60034619400794d6006c0038a610aa5006e2ee87ea800f006c003802b801a29c4539829f006e0ddc2398a69069600ac14a8297097a0f6c1f288e7027e063c05b86ff09660c9401f402b94e60034538829f006e122c1bb847302b629a401c834b047a1c74196825506420c44191891504b2070447380930056031c4ef8017043e040c06181390752045420481ef090500fe05289de806f29cc1bb8a690b3a15fc19084bd0479006e2ee800d102a000c3358a0f14a623e4535817f170e09ac4c98a6f14d600340a8851e800f001c5318a6b001a29bc4048423184e20f40a5400794e2001c531800d00361ba40d281cb0145006e531858d001a287c53589cd0f362674174825f11fa1d92003ca630b1a003450f80030df217145358a69069619ac2a980fb0bc2) (ReplayFast.packedGroup 6 0x1774535879b14de23342ac85570cae09ac4c989991542309c48a807307fa19ac5068a53170e017c28f83e1097a09c414c813f0a8a0e343b2405380a60a5c1f388e70481014e026800705f60bf45348a6b14de15642ab8657122a01cc1fe805f047a199c0c6403d94e2158c01e85510ece22643028053029611ec0b48263070a239c1cb83e708b101ce53589cd0f36155c2fd855880d7298c3cd89cd05d223f447d8764809b298c53589cd0f36155c2ac85fa8093332c19d40478a5e29a41fe803905220bf41a582fb047a127c196891506060bfc16f82e1013a04c4026400f94c629a41488a7106ee11cc4ce845d09c6069447387330092003c02880ba8083330c6fe8e06800f001c53388710bba011c4e287f1000600540038a67171e298c32f85dd008e27140358a6d14d21c4454887ab13c6169c378804100720a440398a6e80d7154c530800714ce21c42ee806b0fe1011e001800714ce29a45c78a630072197c2ee8cdd0e22042c2ac88710de21bec023807b01021774052857b143e1fc432b8b5501a2272c3a28327080e29ba040c0030aa629840038a670e22177432f86f1008229a41a585ef064601fe3e8821480f7000c534800714ce2e3c53180390cbe177466e871102161564438855314c21bc437d804700d61774052857b143e195c5aa837101a21d141938a6f00f30e1c2ae40479d1a000c6868007002a32445338b8f010e150432e8c5f1b2e1cb42a98ce10cbe17745fc8a6114b2119c4f4858f14d203b42cc8c0b0e22298c3788041014a31fc3978a6d1bd20d2c114806b01fa17bc0158e7919961fac10a83f91b5a1f445e28a0104b60c3c44f8c63072206bc70982dd1126079c23f8441008e330c633406b8006001c5338b8f00821c4432f8a690de233742f7807b00f20f5a020c00714ce000c00a8a6b0082197c2ee871113c61e6c37886fb00d629ba039c59f101214ec2608687039901ae53589d114ce169c388865f0a7610fc0534041800e299c535804110e215645aa867d14dd010653589cd0bba010466f8c6914da29a4001800714ce2e3c53180390e22197c3788223014a22a41a58295052e2b2c5348003000e299c5c78a63007202940358b3b14e2197c53684a5097e24545b6829902c601cc58989e5012215343b28081150a042415e81d7021e03a4232807f074d0106001800714ce02945c787110bba197c378822310e2156453587eb16aa00040208a6d0cfa29ba020ca6914c600e411e832d094a2eb428d804080c3299c3888cc70c6a1302015cd0d17f202ba006c5570ab2154436d400794de001c0068551190a1d92012cc2911cd008e0c983f08037302c6488d0d036200aa008cc9b026e28040114007800e379c6cb800314d203b468680151922006c2a98c0b07ee1adc012884b18be1664006801114c229bc395806117f229646658335026e0ab405585dd0e5e3a343f58dad1402310c61681da80c3006c03086670cd22dcc0334061800601bc531402594d2006c006800714e200445378061049e20240128403141e19ac0db8be914ae0212047c003002a324419a8a6114b2302c6868ccb026d0216404800317d217743358b87141e154c530817f11f2294c3c4839d145615742e984c304c61d1449287c10cb6263443784fd0a261e945b986a30532187c49e809301a61bc2030c00d000e379c008801b000600542a98a6114de1cac404802519222fe419a85dd0cd62e1c5078c0b0d6e2964534872f1d1a03b46cb8d0d1cf21fac037817f11f2294c0c88dad18fe1e241ce8a2b19c6047c42c8bb30a3e1574261834719160e7c34d87c110161454500864b18861bd46168c630882224c6618bcb008e37f4448404783c6262c13c81c51c52124a012c003008a298a00dca6f14e200442088a690522154c530808f0a5e0094539837708e6006c34c824f14ae103c47384b309160fa412c8ccf08be0154049808500c203d4142809701b1006e0018015001a29a4008855314c200945398bf91c5229c42398377011e324460583f714b2177439582910e5e3a340038de701da365c6868e79008e37f47468a690022000c00a855314c200947148e791922365c00680071bce1cbc52c8c0b0d6e02340768d0d07ee20ec62f85990e562fe419a875f0b1e0e7c5a28a71003636b45008c43185a2d745e588810dce2e3c671899d0b1a287c7038b0f131606641f88193075a0fcc74e81c500a2124c370889118c62f1466583f8808f31fc023812118be166415680ab168a02246d68a01188637f404ac17f10122fe47148553181617743958d0d13a62d745e588811c0e2c3c4c5819907e2064c1d683f307be1dec34081c50926224463186f519c60e1c438810b015a18b2044c8090cfa1d946138667115e2e7415d85b4804b023c2a9800d10120044538866b141e06dc1be80250112298434c8a57096629a4538824f0a5e1044148801306f2239c042809f144e018407a828501b208cc04b4089893213d44888764804b000c00a8c910aa62fe419a85dd0cd62e1c006880914e20df4507808f18161adc5308a590e5629a4008872f1d1a001c6f380ed1b2e343473c88f914a60024088817f03220e745158dad0dce004c67182a310b218dc714834718be202c5d982ad14020e7c6218b45185a2d745e58881004a23e45388003141e19ac0db855314c2))) (q (q (ReplayFast.packedGroup 6 0xc00a8c910aa62fe419a8a6901da009c39787231b5a216460583f70d6e298452c8e291b2e343435080291c5202343af8426805331fc0908c5f1766322c4e98437161e381c6658010803b00143958003002a32442a9800715422fe419a817f143e29a407680270e5e00243918dad10b2003c01c8a7108e6302c35b8a6114b238a474685dd1b2e34343358447089610cc227804511f203142de839d170e088463f87891456338c08f862d0a3e119c5d987a50f461e8415a880b014a155c50086a3112e0d740a1893d03c204a401a81b30dea318c1658dfd0342010470385eb161e319c44083fb092622446f3834b05fa1ccc0144005804e0024391800f0aa63a3400e8c7f00fa000c00a8c910aa6302c00e8c7f1936001c5368dfd001e009c1148e7914e229845378de914d203b439780090e4636b442c84730d6e29647148e8d1b2e343433584470896113c50685bd01322fe4671811f199600145d9833f00220cec1568a01168a0b74703812b18c62d7463383bf1716012a00eca6d1bfa000c00a8553004e29bc6f48a6901da1cbc00487231b5a216400780391922302c1fb86b71c523a346cb8d0d0ede2e3c41d801d19c6317c5d98c8b076a2fe419a8ccb0316312450083410782381c045400994d2003c01c8a7108e6000c00a8c910aa6302c1fb8a6114b2001c5508e291d1a009c39785dd01da365c686829108220ddc00d8a6d1bce2fe4004803718fe048462f859914de37f4395808900921a846d686e71cf20cac5d9808f0d8e00ac50084b313a6310c5ae8e070bd62c3c4398c6707da0fc40c983ad0792124c4488c63007a338c32f855910e23374052819f16a901266cb800314d203b46868015000e009c2a98a61001e29c42088377003629b45fc8a591922302c1fb803718fe048462f85990012379c14884731c523a3439785dd0e5602246d68bb300560e7c5a28dfd012a332c008403d98fe000c00a8d0d009100de0048003002a32442a98007004e29840078a7108220ddc00d8a6d17f20cd46f38a6907fa0a4401c847318160fdc35b8a591c523a3439785dd01da365c6868b8f107602343af8c5f0b32013c36385470d3212cc5378dfd0e5602241da89d31b5a2d7450085eb188621cc7038b0f18ce0fb41f88193075a0f24249889118c600dc24283e909161114667803d009a02e406d8c39049a0f440fc8496806f000c00a876f004e29a46488d0d0e96332c0be8036809f29bc6fe8e8d1c5239e453480270e5e365c00180ed1a1a0054648855318160fdc35b883b18be16640038a6114b2003c538841106ee006c5368de7011a2fe419a875f0b1e1cac1cf8b450522177423980891b5a280462181a100822f2c44086e7171e338c2c6899d0012287c7038b0f131606641f88193075a0fcc74e81c500a2124c370889118c62f1466583f8809b0154049805709a100f600180150ede302c530802714d232446868181199600de0318076806b08cc1ab4009800e009c001855314c2003c538841106ee006c5368a1f14d20a4423985dd0cd6111c06f844f01e20174537805900ae00242de86e7013212cc07a805309a1006e2978a6905220bf417d815b01e2239c2458046801f298c001804d000600542ee8a63133a1be42c6899f004e154c5308a6903d619140318bf71d1a1cbc6cb80ed1a1a324460583f70d6e20ec62f859909d600d40ec8b8f0362163c003801b112e0e7c5bb803b143e00dc0078de71886068402085eb10e6208c714806b18c610646fe8891161e124c633803c809b01bc333866916e6019a01ec3c90045003e534829106960bec182811705520f64007403780062e3c37c8a7108e6154c5308027000e29a4335844b089e143c02282eb01321c6c1488411008601c201ac003002a1774531899d0df216344cf80270aa6298453481eb0c8a018c5fb8b77007613ac6cb80ed1a1a324460583f70d6e20ec62f8599171e06c47148e8d14da37a453782ad1bfa1dcc1da89d316ba17ac439801d006a381c58781dd18ce0a441f6811707e239e413240358aa6020a00eca710006154c530802714da001c5678a6906962e3c239844b089e007411b8275014a0264542804f0199009e013872314d5009e66f8a6f004e29b40018015006a001c53589cd0bba299c085822b0cbe1c4437886fb00c220643cd88cd0ab221c40e480a7058a1d7407240278006005401a8a670e22197c534804d007229ac4e685dd000e2a84537879b070e156466e88710de2080466382b10af6042c01380a51152128432b86fb014e0a1c577810506e2150a01ac035000e29cc4138348806b00f45368a6b006a30ca011c3ed075a008a01aca6f006e0f9c01e8a6d000e287c71483eb000600546488d97009a36ac686807318fe154c5308a5918160fdc5358bf90242317c5d98de7005603b42cc87c91d1a20643958c27015602941a688b7199604dc0088035008217ac03a8a6b007a0024536407580f6338c03a8893161e319c44080f3092637f4448407b94d623343cd8a69009a00e40018015139a177432f838719ba0724053810d18f6046a01bca6f14d201341fe8039007a00dc536405f8cbe3372029c22303e500f60268a6b139a17740038a6906962a8417e82fb14de1e6c2ab80a50ab2195c135803d000e0bec17e8a6900a611cc1bb804d000e0bec17e8a690006) (ReplayFast.packedGroup 6 0x154c5308711000e02945d78c7f068634345fc82c300163244103865d18be1cb452c8ce118160d1c4f485d70ab20e1c43880050f221bc437d86f714e20ddc7468e29198e03dc32b819116aa15ec1588dad0f5e265440d802f198203ac006800f0fea311400d8391002e028400882cb1bfa381c20a8b0f0762319c0d180230792124c4488de905a618b443188650025005e00180150002299c5c78c7f17f2154c5308a59181634346708c910cbe1c4443885590562001432b87af001e1fd453186f10dee1bec3c88cdd000e02945d78b55103600341c3899501d61d0c07b8dad0322266c1a182c30016081c32e8c5f0e5a0d1c4f485d71c5239e400b8de9116a287c0b6806d018231342508850802f3a3409380ab168a21cc01882dd16ba2f2c011898b161e37f470340138d8a152a008cbf919960472007ca67194a27ec231400d9562006462e40098df6299c3888a6d0aba141c3a082c50d0e1a244904007800600040028a6b14ce1c4432f85dd139a042c37886fb0ab2155c53588cd0f0e331c533865f085e1c8419c85270d8628a45cc85230f9d000600280010f2217740d5819711fa1d92000c0010aa62982000ca6f0bba001400085510b721d92000c00114da00140018007063a20243a78507001222d44a284fd014a156400686c70d3212cc3c882d31336195c42a80cb07de088c59486f0801b15643a782d30cae204442a85850d6900262ee8005000229ac18e855901ed00062ee80050aae156400e800f004a14bc14f8a7100120094538841108e6000c0528553000a0a7c007852f070a009c00087910009000600083590ab600344638b2b00b615642ab866b118600b45c389950a3d003600f848b002e0a6409f8765071a00ba000c02514e210442398559000a0a7c007852f070a00343338b290002227409f838d005d00360018025001e001c14f852f070a29c42398029003e122c0138dad199615642ab80a502b61bc426f8b8718fe00343148299113a05040a18b9c801b000c0028223175e016c73c80150aa62fe40b38c91066a34346058a59026e081c161806918be175c7468a711c5237f44568847003222d405d8c5d1bd2030c0938649076a36545a2801110e6381c16e8b5d0cae1ebc4ca8bcb139603ac5e88022801300340098008802f29c42088473053e14bc1c2815b113a1dc4177849f04a62ce43d48b8305b2046400b828515360d14184809c8053000c002805b0ab2155c335881d141a230c01686f1170e22b44238019073a28ac4598b3b14fe02ec4fa89a512621de42c287430ec9009e00285590aae03da012c00514d6155c2ac80f6803b154431c400f800a000c53185c5000e1be437886670cd217b40078a630b8a11d45368809116a1be445688cf0372268c0a3876515d606f419e400f801e000c53185c5000e1be43788669000a156404d401b988a006a007c003000a298c2e280070df21bc40d2866b0cce19a400e800f06da29c4208845d0dd20f9c1f48765014a11cc00286ed005e00ec1c6813f1976127a007c5ed14c6171402d812f135e1634314828303d61d0c321863f0bf6195c4e5827d001d0076001800514c6171437c86f10cce19a453588cd0bda298c37c85c5025e16343148283115a1d743ab8544800f001442780068037225c60d81d2801b003417d849f122a333a003c00714dd002600482fb089e006a004c4730c2e17c4004401b824a127a003c7190e1a2c1c002805b0f22266c0198a7106ee001c002801d0a5e11cc00d849f053204fc42b8273005d006e0038a71000a006c00e801f07ce14bc4cd87910052009440d881f005500960028a7106ee001c00e801b003e0fa4297829f08e600941ac8026804b266c3c8805b08220ddc23987190e1a2c1c45685570ab21b7c45986571322265430f8a7f173a28543b280250e861e5424a8488806729b429a831d101218b401588fb132900be2ab85590eca195c3a1879480572c1c2ac86df0eca195c5ce861f132100a600486e8804f00144cd8791160e1c5c38d80a50aae156436f80430ab6195c05d89f513221de430f87430065007e14f852f14e20ddc239845d038217c4473849f05de0a94129859d17060c7c18b84b3007d00764cd8791160e298c09781eb0c1e17ec2ab401b8f22016c38c870d160e19ac40e88f9073a2654007c4c504190036374858900130da4473400794d627340028b070f5e23f447d8764800b001c002800d14de00542ee8005138a002453388710cbe15642e087110a6d0036539866b104e1964537400994de0014006855314c2001c0048027001e29b400285510275003e29782fd05f6056c1c288e7008e105c00d4009800a00bc5314005800a001c5398827069100160028a67000629a45c78a6300721774388865f0de21bec11180a5021621c42ac8007154215ec5aa865706e2002400185dd0e22197c3788223171e298c01380a50aa629840038a6906960bf42f7821b06060f5c03f400994de29b450f874500f20c9a002ca6f000600546488553000e00145fc833514d203b4013872f00121c8c6d68859001e302c1fb86b714c229647148e8d0bba365c686872b003a00a46f38229060e39e46fe8b631996017c034813719c6317c2c78a0107f20e8c44b83c1003e10dc74e8e9f161e25a444781651c0d00a600e80050012003c7468dfd0e56)) (q (ReplayFast.packedGroup 2 0x453387110cbe001466380070b4e28e433b853b06721c4432f85dd13c62d34378855900421a142e0814f0e7a1e52003c00500121774003400990e215643c885dd1119001e000800314ce1c4432f80050de21bdc3c88871070e15640038a6d1012002432b8994800f000c0008a670cbe00545c78a6319ba) (ReplayFast.packedGroup 0 0xc0008a64800729bc0328a648003297c5378003002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008000000080080001800000000000000044000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008000000080080001800000000000000044000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008000000080080001800000000000000044000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 90, 155, 156, 175, 187, 219, 229, 235, 250] 0x400082008000000080080001800000000000000044000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
