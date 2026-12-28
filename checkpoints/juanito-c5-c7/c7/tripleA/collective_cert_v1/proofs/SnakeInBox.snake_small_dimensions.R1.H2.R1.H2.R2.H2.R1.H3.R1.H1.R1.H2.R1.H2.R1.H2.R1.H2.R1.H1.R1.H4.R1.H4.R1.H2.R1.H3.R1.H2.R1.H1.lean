import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleACollective
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1c237c6b85f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xca12422805) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x122814)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x42004)) (.fork (leaf 0x1622a452829) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe1dbc24e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a27446885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15229451885) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xd95ab248)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11e88c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12223c0880f)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0xee5d5254)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 14 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ca38c51863)) (.fork (leaf 0x1922a44c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c230450899) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd4da2246)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1f21e434839) (leaf 0xe7dc838e)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a625c4a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb0559232)) (leaf 0x1722a44c839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15229c51887) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdd5b3364)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023e47b879)) (.fork (leaf 0x1422744d88d) (leaf 0x139842))) (.fork (.fork (leaf 0xda19431825) (leaf 0x120810)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x720d414825)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf3de0258)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(prev h 15 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 0 1 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 19 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1c237c688a1)) (.fork (leaf 0x13222443885) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0x1d638c35863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xd259d338)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c49887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb956b2d4)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x6604c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xe55c3250)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2444780f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1a2334648c5)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e21c436869) (leaf 0xdb5af35c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1762744d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc4581300)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0xf0dda3b2)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 15 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(prev h 18 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b4548a5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1c62cc538a3) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x124818)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1422644b889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbe57523a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x3a05406805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x102a03) (leaf 0xeb5cf252)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d638c658ab)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11a884)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023fc708c1)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1ba2744a88d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x121812)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x820f41c835)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872))) (.fork (.fork (leaf 0x116a2b) (leaf 0xf5de4258)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(conC h 10 (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe37c6785f)) (.fork (leaf 0x18e23c43883) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2d452895) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xd159b244)) (leaf 0x3883906a0cc18a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225442815) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x60040)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1458da))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe3dc024e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d239c648a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x104e02262))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1822fc5e8bb)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2a452885) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x12581a)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc357f2fc)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0xefdd8256)) (leaf 0x1f23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13623c4688b) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1822e450899)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c629c528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023c474871)) (.fork (leaf 0x16e25c43817) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2a04c02803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xe95cb252)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a626c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xdedb624c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d46c879)) (.fork (leaf 0x1ba2744d88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xe21a418829)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x12621c42883) (leaf 0xf4de2258)) (leaf 0x1fa3846e8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 16 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x20238450861)) (.fork (leaf 0x13222442809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424847) (leaf 0x19a31446885)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c22844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x123896)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11c888)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7f07e)) (.fork (leaf 0x1762b45582b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xe6dc6250)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023f47c8f5)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xdc5b1360)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc6d8630a)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c454891) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0xf1ddc3b6)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 15 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(prev h 18 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744688b) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1e23a4588a9)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xd85a9248)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc057923a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e21c07807)) (.fork (leaf 0x1da2b45288d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0xecdd2254)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a25449885) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc216424819) (leaf 0xb4d622c2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22e4548a7) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe0dba24c)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xcdd94242)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16a2cc52895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0xf6de625a)) (leaf 0x1fa3744e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 20 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe21b42884d)) (.fork (leaf 0x17a2d44a835) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xd0599244)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16a2644a885) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11b886)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x5b036)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b446885) (leaf 0x131832))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1f23dc5c8b7)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a29451885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0xd9dac248)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xc257d23c)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x15e23c1780f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12b826)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 9 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 5 2 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ce38c51863)) (.fork (leaf 0x19226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1722d44c895)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23b474871)) (.fork (leaf 0x1ae2644b817) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbc5712e0)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1298a2)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb155b2b4)) (leaf 0x1f22e44c839))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12689c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ba2744d895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc958b240)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x15229c14827)) (.fork (leaf 0x1161b1) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf45e1258)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c237450861)) (.fork (leaf 0x15226444885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x15229444885)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744c891) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd2d9e33a)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13225c49817) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xba56d2d8)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf3)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0xe5dc4386)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19e23c4580f) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fa3b46e8cd)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ca2a452885) (leaf 0x140850))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xdbdb035e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1141f7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11de34466))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc5d84306)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x820e410819)) (.fork (leaf 0x1822c456891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0xf15db3b4)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 18 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19a23445885) (leaf 0x130830))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1722dc548a7)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1b22644b889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x10a139) (leaf 0x9a11406805)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x10817b) (leaf 0x12a8a4)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225449885) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb4561234)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10c175) (leaf 0xe05b924c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xccd92242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x820fc1c837)) (.fork (leaf 0x1762dc59833) (leaf 0x152874))) (.fork (.fork (leaf 0x14a25446885) (leaf 0x12d82a)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 8 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x116a2b)) (.fork (leaf 0x18e25c47887) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd1d9c336)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1aa2744a885) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb85692d0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc3)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x106a0b) (leaf 0x128820)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11718d) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023f4608bd)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x15a2a452825) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xdadae24a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc3d802fe)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x720d40c815)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0xf05d93b0)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 12 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 18 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ea394718a5)) (.fork (leaf 0x19623c4688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23645c899)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f46e87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13225c4a889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11d80a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x9211404805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xea5cd252)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb355f2bc)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b724c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x2023e474879)) (.fork (leaf 0x1422744681d) (leaf 0x13a844))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xcb58f240)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xe21b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x12621441803) (leaf 0xf55e3258)) (leaf 0x1fa3846e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ce39471863)) (.fork (leaf 0x15222442809) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1822844c891) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xd45a1246)) (leaf 0x1a2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ae2644b887) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbb56f238)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a42c839) (leaf 0xe75c738c)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1f23a464869)) (.fork (leaf 0x1622844888f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x119802)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdcdb2362)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc7d8830e)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x10113f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c454831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12c828)) (leaf 0x1fa3846e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 28] (by decide)),(prev h 15 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004804) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1822f4588ad)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xd8daa248)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e22c0780b)) (.fork (leaf 0x1da2b44682d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0xed5d3254)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a2644a885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb5d642c6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e4788c1)) (.fork (leaf 0x1622a452889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12781e)) (leaf 0x1151d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xced96242)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xc216428849)) (.fork (leaf 0x1ea2d459895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0xf75e73cc)) (leaf 0x1c237c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [2, 8, 12, 20, 36, 68] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x12e23c44887) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc21742884d)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x122894)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a2644a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x4e01c)) (.fork (leaf 0x1d22e4588a9) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xe25bd24e)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13a2344280d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fa3d45e8b5)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a29451885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd95ab354)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc1d7c23c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0xeedd63aa)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 11 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1422744c895)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1822844c821) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xd4da2342)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc58871)) (.fork (leaf 0x16e2644b817) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbc571238)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762ac4582b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x129822)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb0d5a2b2)) (leaf 0x1f22e454839))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15229c51827) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12681c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea19431845) (leaf 0x120890)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x7a0d416825)) (.fork (leaf 0x1131b1) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf3de03be)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 10 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 3 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [84, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c237468861)) (.fork (leaf 0x15226444887) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x10c145) (leaf 0x13225444885)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1c22844f899) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xd2d9e244)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb9d6c2d6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x73)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21dc34839) (leaf 0xe5dc4250)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394648a9)) (.fork (leaf 0x11e22c4380f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1f23a46c8c9)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16a2a452825) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1e21c436851) (leaf 0xdbdb024a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x10d1f7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4d82302)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x13225c0c817)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0xf15db256)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 28] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722d4548a5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c629c51883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1b22844c897) (leaf 0x11662526c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xbed7623a)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x5a09406805)) (.fork (leaf 0x17a2c45682d) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x104a07) (leaf 0x12a824)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2644a893) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb3d60234)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x143856))) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdfdb836e)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x13a2544681d) (leaf 0x125643274))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x121892)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf21d41c835)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x18a23444885) (leaf 0xf5de43c6)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(prev h 19 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x14e25c47887) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2944a835) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd1d9c244)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10f617268))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb8569236)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x101177) (leaf 0xe45c124e)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23c4748e5)) (.fork (leaf 0x10e18d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fa3ec5e8bb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x12589a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc3d8023c)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1a624c29813)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0xf05d9256)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 58 0 0 (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1da394718c5)) (.fork (leaf 0x15623c4688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1c236450899)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e234458871)) (.fork (leaf 0x1422644b895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbdd742e6)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x10a20c02803)) (.fork (leaf 0x1622b45582d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xe9dcc252)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a625c49883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16e2a453827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xdedb636a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023e4748d9)) (.fork (leaf 0x1422744a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xcad8e240)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x14624c42883) (leaf 0xf4de23c2)) (leaf 0x1fa3846e89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 16 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1922a444885) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1722a44c889)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744c821) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd3da0246)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2644b887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbad6e238)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21d42c839) (leaf 0xe75c7250)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x12223c46889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7c8f7)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdcdb224a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17626c4981b) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc758730c)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xc21741081d)) (.fork (leaf 0x1e2304588a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf25dd3b8)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 10 2 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 15 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(prev h 18 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23a45c8a9)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xd85a9350)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b22644a889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1322240c809)) (.fork (leaf 0x15a2944682d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0xecdd23a2)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xb55632c4)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023f4708c1)) (.fork (leaf 0x1d22a453889) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe0dba372)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xce595242)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x19231c24847)) (.fork (leaf 0x16a2cc52835) (leaf 0x153876))) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0xf75e725a)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 1 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 20 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x14e23c43883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2644a885) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb7567236)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x5d03a)) (.fork (leaf 0x1622a444829) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xe35bf24e)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3dc5f8b7)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0xd9dac356)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605009912c25044018) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc216428821) (leaf 0xc2d7e23c)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x19e23c2780f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x12b8a6)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 11 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11e23445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1722dc4c897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1141a1) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23b458871)) (.fork (leaf 0x16e27c4b817) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1201c02803)) (.fork (leaf 0x1622b4558a5) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xe8dca252)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb1d5c2b6)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e2a453887) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xde5b524c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23d474879)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc9d8c240)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x820e418829)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf45e13c0)) (leaf 0x1fa3846e8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1c234450861)) (.fork (leaf 0x19226444885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13a25446885)) (.fork (leaf 0x16e2cc53897) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844e899) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x123816)) (leaf 0x38c3986b0ce18e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11c808)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xe65c5250)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x19e23c4380f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023e4788e9)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e21c434851) (leaf 0xdc5b124a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1161f7)) (.fork (leaf 0x1762744d81b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc6585308)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x14226410819)) (.fork (leaf 0x1e2304588ad) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0xf1ddc256)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 15 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1822e4588a9)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xd7da834e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10c15f) (leaf 0xbfd7823a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x6a0940a805)) (.fork (leaf 0x1622b44682d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0xec5d1254)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10c611420))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xb45612c0)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe05b9370)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ba2744681d) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xcd593242)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2cc51893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x12d8aa)) (leaf 0x1fa3746685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 1 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x18e29c47887) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x107169) (leaf 0xd259d244)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x1fa3b45686d)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb8d6a2d2)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x64048)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1288a0)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12223c4580f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc608bf)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16a2a452885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21b434851) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x138840))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc458123c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1322540c815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0xf0dda256)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 9 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 18 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17a2ec4e89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c62ac538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1b22644b895) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11d88a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11221404805)) (.fork (leaf 0x1da2b45588d) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xeadce252)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11a804)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc788c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xdf5b736c)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcbd90240)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x114a27) (leaf 0xf55e33c4)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(conC h 9 (by decide)),(prev h 19 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1d639471863)) (.fork (leaf 0x15226448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1d232454889)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c22844c891) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd45a1340)) (leaf 0x1d2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x114a27)) (.fork (leaf 0x13225c43817) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbbd70238)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762ac5182b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1f21e434859) (leaf 0xe7dc8250)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a454869)) (.fork (leaf 0x1a22844888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x119882)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdd5b324a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1422744d895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc8589310)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1c628c31823)) (.fork (leaf 0x1e22c454891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf35df258)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 3 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 3 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 15 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 19 2 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a27446885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1fa3b45e8ad)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xd8daa352)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11e80c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0xeddd4254)) (leaf 0x1f23846c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb65652c8)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x12789e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xcf597242)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xe21a428849)) (.fork (leaf 0x1ea2d459835) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0xf7de825a)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cdc5624f659e6e2b0a78ecf1d15653d8e78e8ab09e573cac5444f619e562a1a78bcf1714ed3d7e78b8a749ebb386c5304f5b932a23427acc98d0e2d3d5e4c983ae9eab264c1d64f539302007c4d380209ea31bb44c44f4f805226027a6c243065605441ad4f4b932e193c45988f89e933cec03d84bf082e26027a3c9970caa3d1645988f09e870b2472c82cc9e8326344c08991040e1c2279fc5630ada3bb279cc33706763baa77ccd491df2352a716cc251dee309a793cf2316ba3c9c7164f239e3e3c8c79c4f279e463c9c5954f1f9e7a3c7c5844f239e3e3c8c5864f3d96022c0c79dcf3b0906260a79dc07d0912260279ccb27167a2cfc7908b209e3f3c7c78c8af89e3f3c7c7188ae89e3f3c6c78f8ad89e373cdc78d8ac69e6f2afc5608f3180c2260c221805d13013ca67968f2917613cb65d18efd17493ca67948f271e462e7c5c78f351e5a2d045948b2b16322c2c2558b029e5b3bd47948f1b1e3e38c47918f19173e3cd45d08b891e662dd45ad8f2d158e2b647988ae915f22c3279acb8f171a275c5984f33971e2e345b189dd16c93cc678d8f1f1c623c645c78b8d16b62d745a48b4b167a2c9c7968ac715b22ba457c8b0916022c0c04f84df13053cb65a58b49171e2e3455f8ac1014213844c14f299dea3ca45c54ef596fa3bd45bf4f299e523c8c7938b7916f62d8c5b28f2d16162cac7168b5b1e5f2d244ec8b4a9c5b38b45a04f2d96ca2d8c58089d116053c9e7918f2716213c8e7918f1915f53c8e7918e3115d53c8e78f8f2315b53ca678d8f289e3f3c6c78f8ac89e373c6c78e8ab49e373c6c7958f17153e2a8454b8a99151229d453789af14e13ca67948f1f1e463c9c78c8e3116c238b45a08b5f16962d245648adb15d62bec5888b2b16162c345808b0315f22ba456c8ac7157e2b0405184e3130538b67938f1b1e3a3c7c7918e311e323c847168f25161e2a7c5948ab516862b245928adb16162bac57d4f279e4e3c6457e4f279e4e38c45764f279e463c9c56e4f239e3e3c8c5664f1f9e3e3c7455b4f1f9e363c7c5524f1b9e563c6c5454f2b95063bbc5424f259e4a2cc2794cf291e3238c47938f231e3a3c7c5a28b4716623c845948e2d161e2bf45768add159a2adc5518f25952e26ec54c4e2d96622c044e78b029e432cc458b89d316313ca67948f231e4e3c647188f1d1e362cb45978b1716323c8455b8acd15ba2bb457e8b0f16222c0c57d8aeb15b62b2455a8e2d15162a7c2568a989c5b2a0c7168a849e433c7c78d8aa3154a2a645458e7f15093ca67948f191c623c9c7918f1d1e3e3c6c78b8b13162a2c0457e8aed15ba2b2c5668abf156e2a8c5528a97151a00745378a749e473c747918ab89e3b2ab47788aae9e533c647948afe9e332bc477d8af29e5338c47948aee9c632b847798ae29e533c9c7948ade9e4f3c9c7918acf15a22afc55c8aad1c622aba794cf291e4e2b4a794cf291e322af2794cf291e3a2aaa794cf291e422a52794cf291e4a2a02794ce271c4a29b2793cf191e462aea78ccf1d1e322aa278ecf211e3a2a4a790cf251e4229fa792ce251c4629aa791cf191e3e2a9a78ccf1d1e322a4278ecf211e3a29f2790ce231c4229a278fcf191e362a3a78ccf1d1e3229ea78ece211c3e299a78dcf191e2e29e278cce1f1c3a299278bce1d1c36298a78acdf3132637c2785cf0b19d53c4e7858ce89e233c2c6734f0f9e163392786cce31e17262c6704f09801228440054f078012283c0054f05801228340054f03800a282c0034f01800a28240034eff800a281c0034efd8012277c0054efb800a272c0034ef98002271c0014ef7800227140014ef58002270c0014ef3800227040014ef1800226f40014eef800226e40014eed932a26344d24eeb9326262c4d14ee9931a26544d04ee79316264c4cf4ee590e2002a771c86b00153b86434800a9dbf218c0054edd907e002a76dc83d00153b6641d800a9daf20dc0054ed5906a002a769c83300153b46416800a9d9f1f5c0034ecd8fa6001a765c7cf000d3b263e680069d8f1f2c0034ec58f4e001a761c7a5000d3b063d180069d7f1e740034ebd8f36001a75dc799000d3ae63c780069d6f1e240034eb58ec2000a759c75900053ac6299800a9d5f14c40054ead8a5e002a755c52d00153aa6295800a9d4f14a40054ea58a16000a751c46d000d3a8623580069d3f11a40034e9d88c2001a74dc45b00053a66001845900013a5e001845700013a56001845500013a4e001845300013a46001845100013a3e001844f00013a3621880029d1710b40014e898856000a743c42900053a1620780029d0710340014e818816000a73fc403000539f618e80089cf70c6c0044e79862e002273bc313001139d617a80089ce70bbc0044e7185d60022737c2df001139b616d80089cd7002416a800a9cd30a2c0024e6785120012732c2870009398e13380049cc309940024e5f84c6001272ec2610009396e12f80049cb309740024e5784b2001272ac2570009394e0028253000d39460028251000d393e11b80009c9b051c0004e4b81ba0022724c0db0011391e06c80089c8b035c0044e4381860002720c0bf000138fe03680049c7b01ac0024e3b80d2001271cc067000938de03280049c6b013c0004e33809a0002718c049000138be02380009c5b00b40004e2b8056) (ReplayFast.packedGroup 6 0x382a796cf2d1781435686a8df8a1a7434c6ff4f299e522f6a888c98711761ab477685970d013ece3298fb2a21f22144408fa70271443602f83330271442e1b7836711e13eae2a785471302015c7d551098ab2151477651078aa6153c7e5900ea20b162c7538588a207215c880c5db0b1141c64c18f31088a41c287fc4731dd143f620a8980a1f7107c209899ca1f33cc402b84fd144613ea87bceb11dd943d642b885f06b543ce2c48593108e43c67568eeca1df22044c84f71819a3f12793c54f0a8e154c4c0805702753d7e7718eec9e2f01c47734f35899e13547744f1d81de260279bc3fb13013cce04b8ee69e4b3c9459c4f299e523cb67968f331e3e3cf478c8e311e363cdc78e8f2b153a3bd654c8423152d3cce7998f231dea2e6c79a8b389e673bd45ce8f7917363ccc5b84f259e4a3c847b68b3a9e4b3c947958a9d1e3a3cdc78d8e311e323cf47908b1c9e573cac78b8f5d14be29747af8a6f135629c277acef51e4e3dbc5a58b491ee22d8c4ec8b64a1db30d483a8c36a1d7198464450e9930e32bc34c8cb0a1cb261c87290e79332330435e8cbea1cb33048288cbea1c735a477f8d6aa1c343844c18d93053e3642870cd930ff2364286fcdb91e0a36ea86ecdcb2136372286dcdd11e12374a86cce071c12435e4858986a1ab37d486a899706d237da86acdf5116a37da869cdfb1f6e37f2868c85b20d9433e14e829f128143364798ec10e51432e23a8ee8a1933fc47d250c787460b22862c18d073622d4478506986b605041af8e6f01c641a2861c983218302d405889c9217f0b241668f431caa399c77350bd8ba2416a85dcced0df233ba85cc1c3016142de4c28e631cc2064a85ac5471f6942ce4fb83a4a163106c4c050af93ee2612856c1f5131142ae7818ee8a1533b0c77450a781ca03d47f850a59c263852851c7f5128140ce1209032a14301c405b8e3f0319427e77d8ee8a13b0d7c738835aa0cf419c0a0508980be422284dc3070616265c42e898ea13326443a88a510e9d425e14882971dcd42561fc8980a1273c7479b50919306015c83b508f84ee0b22846c7031fa5422e676870719dd42264c88f3100ae421e3a986f71301421614e829f1486251a841c2690595420616682c904de418283fc131024e0d7a83ec07100fe418283dc13b13da050a83cc05920ef01ec813507582a617744c4507392b22662838d02700f62602837c98300e2025405b506d8a92106c2c4506b86be0d6c73c90699ce23baa833c9b30279419642f885706c1418e040807320c30a8c1538ee6a0bf015c0728138a0bb0dbc1cc8fc8a0b7108442d85889f6b0c0c7da898ea0b32624291864d0dd5415e39a873f133941563578986a0a7145c14e9026a0a3075c4c2504f9206258c7d8504d8f5e1edc774504b8d16412635686ea9f6f3edc4c2504784562642822c1051dd5410e2818982a08310843e184bea07f40e44d68f4ea07b3edc1bd903b91f2265a7dbcfb70702265a81cc9811c6e38f401050378176260a81ac8f1132d40ce3bb8990a06303bc0798981205f10542c4502d8bae1bc2815c1fb045540a64cb885511e1409e0588982a04b0cb409c50238a8a17b430850219332240c356896712b9407e4c184ff1442140a80ec89511223bb280dc89b113a3bb280cc4cb09a2267280bc98912fe175c37250158dee0fe2809cff106c140464cb88b312ea23c2807c1bf02a20cac09c500d931e1bdc20d885b0ed61c92801d0031aed402e8018d78a013400c6bd50079e0e371a802c4d509f9400e6b98f011ae93c1e6e08f071b853f3e2cb8fce9fbf3f7c6c550019fbe36327ffcfdf1b1d3ff61608ffb87aa0d7a7fccd9b056236727fbcde10682378a736c35b06be39b47f84ff59e0a0ba27f9ce691dcd3fc619c83351dd53fbe35686ec9fdb1a0c4c34feb9312145c3724fe986c627a41af4fe7847e0b327f2cf9511e23b544258eec9cbb09cc1368ee69cb3266472c8e5d07c13d164cb89771e893f8e08189849fc3145c35186e49fbf361c7818d889fbb148432c86e49f47167c7d14fdb9cee39f40a04fd991ee265a7ebc88b12793f563f087f11dd13f4e45887ef0f2d3f464ad89989f9f16547764fc78f7e3f1a7e6cf3b090a11fc0588fcb80ae26027e4c8f514b623c27e3c7c30f92263c7e2c24305913f0e782887f1f8539d673a8eea9f871c144184fc1911a0cbc4c84fbf819e146c4c14fbd908e21447764fbb829e0d6a7dcc3ff13013ede4608985070e26627dac305060e3ece21085889f6322cc4a24faf8a9614f47764fad85360b327d5c0f702713ea61d5890f13313e9e02f89909f4b0f8c4cc4fa38b4a043c7768f071dd53e86138826b1dcd3e7e24284be9f3b0f844cc4f9b9312148c3724f99819a03447cbc6e513113e564cb88f714ae23d27c9ce191c513be677c8d529f233be46a84f8f9df2353a7c6cef91a993e2e7168c329f1338b46184f879c5a30ba7c2ce2d18593e0e7168c2a9e533ca45e14f2d9e5a2eba7c0cf2d17593dfe7968baa9efb3cb45d44f7b9e5a2e9a77acef517113de677a8b869eef3bd45c24f759dea2e0a7b9cef517013c9e7938b769ee33c9c5ba4f239e462d627b7cf2316ad3c7e78f8b229edb3c7c5904f3d9e7a2c1a7b5cf3d16093c6678c8af69ed33c6457a4e319c622b9a7b3ce3115c93c6e78d8ad69e6f)) (q (ReplayFast.packedGroup 6 0x1f7c4458948a41b3cc484a520b9302015c9055029932e1f0c814520b80f6414a904c243131d405620b9014a3ef201c8fb5207882a440a7e1c84b1f8548162a789810a2e260c291829d2121480e16783c922e139861678e6122e148061378ee6a3ff0b3c4fe82cca3fb08047fa51fb8d5a25b47a851d1931e1f0c4c786f710aa105c8e851f99fde261a71cce3f1c72465a8fbc8051dd147d64c1829d0486430a8f9c9871f4646028f8c4911dd147be693873d1a4947966858d07236247928f6d061059d45fe8bf899ca3d7053c09c910d00ae26444c086f7131e47a6121830906b5479e45d88fca3cb347468c8d2f1a563da48d9cf191aba356c8d991a71b5a3d8a8f1ceb91dd147861d391df933247763568986a3b70d7c1e582cca3b308fc86151d78d52261a8eac243211d474e8a691751d6e3b1c77451d18eda455a8e7c27f0f82265a8e6c43d1339472e6788cfea39333c468150e5a1ca3cf289fcc5b227d43ae62d90ea9fff3ffc6255007a1c22fea88ecbe117f53df65dc8bca9ef72ee45e84f739ee63dea870d0e1223f447c7be911d1e4a401a78dcf2b1e3546a679591a89e473cac79151b99e5646e2870cf2b21c1447e795911e9efb3cac7be511d9e564472803cf2b200d46de79591b6a36b3cac8da4f259e563c928e3c6c90e154716406871aa387227c38c51c186860c3a8dfc343022d46f61a18042a37724444694f239e3e3c8a8dccf1f16a546a67b691a8a36f424c5a751b5a2322d3a78dcf1b169d46a678d8b549e4b3c6c79250d9a1b2383a869cde721a5445e88b8dde9ec73d8c6ef4f659eca46a28d9cf651b493be669a8ef89c6334d471851b19a6638c28d7cd0f1a41450e6868d20a227343c6914f0b9e1633e2897d12f2225445688a9142a23731546354f8b98163e2a805cc0b20153ca67948bf29ef33ca45f84f6f9ede3de2791cf232235424e8498b349e373c6c59a51199e3644628d6ce111c2946ae5388f609ebb29c486a5123a2463d728d4d1231b4d469e8918da0a1c7438c6cf4f5da1c6368a78dcf1b16393c7e78d8f1ea1273c6c84950d99c0a4362869cded21a5445e6d991169ec736c488b4f659ac2448277ccd471df138c66a28ef89f23350c7c84f699a823e427c7cd3f1f1d3c6669e8f8e9f1b34ec7c64f0b99be3c2a789ccdd1e253dae66c8f109e1f335c7874f3d99a63c32889ccad2225450e6559112a24b32a48925141994e4492893cca5224d44de6519126a273328489c5135993e44e2872cc9b21c944be643912ea22b32148975131990244c2899cc7d226544fe63d913ea00731e489f50eb98ea43aa7c5cc211f15402e6118f8aa01330747c44fdf98323e1a800cc151f093ffe6088f82a1c32f8c7b3cf671791447e5e68f679ece2eda7becf6717753e065cc8f809eff2e5c7bf511da23a3df27bdcb931ef93d9e7b38f7aa23b3d9c5ca4f7996e63de288dcb711ef13dde5b78f769eeb2db47bb5007a00e3dd27b9cb691ee93d9e7b38f72a00f2dac7b3cf6716993c967b38b509e3f3c7c7924f6d9eda3c927b3cf671665446659b8f679ece2c6a849cf67163d3cae79590929f27385c7c94f6194ba3d8286aca5f1ec1434e8698f159e2a435288bd1172232401c6db911aa243448488e5123a246447a871d0e321c144868908ffea247448c80050e3a1c63f7a890d1211b09448e8918d82a1c7438c6c05121a2424022891d1232015438e8719002a243359c89051239aca448a871cd6321c5444e8949112a24b44ac8925127a25a449a89cd13b2271439689e90e49f173e2c88a4f899f1244d27c3cf87226d3e167c291409f073e0c8a14f7b97223dea7b9cb671ee53c6e78d8f3c9ecf3d9c7b54f1b9e363c627b3cf671ed13c6e78d8e309ecf3d9c56a8f6515363d8a7b0cf611eba29ca8d2c27b23471f1c4c750538a46414a7f2cfe5132d3d2603b8f48a0e3111c83851078a8e441a887c883221d46860749030a097412c4c4505da1364172846ceff211941660669058a10b42148674fdd9fba26228cfcf310891467684d830ca16742cc4cb519b9dde00ba8cccefd01c1465e0c98984a32b0f744cc51938dd6262277bcef70b9146463778988a31f1b9c4c4518d8cfe261a8c5c681130d462627f8982a30f00844c0518591e6265a8c1c8fb132d46063428986a2ff3bc4219517d9e061f628bdc729131d45e61ef8998a2ef0f944cc51758ea626428b9cf0510613d6e7db8f5aa2e30e944cb4fc99f92265a8b7c4fd130545b627c8982a2d710044c0516987fa26028b3c0b51305459605b8982a2c702e44c151618166260a8afc01f13014576396898ea2b71c9c4c751598e56263a8abc725131d3e8e0888fa2a2ab05844c25153836e45460778138a29f08fc1ad514d8e9a26427d4cfa9130d452e42988491dd9452611f82c8a28f165c43d85bea28b0d8c7f4909b205d3cae7958a9ca28743b461d5141a1da30f2875d0eb191944fe8758c8ea27b43a465a513ba1d232da872d0e5198944e68728cc6a1c7438c6b650e1a1c2365289bd0ed187d44d68768c40a26743ac6485131a1d6324a897d0eb192944b68748cb8a25743a465d5129a1d232f2893d0e5199144968728ccaa247438c6b75121a1c635c288fd0e11b2d44768708d98a237437c6df5119a1ba373a88bd0db1bad44568768c42a227439466650d9a1b2) (ReplayFast.packedGroup 6 0x49148509213206642444c084150bb628a492392490a821554926924193324074121898f10b24902926c5212452148c28b8983053a398c8f5924b86ce428490983a91f420d5c90152498bb6162484d8859131e09dc90b52478a4248a4291851713060a74731922b90ae3f1c91552458a46148428b8983053a48a42ed8e63241b28a48d088592419398e291851713060a74914899712fa28a442b8e63247f3f1c8854e638a4248a428b8523145247ac4cb897d1cc603cc42b92372066260c14e9091130215542a085db247e490e80e9241915a0d64887523f8a2e148c2908983053a47ac73180f32452265c8488981133248ec91ed07d23fe47447f38990a477261491cc9ef0319466e2a4854d130201ec0c651bd9d563aa48c0523793060a748488981059248dc8d2910b21413d564c1805f0476430a731c9970a2e148c4c1829d245242444c08a29243a481a91bc98305920b347a190c31cca3b9c02f826f23a2264290dc9811e6e28648b55229a452265c0d685230a2e260c14e921b246e3bde2a49110a46f1484291851713060a74914899723aa263c21091eb06ce486c7d480f3065642448509213049208e491b807f00ee3bdc8f6d1a5059e47b47328ee71cc2397c73182a905ee0d5417e813902823f6c0298f551dd60ed47258e47021646f44cd803d23353bde8f58517130648dc03b8f3b0a42148c14e9229132e47544c7909113020d9c90d91d781e64284909823f13221bdc125854108421474514851124464574261909b0ae6452c2bf8e831cc221dc7f990891dca415c77091d71ded48de8f5921b2452265c1b380f3031a48d64f78984a14342844c152298a42148c28b8983053a48a4919d1d5131e3f1c42d922ba3aa42444c090c7245f092c11f9223132148a61dc921d0a46148428b8983053a3f1c90d8a291f5248a4886c6d90dbe1b342e885dd0afe15f481a91851da203cc848910d027205044c089911e621504917898f24461bdc125917b05920b3476c8e65245548be121920106b641bc17f89871f46462a914c5230a2e260c14e8fc72452263c210885b245e48c6125823f22ae264437b9110a45f28a4914898f10b61084882858b0a42148c28b8983053a430c79882cd1cca0b247e3898f10b6108490d922da122017c4c089910dee15548bd8edd24573bb44c7899113021bdc514897710ee40d486689371162426439c8ee921963bec7dc8e5d1d42130a914d2190a42148c28b8983053a48048f5807122ca38f471f8987048647d48ff8fc7243628a40799091031a26041b5841523f6426c17c905d0b1626641d391db1dd604747f19198a3f7090c1b18f4d23f5486e90d9227a44a265a7f9c51713060a74291905322ce01c403f8ff2a44b066c4c2521b8656486a911c98f082e1bdc8ab521b8a42148c28b8983053a486c910cfc7145206b4910521385920b347328fa0a44347544c7905b0bba108442d909113024884125823f2426455a910c2c9073e0d6a90dc5230a2e260c14e921b2221487e422921ea4370cac90d521f909e3bb2900d1ff048639941648f432401486e90d921d832e261290dd2190a46148428b8983053a3f1c8f5851d1452144420a92110dbe17442ee85cd24363a36125823f048626444c786f71d67216c8ab521b93060a7484882c9059a3d0c861835f21ea3994798805f1cf2442c81a858d132241a449b89330242261490d898f0dee42648ab917b22d23acc7428e8ca4370d6c13782ff1dce41ac03881650319484620a8a2920b616244c7909b2422261a865c4872195486634889869cc309ac730520b931e265c42291851db2456a8f5c32b0a2e260c14e8523222247ac90592050a46148428b8983053a3f3483a91d5131e105c90a9053218608fc4c886f7243216dc8489094a433062409c502385ee0bf477551eba3d6482c90281ad0a42145c4c1829d0a46408c906d1d5131d408e42c8fb29d1b3a344ce51eb8a42148c28b8983053a482c8ea898f240a3f348f58fc980ae260420b9214a3d7145c4c1829d241628a4902852306ce47ac7da905322ce38dc7348fa1242f42cc4c252159e62017c02b9214a3d7148c28b8983053a444428b8523145214849028983053a482c8ea898f20b61a748f58fb513060a740a7921701d2453c0a2899113d6111444585bea3d7260c14e8fcd212247aa80ad0151301482e90585db1452145c4c1829d132e22cc90586df0a463f1c81a909b20ea0d6c121885b131d482e28b89832416261c2908517132e22cc902868b145212147e490230a4625f49069029131e265c4c1829d1f8e47d47f28f3100be451c4c84fc98a2e260c14e85231f92444684889809dab40d476a8fd89f93148c290851713060a744cb8fc7241a22cc4c3868b240a28a47d4848520463f244c789772221485e7988417090a260c848805f242b4254909c6f71321444651489970a2e260c14e88b30a463f1c42d90349f93265c8ff82431cca45141648f43079609bc4cc8ee712da3f248378fd910a24442906c51713060a744cb88b3130e1a2c9028a290a463f348488981130a48340cb9206a41b260451489970a42145c4c1829d0a463f1c8f5898f23fe090c908914521360f2c7e48998a3d7260482d841701d2053c8f5920d02714846290851713060a74514852323fe090c7a6914523f747ec1e58998a41f))) (q (q (ReplayFast.packedGroup 6 0x260443c8889243a43ce97784150a923ef42c990f31d5e261c3569332a693263c290933b13fa145c4c18a290a464d244448883111e21e4445899105363f9c84092e1130217448a28f3f86124cb28a2c98300e210542a48593228a017c79f83d107aa38e48b15349931e148499d85171452148c90e9348a64b260c9928f510372430a9a9cf911ec6356c7c7cf191f1e4a6c694534984ee1f244c189770d424d249a5c93d128a3b5481a8851130e25dc35093050ba2241c7e7934b1f5e16fc0e19290a69309a413b87c9130625dc35088b5115e22cc4c3934d0536433c84b8991269215249a98980a69301c448385d112ee1a84923934326914d4e03880fb26914d362e8898326964d34822935193024d3e9a78982a69b27f44c1934d13024d3e0e19090a69b260c977909b264a42e29a5d07d23fd4cee4c785210a2e260c291933713224cec7e29303115e22cc12182cb20fa4d149a4c985268f070c91c534594521a842e8888b01e64d142df84451e394d169a28fcf130d4d1642391a0a6873bb47e78f1d088a150c2df53418fbe49827e2c88b130625dc35093051f894cfe2df81c320e14cf645e87b11fb14cee4cc8a290ba2477499cc6a112ee4b547a85337931e148428b89830a464b6299ac2ab054a47dc77d8ee6a667261c4819180a66324047745079a0f2260a8fcc1b923f14cbe28b847d097d4cb61968fbaa613090c13c82c89cff12042628e7f097d448e32f84bea503259c9404f65a36234bc7b48d5d1a563c646ad8f651a523e346ac9123222e36bc7fc90e29eff3dfc984527197ee16645fa4f639aba3d948d38f62a5474a8c93889809ec736b47b14f5f897e3a742605297a52e3d7c839532b8982288c2615329837a3eaa993cdeb1fee434a7f1cfe3178942ae24a90aaa64b04b409b835aa647015c4c0854f24294c86135931f854e0b2a98ec99711664c6a928c29b204d4ade19592b6a15712948559250a637265c42d87c320694c663568985262f0dec4cc531588fa260a967c139027a03c496753139f820d6a988cfd522dd39d67238e74a61f426c1cc9034a61b262432d8f96a617197c8174f81a0a2073c8c94f8ba0661dcc16451b3a5e64bd48d951e5a5e64bd48f25123a5ea448a88fd2991dea447a7bccf791f15402e7bc900a9e373bd478d51a99dea46a28dbcef5236d46d677a91b49ef74a647bd4f239e463e028dccef523713d9697a8f64a22f4bcc88b4f7da5323df27b1d2f31ec5469e97a91a6a1c74bd487150079dea4a648035309a5322ef2983d299177d3cb67968bd8a1df0a6c8779305853e0a7449e4ecb9d3e3b2c7745303916a0da44cb5301a0a2477a958c98f0dee4ac297fc9831e6a462297ec73b0e66267297dc65f25ed39d673d8e74a5f34b048fe8ff0a5ef11f420a84be9edf3cc422381389e5f461c7a98e33133547f617f91fc9f3f10547cf4f298fc649864848940a4e749cc9304f799e5a3de45ee8f29178a27945e34f239dea3c8c5b28b631e5e3dba94dcd37253634e297acd7d234a35fa979cddb1f823762796cf2d25332ecc0798bb49e532f5c7944f6fa3723dba938d2712532263a947cf31251d4bc621084bea5df10542a48588a5db09f4963529fa53e261a94ec9970cbe44142c5929d20754bae45e9184a5d31efc3e492d8a5cf2c5c9288b18a5c34b844c852e599da080c67752e38106021c77352e180b248a2717d0271c5e4592864d0c913314b7e02f84151e3a10844c78415130201ec96ec423082a26040fd915ea5b73cfc2c852d984760a6c16452d7a34a4b1a96ac19513094b4e14e8fc6a5a339240c652cf81c64b3684e928d06bd4b2e1af833520d14b26715899aa58f0a6c8a452c586064b0e121835aa5830d7c4ff8360a57f0c0c4c752bd9302432c846921b07d63ba295dcefd1fe14ae6074910ea56f41ac1e252b58a922602959c2a113214ac620d9156a55f03c40718ff0a55b3a1c4ce52ab8aaa1c148b952a9847a0cb41ad52a79bc63784927d24f1e714a9667e89fb19f54a8e676820719dd4a865a584d716914a165e3928517894a7e5fb8fa317e94a7676d8eeca537349c5008d24a53333b437f8ceea52f41cc76b8fd0a52b2f1c79f8bc4a52733f410a8cfaa5233cc4945928f89ee409a946ce7b1dd54a2e3fc87f713064a2614d8990a50f015c8a952859e7e3c247f151b3a392346c6988f692396345c69691b2a4fb49f44cb52839e023ba2940c6951206251293fc847230949f67ec8a3b230549ee43c88891dd949e66cd8d9d054a0aac77352778fea264293ac7e9132149ce1968990a4e333b40fe8ceea4df07ec936c05b22bd49ae4838877128949a642d9208a417461476c898f241629448bd52679f9a11fc4c152658b4a167c7765263882a10844c0898f24c3264411e9248a48b01dc922525f88fa45b292ed0511331390672080891335496e0f98f96a4b3260c3478f3520853f2e23f84851f96260a92bcd271a4a495439e848f09323ba292acd271a4a47ac39b899ca4a72f1c07f8bc4a4a3022c0428ee6a08b19742a492069fc73f8c82250b7a16e38e4773524f9dfa406a917c243245d493642d920921e949264c8805b2451491e4cb8847230a3b6c2c852459e7601ec87e84bea3d7349c3a18d24a45340ac4c84e639cc606b491489790a4248a4291851713060a7473191eb06ce) (ReplayFast.packedGroup 6 0x24c71c92c91e9d502e4c4899912ce28949fe940b20ea47747a8540ba81626244cc896727fa2894a0689872096240c9b590cf24cd503e81b89db22c1503645b85fd27fa12144c08fc11116246c8338057027203d44c386ad23e5502e4c4899912ce4ff49d294099206261aa03c47f1e763f2c9e69026a6634cf499893a4a80b4e444c054039f82222c1b090a72803015c09c53ff81ea04e29fec693130d4fe64c784c11d86456a9b9c1c326e64fe49fe939b13314ff644093f927f703344b289871206421493353f9a6e6262482a93f78c0a28944bc91cb8bb63d429ccc99710ae4e6285dd0bb23953dfe9728f7e9ecb4eb47b251b3a1764eb48d9511fa5ca447a7b9d2e51ee5472685d91c8a00f4b948034f0ba1763c2a95ad2b51ffd3de67bc92b522354fd695a8c4ea7e742ec6795307a60e301a9f8cf2317a94fbe9838c08a7db4ad462853eba56a314a9f4d0bb19e94f9e85d8cf6a7cb346468093db9a624f4a9b9d37327b64f8e4c4897327c3069c4cb53b7a76e2d2a9edd373131203349ed93dfa15a41d44f39267132e215c512888111663d1c98284bb0c0616229edd373215e262281fc9811c7a40fa9b9d37327b64eec9b993db27bb3cec3028fcb132e25f48299360a7b7265c4be848b08ee220434e88b31d923ba43d888571e8d4dce4bc8f3b26e64f669dd8fcb20a64f629b9d373215f06744c253739f96220423b848b26e61a74512847f1e764f649b59027206e4a2c87793030c1222cc45b898726824ef47748f01212e176c8579325130a38e48b8819f21364b6a9ecc69d26c14dce34e936126d63f2c34e847f091611dc79d9027206e433c8778291052e17f4480928326e54f5e58b8f1aa7471a6c80b53c98142399c9e48f4ea3cb4eb46858d071a3e34bc7b48ef91ec647946ad937527454f569ae87bb132d3f8e7f18bc6a7a734549a9d3ad1a5a4d4a9e8c6971e51422e951909721014a8e1539082a4a74b9c4c24f79a60e402e80589871ef249c460653079e463cb45e98985260e494c5ee50bba176263c951908b1321402e603900aa09326243489048a79f25e42ed8f98a79b03344c486590d4217447cc53cb827204f472292cc9e473c8c972cb8f26d62e32845d08b25ca26029e4ce3d1dcd49be9378980a78f426c42b92a8a78b4a2c3f49272a7874e944a1928b24e54f064bb80cd21594efe79d818ca64f4c9c86c53bd920e25029ddc1c1019a0a7493353b9a356006c7ae53b789ba261a952cd0b1a3a347c68892a51a094ed60a89328a38f1d2c7a0d19f1e82471c22653b390b2174c2a38fb2a763038c0788eeb1fe20bdc1b04f1780fe3c5a9d7c6f723a54eb66ab824b1aa94eae1bd8984a7534dfc4c853a7927a3b7c4a153a5928629544a253a39a023c6468d8d2aa05b1ab481653a19312259c825539f92f624f29cec5d70d361bc29cdc1cf13094e664cb8975272f1efc81a5395a34a0b4412193938f86263a9c8cf4f135a461a9c7cf3120854e361218279053a0b229c5c32b2581496e9b5907524b549763279385271249727ebd28b05360a747eb8990a71307a49b5864f12da412c4c3530183ce41d49808f50a70f079c83a8f972322293c92e5385a6d607a48c953578f7e4d5a98acf3100be4c548b6538392f61fa44a05381a2b6263a9bfc05f20494df635185170de14dee13b93798842263a8e6c43923994dde4bd8f96a6eb344c9528d10a6e73b9c4c3809512061ab47f653719166489a9b7d32302714db683a8f6f08823c7296ed2dd131d3cb67968beea60f3cb45f64f239e464c1a9b5c5231f7e2622866c7ad219942de73390b6a6bf4d7c4c1531d8ca64c7299ed33d132d4da632e9206a61f22d49875367a136215c7a651cb9a2a345c8e58d129d77456475d9156a6cb26149b1d17913f245da9b0c9890bb6192c7cb50bba54642ec4c8535f8a2e11fc8b65275a6260d6c98183bf065a49d449e535d932e216c32d9034a6b73edc86b894b20a139664c485210cba3e5a9abc521097d41464cc90511f394ad66229155188d3b267d88ec91279411644587df12794d667db9145872e3f6299cc52126724d26291851711164cfc4c8523591863ba299cc5d12671472e68892a523954ce65149339244a48d299dd321212e0b2416682a31f4148d629092351332145c2918a2926761b349a4905112ee260c350914526b241142918517269e4ad2822d0cf057641129acc7c3145225dc7db885b230942a675090a8a28b26649a49145116622d4828898312ee1a840e180f326b2433c86b93570596396484b807124754d5e45988b526ad4d664c181c3059a4d5e83e923aa64b433c15c9045a1ae3e728add17b14a2456a99fc9830536070c8ec51459306070c4bb86a113064c144c290911302065c86851d99306017c8ec5235930e4cec3e18a2912ee1a8448186ad246a25148f391bd2691479e43c927b243e479a91ad33b0a2e28a42e886a112ee260c45991f9116a48d49a4d21d217948d691a919aa677148451485230a2e263c99d87c904ee27f49a48999228a4874769c9871da617444c189770d424a0448186ad115e433c8fc933f132241e44c0904525de426c992533f9f9e260c84892b5267d3b4e4cc8977117646147699020a6ab02547995145a69226644c7933b13fa145c4c18a291116264414d85d10d42222c447898325c2)) (q (ReplayFast.packedGroup 6 0x2642a3ec195131151e6a3c898928ea51961b3930328ca263c3df865f26ce442aa3cc65f0f7e51d4885947928f741d4195924ca8f351d4a3bc367260651944c7865f0f7e442c9b38fdda876261aa32c85b272d4c362e8930ca8eb51c44c3869128ea51942ed8fdca8eb06e4912899728e2196c29087bf248a51949cc85db10ae4c0ca39d1a12475404e7af9012a8e34b544c45327a64e2662973d1b923522d2c5a4809725cd51be19681f901e20bfc7fa5397932e197c9cb51a393121a842e88fdca39f473c8d1527586b64b2c17f92cd01c64b429eac997127a40d47e0924ca6af0c84a33cff128ce3baaa24c85b278e263aa32c9850336519451b899728923cec03b807b21fa4d5aa24d465130a261c2e88691289226040e18997146e41d429087bf27aa48e407880e328d6264493a946da5aa412293ac9991f0249d2a35c23f28d149d64cc8ff1201a49d496090d706423e941c28eeaa4eb40349c18fc125814f564cb87bf146e41d4981930f27aa482493a546980be0cb49e5546785f20d72a32c9870d224b547ee53eb86c604a41ae5307a60e4faa9f7d3ef27d54fc69f88beaa8c74fc45f44f7b9ee63dea9f5d00927d54fb67ef93ec9eef3ddc7bf50cda19a265a816c96f20595156a2a8982a8c3193485a520f8d2a483aa2cc48728b1510e1939442a8bf38dc81f545da0aa4e12a2dcfc128814f964c78d1325264f9292bd1ef24ad51663dc908ca733265c32f9398a8af34749528d12a8ab017c92854538d224ef2a28c0f301d21632a27c1c301de01ec91c529b9f8204e29f3c1c323424bbc9bf527f917649fa789cf1327cd495e8f89256a5932c5c58c92c9092a3ba28dac65f248946de8db8f21236938c67188ef9253634ba7a4c7c31e914e8e4c485210c9a4e8a8f8c49d23e14bae4cb87b125d550664c38c971c7244d4a0c528fa5164a3aa26cfc10262433c813544b93121a44a0e53d7a3723dd47bf8bcf1ef62f147b9818f27ad512683a81c300ae510407790251f8248e44c89303273d4aae45792aaa673262432c86a1267150ee290943b1fb9511e43b88871dd9511634890aea88703d48fe52ab90a2221c9555441838641d4a00c0ef280150fe8c2898f132e45ec8668ed91eb550f64c4936b1f3650ee524918ea8733dd47bf54379312193c7cb54359312193c7a8543383864ae2a18c7210e3a45a29d7c99108f64ebaa17cf7f1eea3ddc5b292a11e3550b67b98f7c9c5706844c25427a84e12144c08e2b2857264402c847f1e7606f4a115427a44a509c7159429890a26444c0829b263a49cc4c7542793124894a12c977132d508e0669250a6734ce44c45017a02e2622a10c101232d405e2909016a1572c5c8558b18a6ef4ddc4c4541da83a2622a0fcbf7021e2fd2a0ec9671fdd506688e8f0f256a4fcc8758d0721ca4d92715ce2b27765062a0dd0751f2d404e7628ee8a6cb347c9b9538d81924e329d0c9811eba46ac008801513354dce8e48d1b21764d4e6989352a7734ee44c053539df24d4a941cb49282e4edc9415419931250644cc8e2b090a26045128f3b26e6015c82993a1130d4dce0e48e2aa833506484d8e2b26e6262434e84851302289423f848b08ee3cec14e8057039a0cac9339053281e03249b291dda0ea496c48c8977132e0bf41818fb5131e17e42a88f270842261c7d1918d09ba50429b2c98927b6073402b832b053a1a7409c906720be39bc85392cd27160b044c79365263a464c825905520a30f141c783e6a6cb0cac0e680570272429c4b38977132e412c9b253dba13642d44cb8f4512ee4f3496954199c564dcc4c4869d090a2604512847f1e760a74a0c81cd0656499c9ff925b12ee265c4c4869d1302073419593ff24b625dc02b905320ea46449ed9387281e261c9d093ab20a247729ffc05727fe404aa0cce2b053a2624a0c940712ee489aa0cc1cd1c55483e484920ea64f4c9c852539b9ed64fa271ccbf724ca2fd29bbc52126ed38ae0e18e2aa673174499c541796964d545a453db931225ec7ee5339931225dc99c8f96a36746cc8e493751a364f6a9cfc7e9273d4fd680093f4a15f259c48193a49c574ff4512848b08ee38ac06690af132e22cc0a893311332505c71c939b2159505e23b848b144a4ff4857899711664cc44cc84851c560544066898124ce5054982939b278150567e09286a663265c4b193309c734ff48578e57932e22cc4458977260a501a857d0af1c574ff42428981144a122c23b8989281648944cb897711664e9486b8e2b1cae426c7a38f4b09721f0c3d88fb7129a464c4c78ee920aa411617f8ec9208a43247e0905e9c57435c4cb88b3131225dc2428981144a11fc79d90752602496c7cb8f51097225447ec8fb726b64f2602b92671f4a0a9ca0790a7212e4c6c81f898e9caf48944cb88b327fa26244bb940b08ee122c5129373090a2604a018ec9260a3ba43d88f471fb23b14933936b01923e6c2c284c0a5932c5c2528b18a3bb27b44c0805723ba429c964907aa0a3399c7349050a3bb47741b152c99302015ca078e35018a276c0a58155069a0cf49648f2f13363e8416882a7057e45c472b9061279238ac71c5013a0be404aa09cf0f27e55046774904d27f1412e833905f1cfa408aa06c34d07960b4285ac5d1216947761609194a5930cfc19e898100ae0554853940f1c7a) (ReplayFast.packedGroup 6 0x1984079817f255e03bc07893eb1302426c740930b132241d4a3451c5930e3e4ca2d936b03e2520c064921d17ba38049738e0d264e471482a8977130a52646899239260652546068ccf019603143308da918ae1a44a1e86ab0d52496c2ec937f132234dc9d29307213649341ae8327291d4c1e6388f79192e4454785867117ee4c1c633913122823c4c8d78673169646e448490d7260626144cc8ff9166240ec81a903d1d7a4d6c3dc8fa51dd20a8c15382ad25920cd419f8efb1dce50bc1b894631fc6300c5e793ed17ca318c5ff913327ea44dc62f939b2006342c89a8d1d282638c468391e52366349c69291eb24ae439439b90fb099243ac23990cb256a2d949d09006a38b25dc330921923254b9ea2d81f112ee198487bc5db293b50f44c35495a92a42ae03d91c3130152564c289772386260407794992411516ea2d9339a6722612a2dd45b00f626044e680710cc2520c4c291c3292a264495590ab2136216c42b898f21162664a4e9075249a0d74193924f21ed52760ca8661293942ae7c9945b00fe26144e6807b130219844bb8195032e520c8e194951322516485592ab199e066c7008bdd16624b9c6388c0d00e249e40be8f3b1c1a36a462b8f79238a4bac86690750bb637aca4691ad21b24af475487c31f8e263c68980ad0156029484b8b6502722d249499439064e3c6c9eb9463254e4a7c9428be527de434c601942d17fe319c9f6911d27ea44c463192b518be44bc899913f21d63c2c89291272272450c789939b282634246828d1d1c624f92754c19b12ee19849758981255651648e184152246130c36c86cd130e520c4819341219e250477482cd1d963a8c75093350d12486c7549296a57b01ec4c0841529063f0409c80ab1f8e3d0c93f8f17288e3c0c2a092bca91b41d4038948320fa422c16682cb131e02ac8d28f490272461436c8fc1129a433a866d45b130a19840ca91c5293b512c4c351c5a90601ec4c091c3133241f47d691c4a3874e4c11f8990a673065499c545ba8b64b5499c545ba44a2614a2d80f123862644077898101c64da49c9949d219a494e84d93eb255e3ce487bd0f7130d527ea41917f852e09bc16450f7a88a236481050cda3862644a2d80ef130203c433091a10332038ca41939328b205fca4e8977219a43dc9ab917f234a236c7e382cb052e4cd4a18c98712061ab47e8517f832a03c4077898101c64e4c0bf866123424d5c2e685d920ea1054a28897725d6066493f932f130e038c9b480f101de26049c98f5b2556105407989770d22240c3569049289a144409e835f20d23cc479c8f0920e63bb495e85611d5a3ac497e88031d9a45fa87bd45b0cc2468483a80ef13021054a288977293a4bac071936901e2470c4c893931eb64aac079898f0f8649fc911932f270243dc7e08131204e4a2ca188eed1eb3514c4c354318f8603cc4bb92bd12024864a2650f7827a41a47988f0921ee50c2866d1c313225284a4e545b930a52748e1944f932248e498194a1a88a261aa4ed49d133225dc3309483130a0654a50898101de015ca2794992606263c845945f017a40dc94586a31fc2516c49e54a1930a066ca4e8999238626444bb8661082a52849b4817f01e2038c7f893eb20fe426c8d0945120ea4d5c9e5898f06421f0c37b8eeb2446482c9c0943f219a39cc3b28e851eb152868e1899128b22614a4e8977293248e44c7930329421ec4a4f54a19f2626140cd8e011c1a48743308977238626444cc949d28b252644c792392606528442b9327108e06546678c57181a2f740cc8b312906422c72892e71ca6494c77d92831e363ddca3193ef18ce3de46389131225e3c2c68992ab082a3fe46d4932f1fb22d947bd8be5180a4fb46319133224a3c4c8d789870d22523471c926b1d822ffc94a8cfd27ea50b46848c5f192e400c89b939b2831528681d90351d7a527ea468986a93b470c4c8897704864e4c4c7898101de526e4c294998cc2525e0cd923926064c6a8e1c66129060a6ca2a92df047e0b2404791a5265e26040778985234a25dc330819513de3f84862907528914d5e83a85db26ad3f0e4578fc29d03468483a841528a203c40718f5b13324abc9ab92cb27d6263c19090230f861bdc775920b09824fe495893811ce63a043b2943f1eb33d648e188d49eb7048c08d92cca38b10544c8807700e23cec32e89772906266483e908b26760b34165898f212e469472d885b1e02130c95891852702482c3b28e831eb2471446b8f5aa6af4d5c93a5495a906524e99f92d70a2e4bdaa48cedb288d4e4e125824324d24e4c958536981e603a407793691301523e4bb8691288a49ac4cc92bb1f795236a41948b8d2251149d289991212521e84f908aa907520ca3cc97512f6265ca36c1a71311520ea419226a8eb262451b9048a907520c4c394750cbe51b2a3ac52128e1520e4cc92d5290641d43df9475131217442ed832b28822604a3c92af290d51e64c494750cbe1efc290924528f252260e4923aa90f4194917835ea90751d41959482a90b39048cb54838cbe261ca1d9483290305449265483a8f24874a419480a87750ec4c454838cbe4bbc4c09473a89e2612a40d479243a197c3df9475039252049228fdd02a24a1c4c0947f26ce51ca7eec65f1fba2622a40c52128fa2612a3fc65f0f7e263c806885b27ce)))) (q (q (q (ReplayFast.packedGroup 6 0x509c4c389850c9a1ab4337948f1332184481e8ff1067e15f44cd84c90112508299cd225132e25dc913864d234a3d1434e90eb267251c2875d227284e43969b58f990b0a12fa8dbcf79222a3c2c8dc93d728724fc45f293ef180a319c9f6913118c645048998f13226e4e6c6859113236e2ffc9fa8c5f200644d4a098d071a3e4dcc87290eb256a4474a16911f178a063c58b5371a34a4dec25f5109a212489c34e93cea2134424a38937112f2489c34e81a726c14dc629092270d3a4f3c8849471035a489c34e897926e243bc9d1864d04ee263ca4e90a90bb626047f5934ea1534e8c13e91a5244e1934a13937b097e145c85482771d8e06f4861835327694e8e33085db130a489c34e897926e243bc16493a3202e0d641a98243131e489c82d81c31f55405e4bc92270d3a4dc487782c906ae061c85953a3833e2612884d2270a8e489c8848997274622cc9cc53a3a746489c88489970c9e22cc0e188830bae25e434e80cd21de261c80b8fc3204e3f949ce8f8b0b7e13cc94786110cde25227c5d2270cda19c430884f512913f9691384ed09d613bc2df86110cee25227e1d2270d3a175c4419109132e22cc32793a3130e25e487780cd1e62017c02b85bf132226042cb85951f863f9477691a510823e2c81d8ed71159405e913869d0bae220c88489971166193c9d1898712f243bc06681c3202e26640c590290d5a40b48279495131e4df409b91f4a747489c9d192270d3a175c4419109132e22cc3278979286e50d44c38f9b244e13b427585bf0cda18427cdd2270d3a25e488489971166193c2eb8f9b130e3fbc4cc90ef110650d480b81c3204e51547988057132216fc4c0920f228e3f0c2ca866d0ce23f3c7f286111292210475b847b246a40ea80bd07d205247fc4c751098cc2175c4bc92270d3a3e6488492270d3a069c80b5109835a44249b892270d3a25e487782c927664822884d227035a151c854c27726f6520c4c75371a6e2489a763c98f244e509c798805f00ae26444c088810eda105c37b9089098645347dc915d1d8e1fbc854549f898a2874264549d8c96153c20d9482a8e351c4a4e9227132e22cc3278977293e442498e898f275e3f1c7a2909b244e509c45981c304864a74a48c9ed06560c9c196835d1322523c4c3529d92ee193c34e88b3258641d40a88fe11f2e50d49a794951cdb26044c38fb10a9e19bc30853af932e25dc12193aea213527c91389970c9e3f048848f55a0ea3f1c9268f44a213265c4bb922722124c744c7949f244e509c4bb864f0d3a22cc0e192d51cb339647f08f55269e26444c088770a9e4c2c30889870bda3ef2884d1092867263c0a78fc12866526aa4fc99712ee489c34e88b3260a265c4bb9227293e4c744c788b30d3a4e9c7e094270c9e070c96a8e6d25d34ba44c88887253a41d4a208fab249a2604308903b082a524294ec9971f2e12f494e8fbd0a7e184475785929cdb265c913942726b3193c34e88b31e8a3ef429f86110bda261aa4fcfc12212263ca4d899712ee489c71dc69d116643ba884d227132e193c07489770386053c88493a8a74f4a2c43b92b3274d4ebe4cb939910ae0b248d29034a163015c85892271e62015c99193af130152462c68eaf292152760c39226a213070c913899711663f0443b940102723cc44c08997244e509c76ac7c3202a3b54884549b829e47a29e7c659279d520e42c9100a8b706bc4cb5227a44e516ca41949b234a0a74a4e8a53131e090c1648f7111d623bc84d832b1c76527c1ad4e3b90ae5276a4e8e3b0ba24d6471d949b2906516c14e9395293a41d40e4832b1cda0b04516923b014e176c9675359a8b60edc71d945b053a07249ac8e809c77526ca2d92e3853a26240668fc6a6b3526c9ac899912da39b49b580cd145a4872736d45b25a6526a9acd45b06da0daca4d9483053a4e54a4e907503920abc1519061055a4d6406582c10f86263c2e885db06564e2c7fe8e6d25960cfc95783d102c639d44c2919725c638ec4cd810d23315276a4d9359145a03344c4897729394d66a4d92d328b53fbe3468feea8e71a7c7f5516180a6050c71a9160a93751c4a2d89770cb6526c066947306564d62a39d4732936398c32d936b248a516c14e81c9065648ee1e291c52475398e32d80cd12ee516c1df910b26b34934a4fd0752939526ea39865b2906516c14e81c905920b34a4d949f26b238bc73194889c5f196c4bb9367065649341e2907524023f84861812721415226a41945b03920a74a3982c9059a526ca4f93590cb6522495bd36901e2038c95b91a0a6b3196c4bb9303077e060c0b9836b076e442c987935926ce215c926836320ea05540a58e4f1fc2459471789871c86266c348944b2602261485b81012191526e32d897728b60a740e4898f10b6442ca4d8e63a48a398c740c32b0789526ea2d897728e60a744c7865b10b6442c0e4832b078a526c8e2d36901e2038c8d0907520d5526e4c781c929354ade83a92b6a8e719744bb945b238649a44c0910b28e5525673183c4a8b7070ca2d53199f6e4c648c25327a64e3e4aa2dd45b28e14b9ea028e4b28cd516e99c945b03e24dac4bb8661243a516c9b5948325ce52544ed899920fa0b448d291b4a5cf4894a2d81f126d625dc33092e7243b41244c352e7a5ce4874a4a945b01924dac4bb91c51332) (ReplayFast.packedGroup 6 0x3ba44c88efb08e60cb4830926303ee473c9c790469d1f265c4bb8e2b13061a8c91385170cc24bec4c080ef1d1e47c494587f51322016c4c281951fc241d4812832d038a51247db9263130e461448e892f26563d7c76291e29d1f261471589830a2e19840ca91930d56261a8f8c9971c56260c28b92fb130203bc4bb86a323c219848f88e8f1d264ab4210898f221226144f781951fc216147a28e8702ee49bc4c38991203210e48b74e879c56260c28b923926723cec7439188a55b261495685db20ea38ac4c189970a2e448c23f8f3b0cc23d7c99591f11d263a3c77886a31cfe489c97d898101de25dc8f08197032a3e0491c9193038a261ca3a901922de43e48e68e891d16264411f832d28920d6c84e835f027e461498c8335067e3b147748f03121245f41588f9d1eae0ed48df91c1022639ac973919ca3e3198471589830a2e1a8c73f9227132e4bec4c080ef12ee478487d932b22463cec23f92ad20ea176c2ec899d23e23a0c24e849f130a27bc0ca8f812472464c0e28e75130e22bc79a93d1200a43e47e0813f249a4c648cb8e4725f245ec9c08f40a55b38ac4c1899712ee1a8c3308ea5a5aa3faa73fc98309024c3473f84bf098a462474d8ea52559489e4cb89770cc2489c2e88e2b1306145c96a8f96a3c347844c24e75932e40d49ea944924ed47860bf81790cc2265c0ca898712ee478287fce2b24b3260c347851724b211cc9cfd39f1305478671589830d1e4c0c28b8997263647847f5898f20ea43fc73a903524fa506c2c28ec5097e12048aa4e759c56393e4c1868f0a2e1ec43dc8f3522aa407c92c89911e62409287fce2b13061a3c9818517132e0efc7db81390f621ee47989259200a43fa7dbc997206a49a487a515588fa11cc4c08ee927861f8c767893d21f24a6aa0dd0350b0a4caa8f0ce2b13061744a3951e3a7a225148f18940a73f3cd498853399c564efe4c1851722da4d7c9df54279f820cac85150118bb640428e7c4e5099212fc75bceb71f3f3afc76552278d3e1a6c9138982a61b260c3f9848122d940164c187e3200943ae4c1844124bd515e6859456a02325e47cb531580b6260428b9314a213105401d89809c5719844c28199244e38ac88489970f7e25ec808869d21d64c32884d1091c563e7c3df8367239e2612884ce2b2212489ca13852125e2263c181933912f61a74986925b273d3e7e8848e2b244e509c29092f1131e25ec34e930d24b63e7c9e2c32b25893e7e7158521244e3e7c4c09427261a4424978898f267225ec34e925b278a478449e530d9c56489c34e930d28e341d40a89376a61b38ac986897b25aa468a986d30d1c561484913942725e2263c884832b258a51c2986d3391c561484913942725e2263c715922722121a74a38949586064e7e9548991273e47867e092c4a6734ce44c252f18f7a4bc299cd227284e38ac95fc521260622cc8e784bf132e10844c7830304ee42ca8e7c997239e1ef495f90b29c5738ac913899726724784a2ed38d131e25dc98e51e19c56265c4bb91e1279a51748f092271c56265c99c829d25a6265c4bb864f1e8a1a740c3832b292a49340f7930ca8bb072499c51e1a44e4ce414e81cd065647840c383c4a3c3489c34e8e2b132e25dc884933928e241644c291e10c9e517492d80cb26d60cac0e6942711660a7498e941b249a263c3088f4b206a090c961938b05fe500483491551f6e4e548358e4f1cea2604726810d232e105472084c89c57489c3258e2b26720d9ca10936b26de489ca309427244a25dc9b89216a8434ce49b79227284e50849128967133225dc14e94610656447a9b7d339244a25dc4958967133250849b7836701920a7413e82c904964bb49c6832b078a480c1aa90b0a6df4ce41b39227284e4ce4884832b284248944b3899912ee0a7434e83c5292a0e9c9b8936f20ea4e1c0aa814b281a4eac8ca9171130a0ab418183551f6a408c4c782c91e4e391c724810d290a527a9b7d227284e4ec6962898f08424ec49b752258cc24892858c991131e426c82589810dee4ac420d8ebb216204f409c8e7d1c8a408a912c1af28424894913869d26720d9c14e85d126c252549d1c1a71f2d4d861959338a23f0f14a4a92b5a6e2480aa10c1cd26714896913869d26720d9c14e81cd06565254912925da0ea05447cb5225a2124ce41b381cd053a0caca4a83c5258a263c913942708424dc48209323027a04e473e8e452046485aa0dc32b039a489c883941b1f554ce699c909b244e1a7432592250ba2497481ec9971e8a22cc4bb8fd71f323f1a92ed225244e518499c5225a44e192c99c909b22121a74912899728e23d14459897724ba276c92d905920764e547db942723bf4c74160898f03860bfca348991274a435c4a589871f4a19bc1a28fab0c214ce699c91df291f25dca2d51dfa3be489c99c80c90d3a523c984c8b31fae4c244c781af2639523ea2d9338a3bf4ce406481af28e14ce699c9225132e25dc91388b30d3a4c744c7824323be45867eb93cd0591477e912899712ee489c98e898f04864ce434e947120b2276c16891df2212263c1218977244e193434e925b20b222cc98989852552264449e87f506ba393c9618327019603144ed8f9903863fc483e92af02be458491388b30d3a25dc884864d24b64c4c4a2898f255226441ae945d26d6)) (q (ReplayFast.packedGroup 6 0x53c2a7bc99114321d5aa7ac5a5130d53c64c481bf02a253c2a79c99912b2291c4af54f1902e20548a38ee5130e165c2d2832b027a3cc4a5a805f29df14644c154b58ea2264272ac9831dfe3954a5a80b6a9db145c4c154eb932208b44da8232a9d318bc5138626a9cf1a9c31a862ea9cb07543598988a9c7017c05854e1851a0a8c16850cd8fd64332a6fcecf1dd138de71b8e3d216d53760758138a9b726644b688bf0d622572a6cc057201d40ae4c8823b2055535e4c184ff142e13f2a6ac99110ee4ecc3ab54d38bce1aec31754d18442263aa67c9871306134427e8e890cfd4a162af9284a99b10dc21d899ca997295c42d885f131e0cb40a894c9847a0d6aa63c15106560d6a9d0d3a10c5d53164cb89691c8552264cb896b2911530e01189809fc726444c786f91fc53c1e7838dc4a983073ca1e54bf839e07544c385e70c5952f614783a91d0152ee1b18ff51fe152a64cc83dd29520ce477554b9871a05aaa5bc227131d52d626d84dd1dd152ce4c7822513fe08a2a58c68d295f1a9c37654ad931225b435886eca87b261c2fa943ca9571f743f38ee89cf710542a08592a26344c473d8140a9530f7473c83e0a94f260403c80ef003d52964008ee8a94711043a654198f6a1eb47745295806e10744c052a78f564a9a94bc303225d4a9e4cc89630f664a9a9f2d1411cf60d828a1c2cf14060b2a89cc361140a0d72893ce9d1dd142a68548ee8a24b1fec774513f9122226c897c24306b9434e77485eb092618b29d0d3a1250b15a477652a79dd21fec480895a9f770cac7dd4ea985924af614e82991306111c4c8548d930e242426e8682a19b260c3f687e91f4e02d29d0c55f0bd218ba716ce2d1851495e4c983889fc7262c10652c99316082a983c98b041150f64c98166a933266419c838307c541561a383d105a142de20a84231e9d4c064c98997116a0dca721c9970c8e522645f88f29cc7263c0fd823b04414b3e34b923b9206250294ec86f00154ece436800aa46b219c005514790ca002a907c86100153fbe41c800a9f3720bc00554379056002a827c829001540b6413800a9daf002c41280089f17002c4118008a73b002c41080089fcb002c40f80089f87002c40e8008a02f1f540034ec78fa2001a854c7a1000d52763cf8006a6c31e5400354858f26001a9d5c791000d50363c68006a70f1e2c00350b1800e1e1c002511f800e1e140025217800e1e0c0025225800e1e04002536f800e1dfc00254218ec6000a720c75f000545563ae8002a8371d6c001527d8b8e000a7a0c5c50005465e2e180029d071704001519d8a72002a8e0c53700154c6629a800aa39b14340014f818a12000a73fc50700053bc62828002a03311bc0034e8788ce001a956c465000d4d6e2318006a26b117c001500388ba000a9fac42f00054a7e2138002a22b10240014f79880e000a89bc405000544ce18c8008a2830c540045131862200229f6c2f300114fbe1788008a64f0bb400453d785ce0022a3ac2e500114ce61718008a5ab0b840044e9385ba0022a1fc2d9001146ee00482d70015471e00482d30015467e14280049d6b0a0c00250138502001274bc255000946de002824f000d4786002824d000d489e11a80009ebf05240004e9181be002274ac0c100013a9603780049c57012c0004e8f930a06540cd89891d1e06644c24e8f8cc23a3c4cc899712da38ac4c18517130a065490e4e8f932e25dc71589830d46198474785cd1d493a3e7478e951d223d7c4cb89771c56260c351922723c2145c33091f1236e4bec4c080ef1d2e4c5411f832d289240948a98fb7230a05dc0e29193202222c44578953130e4b7499590131d6a3b14802946f233e471c22591bb287d4b7621092dc9d6b19844cb8977230a38ac4c186a3244e478428b932b1d6a3b14a37898e9d2f265c71589830a2e3a3c8db92fb1302198491386a312ee47c474b8e991d223d7c7fc8c0d23c22d8c5988e01132234dc92a8e9325aa333c7f09193130a31c40cb89ef17ba4ce40bd81c518ae383473a8987192e22c445792a128ea46e49eb932728724fc45f293ef180a319c9f6913118c645048998f13226e4e6c7bc842110b63ad63b2898320261ccc9e8890909aa40143a4917d1d6a1cc27bccf79222a3c2c685911328ae263c6899443253e2ffc9fa8c5f200644d4a098d0723ca34646d48f650ece345440d8d011d6a33f299cc9971c56260c28b92fb130203bc351897723e24ce49b6832b284e39d4459818d1e76418c25f935b0b0a4612749ce2b13061a8c28b866125aa40427afc99712ee38ac4c186a30a2e198487fd28b0fd61f8c3f987f5132208fc19691f124c6512480991a50f621f0c9c7d38f131d404e8c2901326553a3e74791b7a36e26128f8d07502a23faa8dbc9970f86263c12187bf1b521ee43d891a512ee38ac4c186a3244e478428b8661032a3f848089075271e51bc4c890eb1302510c8db91f11e6243fc4c351b7a44e478471589830d46145c8758981288619844cb8977032a3f8483a9193199e065c5ee8ff9181a2d8c5988e011f820cac1909427127a3834a3389511166507c9dc932718ae261c64b92a118e246da8f8c98101de4b049e5813f066a05dc973546f9306145c98a946f065a4f2c960817502ee0cd409f898725ce11f497f538f93064a2c3f187f505a2) (ReplayFast.packedGroup 6 0x130c4c48475032a41a47748131118e54a2a82c7c31302105c86389410e8e1f7c37b89451d723ee425584751dd23c04463952b11e6541438f87a8a7eb3a0c4a087df1f62251445a8eb913024fd44ce9137222a0fa47748f01059a41a47338131031a38fc7739503118e1ea2a93c9811e7601dc20b87c309860ffc778913727ea2672847d29d2a36451c4c090872a3225044c194f5038640c44c887df128a3ae442d841b211e06b40d587c329e2549a847c9810836216ca77951b2a72260c0689087226a4a748a395191f62251445a8941053e070ca7a903113221d943ef8eb91dc6162c2c480f3211e39fc7c08ef120e60b2416687c520fa0a8c05b818d1c7e431c72e952791e6231ca93508f9e82159c4ce85a1130d49f64c0815120ea053c4c4865b10b6106c376858b0c3e0b243e283a311e53de69fa8f79133940c64c1805f065a41ec09e903101e641d432f905aaa33260c0e6829d226a53d406895392a3653bc8a38ee51e120cac16487c521863cc402f909913221d143b6876510b640c4a8c9069131241d420d86630dda162c73f927d126e423c39489871d0a16844ce5519865654740a8951901e2038c775508793060344a9c94ef228e3b948449087053642e40e690c0a173451c772898321120344a9c951b29de4a744a081c3217242fc05a5087a28e3b944c1908901a22604a9c94ef29ee0a7c0e190b9210e42fe85f80b0aa97232445f8f9ca0ef33ec67e87150e1a2672aa4c00d1335551e4638fd8aa7354e44cb8243047e092caa395491306034414f81c32222263c4c886f710b6106c7e38724aa935524aa3c23f1322092ca8d91471dca4a74a5a94f712823cc44c081c52a8e111c95e898301a241daaa4c23f24ed42e68a38ee51306034414f8071211242e2aa3d4f506560714077813aaa8b265c4c78ee9283223cc7608726aa7f262406a81f4aa7354e44c1951b01a254f40e1953ea95f262432894aeaa7f260c8a38243131e092c7729089228e260c94e8941053e409ca9f8597130d550e1a783550279550620b84c2aa7b54e44c180d10486263c11f89910496451c772829d039a54f44c086f70ea63cc422290272a7f53d40be907aaa7b54e44c1829d01a20734848553b93063cc4222902700ea2602a98c9870d4e54c2a9cc51728d954de7f883e4aa6b37ec1be8dfca10f260c4c880b5016e3cc44d89086aa67025404b8fa0aa63179c7f6552f9bf623246fe552d8a2e2622a95c99929b654344c486c303e9539e2f394e6a2ab38fc77355299e7612aca8fc18d0c5a545e2fa89869d3306b44cb508fa11e09ec81a551b930e19ac33486670b4a165c2cd85a129de451c7718ee5253a546c34b8e990d222622818c14f01d2050274cc98301a2071c36e81a3034e06a44cb8e992a3a40c4a8b950910be3d344c74e99838e069c4cb81a303523a644c7905b10b61f0c07988f120f624d4798805f21313a660e381512a4a260406886dd0346069420a81a7132e07d44fa81a904863a6484d90310b161624a8f907b05360a7c79889912a52251a74cc243038e0544a92898101a21b740d181a5082a069c4cb81f513ea06a474c893511624554818858b0b12547c83d829b1e622644a94c74f07ee54a44798623098554a646d84b30c5945560d3899713ea06a40a880d12a1223641ad835d2a0e53a4316832d07aa159c77884a1092653dc1668ee9226a0a443ec915513393a660d389970352251c14f82cd1f8e547c7ec9509117e0d741ea8998aa3b0544a90c32b0281546e4c38697130e165c2d286d91312035483a81c71306546c14d805f204e05f40a1551b9e124a747729147130e165c2d285a10b36199c335951b0db2262406a9075038e19a4a7781f513ea06a4a90951caa1b54344cc551d838e41d44c1952513021b644c480d5034e547474c55279dd211d4261552581de015c0a15523962e128c58c5521931206a483a90032a1215dc2f086310bc63bc41f785270a49547e4cb82c9059a09ec47888f31c8624d445888c713320ac484082a30fb2427aa8ec9971156547274cc9971306263c36c898901aa41d480185e10486178c2f283ef07e2149c3be85251d321deca8ed4f7053e24d47e388f0aa371b644c480d520ea071c34b89832a36050c798805f21320a7c0d381a9126a265c7e3885b11e1546e4c186d91312035483a9003038e038c0788eeb2a2e546c14d805f02fa409aa8dc0ef130203a407989831322546409889910836260c4c480d502fa06940d381a9204e265c148829f0f86216ca7b894711e616343b288b1118e188c2b384c3133a11d47c087d91dd1546609e90890eda1dc484e5517930626240e3829d02fa069c0d49027132e3cc402f87c310b6426449a88f0aa2b020412d5513978a15ac5e355118ace2672841c2ab2105543e79d807700f6260424d84110985543645f9506aa1726644669506aa13069c42b8996aa0f25744cc550585620b32a81c9811dfe39448db82cd05920ac472e827504de26644c78805100e105c37b8ee908ea130c75083fea9f74204147829520c2420c77354f7a9ee52d2a78c49309423ba2a77d4ef29e24a7440a8819228e250440b8ee50396261c2cb85a50d222624a7f8151027a050c19680ef29f652d2a80c8bf12c153fe798805f296953f645e8fd8a9f753dc4c054f982ae0cac09e54f18a42))) (q (q (ReplayFast.packedGroup 6 0x42444c0842106ce28a47da85890b2639847f98f31242a3a1425c8fb09d0b3a1429085230a2e260c14e91d5131e264484889810dee108428e851122d257047589027229621dc844856520ad48464c1829d06ce0b24861921300e2459471f818d073a049c1ad522186561484291851713060a7491085230a2e260c14e921122213ace81a91851162231c774521186564842adec98300e2459471f9086a423148c290851713060a747e392112b7a1b7c0ad95bf049608fc1218991131e1bdc20b8eb2ab833cec03d9094ab7f3f1c1ad91db2136390c4cc55bd92ee28a490892191d1b068c7e65211a432148c290851713060a747e38a29082a484436f85dd1d1a260c14e90f523b6461445f8998ab771bd48b955b98eca2672adbc2cf22e2480caa789991f9347dc7e84fcdab5a3d42902cde320363782adac5210a46145c4c1829d2b6a47544c792051f9a3f2428b8983030a414aadac51713060a744cb88b3130e1a2c9028a290a463f34ad9c5e70c2156c63dc8ee89dc73b8ca7455af918a55ea715ce2b001e266aad1cfa32b4556a6ad48982ab5b1a9c4c355aba0ae5612ad4d0330eda3e9c86155a79e6216ec09d55a58b7604e2ad1c5e72301568601c841913014f969f28321028154be32195658842130279ec55522a95586ab08f3caacf316cab350eda1da55927c1cc5b2ac9437686e8c4aaab32f846004f2b9e565564783cf0721db43b47c190dda1ba4386870952e9e1b19240d94f2b9e563c32aaccf2b2ab13c1e7958f06a1db3cac8764f839e563e0a86ecf2b21b954be795952e9e3f3cac78f4f6d9e563db2acfc1e1056d56760f08374ab3707841095599856a01127bcc343042138b61d98168a2532444363511987620e2a849c3b103b93c7e78f90929edb3db488c5093a1262d5288cd11916a93c566f48f149ecf379c7b35121a2423692aadd55b2251439eaad90e6aaaf555c87350e998aa31b27b0ca6f1ec1435653790d4a1b7436c6ee4f159bde3c527b3cded1e2944866af91209e23336c7884f0d9e1a3d9c66a5129995a44a2873ccab225144ae654912aaac7329c895512d994a44b289ecca3225944ee64f913aaab3556489e5561993644f27b3cf672ac155667b38c9caab7321caad5557990a556aaaecc832ab95556640955caabf31fcaaf50df98fa557aab3cc7b2acd44d663c95669e0f3c1c89a556598ea44d27b3cf672ac93c1e63b8f679ece3162876cc5d1ecf3d9c6244f839ece31327c4cc1f1f113e1e60d8f869f0b305c7c250dda1ba3e0a7b3cf6721d943766098f679ece2fe2a97cbfd1ecf3d9c5ef4f159e2a54ba86dd0db21ba3c1c6da90dea25344a4aaa512ba256555a896d12d2ab144ee89d9562a27b44f48735561aac23264874556598e65592876d0ed181e38b2ab5c3292ad554ee223953aaa2b3bfca8a54b1a96226227e9ceff1fa53d067a08f789ccf399c4c155978d0e261aacac6e91311564e33e8986ab2308bc4c8558f8446263aac6c9571331562e0128980ab1313ec4c15257aa9e495aac3c755132156167848872ab073bf429d55819df611c2abfc757132155f6397898e9de73bcc031557b91ea265aabcc501130555de1168990aaeb3bfc12d557384662642ab8c23113213fbe01389809dc73b8c7f7556f82a20c9c09c556d930e3ab47578684aad70a641e255699dfe1e5a878c9031331404e809919f29d53fbe7f790f0aa6b18dc9428590aa9f553ca9a514985324522876d0ed187144d689a8c8caacf44d46475565a26a322a874d0e91965439e8738cc4aac7439c6635561a1ce330a86fd0df1b79437686e8dcca1b7436c6ea555fa26a3242aaed1351925556e89a8c94aab3439c6645557a1ce332aaaad0e7199954bea978dfeaaa7541c1588960aaa3221c7d3554f86fa23244cb554d932e1efc32388f69ee3153c4c04f819f02260c9f083bb0f7e1f247b850bf8fc653c2815d2851dda15042c64f8184863e0485cc697130d3e069f083b9076e0eec3df87b90f921ec43e18f7105a23e0416480d51cca42e4834902b08e63ba43f190c109f940ae32f84f920861fd43f189911dd240c477d8415084626040fd95150452397c77350b982a242e41dc83bb205613fc860cf35130d42e61dc83bd08fa11cc4c08ee901de1f8c09c8e5d9e62261c79a84fca057197c3fa87e3132240ac7748981082a13248188ea120863cc4807822b01e607f41fd4f8181a60b22a81d2850b2554a626a8fec9de33a1c7f64e7f9d3e3a8c7f653f58be6124c321862ca2ab190c817502b9322016c81550699e6210fc223902b1301541677692850bee18ba733d0131cce02e2a93c981003e26a40124e838986130479d8fbf1446409a847c4bf098249f624094f0a06312fc26487b10f723a7c7744fb1931e260c848805f1302264437b84170e5941be4c1906f1e6602daa8cd2850c5d44d63248c88a1cf261c8738cc129ca32faa97cdfb1bfa54bca9ac8cd133154bea979535132d421e4f0818ca9df3bac7f882fb06b9546e4c180d1130254e4a8d94ef228e3b8c94e8f0929ea421c89a951912823ec414f81c3206226443b686f70eca1d1c93e8665211e3a0ca9380b1016e541442d82c9059a3d0c83487c504e6399c09891552189541689a8fb1128a22d44c0876512821d1c93e87df0eda3ae420b87c32a0a4fd473f8ef10a22) (ReplayFast.packedGroup 6 0x6e48c2960726321b8426086230b1a03cc2a081391f4e3bb276fc331250e26040dc952b034610540d389970c9242b43df87c90f863f1c963898f053a49344c882432582221c43b835b213a4a1498c82ff0b1a1b6c0798fab1dbe04e40a09131116a02ac9688eeaaa57069ca9589970cca40b49168331250e26040dc81950346069420a924d2c0e461481a88c7123624c44c3961b098613048a38f3b1446432c26e95d5132221dc9428eed237a1632b0dc9870c46186c2c6918101e649940a0552b8662069ca955319a46e468494281391f4f21dc7d3552ba34a06e44cb8fc70cca1efc3e1829b131e264412192c1110e0d6c165909b05fe0f544cc924f1332265c45f952b123640ea8a3d18b1fda451c98c92851dda231431456199696136c5a45617a31640648c051db93323a8c8ed5615a9e2130ab09cefd1dd958464c3960f9f9e4602b06d03b14a63f62827c88910f24a12916d4e5245940b6816904eac174a142f8862e9dbf250c81d8edf118a40aab04c2a129c5581e4cb86452c0b23148c256039e62457ab00c9871206568aaffc3211dd5577eaef8590abfb45b49ad916ea51b42741af82fd251957ee071928cabf3016c8a955f7a70e3afc79a55f586b60d7419383212b694e8631b93a0abe718dc2f393a0abe32144af854c986065322a9ac5472a6957b63fa95ed132157c632288bf115e23f2af7cf352b1157b611d95e8abd7153caee55e9a5161fac16455e798be44d286ad0d507da3d82af2c2171dd5578e421884d1dd95786aeb8fecaa6b18dca9a92852bbf287c2c955dd8c6e540aab6d56d1dd9576e34a923aabb3163c51a85889ce339c494655d7a04e276405e55d5a06e26fc8b255d38b2628e42c655d1a5161fa43f595cfa9c62642ae6c54b2509572e4838986ab93154429f8eeca5131db494455c79e6245b2ae2c6b9117e18baae1c53f0c2142262a08eec9f6324f45258946a383231481d5183a06a29148c1553d861253227f9c6fb2ad153e67d78590ab6f45bc2d7918c9d0b3f3c908c5f12301476e8928fd0a0bb49a416451fba50a2314317522d8d862662918c479091a3ba274fc997133222fc7ec903b254e203c42388511fa2541647f95049d9b3b3474f523d8fc61fcc4c18ee91e6a11e482152439e6211048128990a48349044c452378b2228542c54ef790ea21f49424ea38c523a8c317524b899a134c4ce524182a242b2a88c5652a21542e1259222a45753c477485f30c61536e7f88f3929b5413e8279034a3eb162488291f4a4bf260c21f925ea96f52dc72d94d0a06753944cc520d93061a3c79a901ea24b1ffc89255b5a7de3baa919c0ef01c603c44c0922f20d548fe91f81ad246625e429092330a46145c4c1829d247e56d41b3920d2142484c8199091130210542ed8a292456542c2a085552482148491985230a2e260c14e923f2b6a492aa85c5db1f5216242c9909b109a21644c7827722e2480c4cc95ad0abe4074a85522b8a4248cc291851713060a74915923ea41b148c290851713060a7491985db241a48fe5149233132e25f491f92191dee176c903c1a31ea148fe291851713060a74919899712fa28a442b923f0a4248cc28b8523145256d44cb897d240e03cc42b92372066260c14e9091130215542a085db2486145c291852113060a74ada920701e648cc514899712fa215c91b85db2122260420a858b0aaa48647d489992b5a48f44c3818d0bea4604a9c9284a3eb3b4480e50a99d563a9c3174e9f9d3e42a2adfc85529893a367578628a40f265c90c85170a46260c14e923321222604514920712fa176c7464ef7a466265c4be8a290d961b347465221917e18b2919d233132e06b4291851713060a749108ef72b7d475e8a591eda50a162aadfc5210a46145c4c1829d2466265c8ea898f084256d41b392211f5203cc19590912142484c12482392b7e01fc03b91ed2b6a145c4c195bf00ee3cec2908523053a48cc4cb91d5131e42444c0836723ae4882adfc5170a42148cada92212466260c14e899706ce03cc8509213243208fc4c8824b212226048ea898f14523ea48b2818d1cd227bc7d089870bea56b4a468fed09b64134911909b0ae645c4aa7862ea4671484291851713060a7491983b92b7d4436a7888c70c5956feadf823f1322092c28b8523221a47d44c78983053a3f1c848898110b6488aad2cf312b4956fe88685210a2e260c14e8523059a3fa41e5899912da56fc4f48fbaa3eb090c1848fbaa21b148c290851713060a747e3922114523ea488685230a2e260c14e8fc723ea263c210885b246228a48fa898f10b61084882858b0a42148c28b8983053a430c79882cd1cca0b247e3898f10b610849169220a3eb486429085230a2e260c14e92012b6a01c48b28e3d1c7e261c12191f523fe3f1c9108a2901e642440c6898106d610548fd909b05f241742c58999074e476c775811d0ad64662910d2211d320cac29085172b6a48844cb85232422148411f89910496148c28b8983053a265c8ea898f08420d9c84889810dee3a1436c86df0d9a17442ee95b7244612e490a94f91fe604e473e8e451cc203c417b8eeaab6f148c290851713060a7484889810842265c1b38fa9213639847f98f31242a45a4ae0848708ea4594adb9533231654f48e0914a9d0b1484291851713060a744cb91d5131e)) (q (ReplayFast.packedGroup 6 0x1a844bb888b219e28a483e8fc5116622c498188d92d0259fab41c9071dd95a0645788b1118e3ba44829284acff1744b3ec88b0d4246840e1967b92ee48e44c388c726821a9c915567981da03ec2c8567784860b2ab3ac6a729e218c2940c4ab096245aa82ec98f048641742918521059541764cc93371322222c4c7905d2502261ab39c9eb0b7d41764cc85210a2e28a429185d10d622664a04905cace34a14b37d4f10c5141763508977130626648fc88b311624c0c44590cf20ba22fc7e8505d930647dc99a807f2aea45940ff898120ba545c7f684db130d4176843905d25dd59b62d49180acd7260c28b925ea947264437b94a2acd33b447538eecaccf18bc7628630accb43ec99554ad8c9206b40d194ad132d598e12582c8acbb4a2c848565f847a0c0c1b154cb834e532ab09d2a1130d3d769798de4a35726048d580191eb93a1674289869d5f452c75795dea09f08148275655acaa33f2b2bc4811dd1532e4458991132e532c3248925132e25d44b189992cae220c4458991047e24a44478a3f111221e4b09965f2cc24a142c88faf118a55ec96b84bd2cb9598632491ecacbf220c43c8889147e223c4928929132e25d44b189991116264411f89772cae584c3248a312c7a0574441888b132208fc447835b06be19244cb8421131e27c417f90ad1fe20f5477e82cb24f64694ad756138c92265c0f680cd01aa0d7c1ad92852cba28c42da858d22da108425d898f2af60bfc46296131fe159764cb858b0b2216e47d7916d118a12ecabd565b9db63ebab2cc58b14621632742ce851dd9595e441888b132208fc447815902120d6ab2ac71319f5594e3d587b31dd148c64c192312bdd594651384c6ac9f01cc773564d930e231c4628f351f9e57528c1d183132d592e3188a470c55592632192852bbd591ea7595772ae63cc484a86ff1301591631184c0ab53005c4c0551b8aca159c82b92849d2737ac7fb8f66ac1f214c45b9172a51333f43888cfa9f7f1f7c39c917cac7358e40d38517130606e47df92892c1e261aaa5c297219e418486b954aac1f145c32c86e3132e216c3e19185263622bc36a86dd1f7e1b8421081a30b164a142b48619120e583c4c181b91d26433c848951b23014a264c192892b51590e98288b92c8253c2b1dc4872c7559064c385e7291958fe1ea835cac7358e44bb93e0ac7b4a142c6563ba9e21302890d05f251a04f2b1cd63927c1573e40982c8a9331fd449e524ba49645ba74ec32505fa0d6a919c35d06b60c947f84ecba2da3b2c8215637a04a04f4722928cac7358e432f9636ac7358e4210865f0f8613048209233130603342e881bd0bb6092c36d90750cbe216c8878e9d2932183c98292669d3b260c066910f037a3a7479d87c306b64a1c1d08981230a121c7628ee92b9e2504988c909130d573e4c187df053e573aa4cc5d11306033488785d90b9a3cec193832d13221d94a4c8981090e3ca64c8849b092e53c44ce87df086a1cec84c54998ba2260c066910f037a1b6c83a80ef00ae424481b90cf260a435c45a818d03ca450471f94092932425a919c6db0bb217342e890750cbe410421087c309824bdc4c08481093653c43f192331f823ca44c35233abf2454c4c890f90eca492ab1cc65f208210843e184c11d3a58e483a85db0ba217342ec86db0da20cac919898325ee12044c095f922a62644798876509361284a78924b262148ce12594c70656197c82081bb08421f0c2608e9d1e76216c14e80cd0742499c81a9185116a4d847629287078a3ba44c09233224206348b29517291958e632d963788421f0c260885b2c6b068c0d3858b2c67188c8c251218f864bda86dc9890d1e464a795c9031fa145060a1914102713bd615182cea5334a6477a8f2a9e0f4a6477a8f06a1c33bd494c90e09e4b3bd47924f6d9dea3db2979d2f321b54bd697a9120a1db4a6477a90eca1bb3bd494c90dca28345047248eeaa51b4a341ad5631a9e218b2b17c883110a04e2b16d4e50d622662adace792b6958ae3b6877106b53e564cb87b10c8e231c7ca523d93061a5c91e52b39e6211149599026ac534bf4a7b56278c421302b12c5f32b2d529e4cc88bf2b194a564c084470b6e138c2dd89910b121644ab48623040e131494a94a6ac473fc496056218af618a2b0fc9832af228bc8b6561d9c96562aaeac987231629048c65147a9e23ba446394beac37080c37c898ea5a3349c3a08d24a32b26648ca9179264e0e9c7754fa78b1a188cabd51fd86d647f2779c245006a3bca98cc1a5131150363799568a7574eaca069094a05b493ca86510f9d26054488755fb8d5a1bc2749d52b03720544749554d917e5532749c331251629544c8823f00be0d6c84e835f208e04e409e8e932bf556a63bc95a8aa570544a9554c9a50a39ea908c201209f03e47fa4f1fa2663baa790c6a70de13db67b68f211e3d4ab68b492ad212954aea95910f910a06e4441910f25724a1c079898127c2105432488571dee163276fd22d0c6217c44c3552b834e54ac447888b13223b7c0dc823f06b6426c0d18649111221e482785d1250a581ca7c504fa06a246c43c8a3f215a48b4827960724f63ebc2c889870b52484276fcedf132e4b5c3de94c9131d3b7e3df87c9258d54ae0dc952b034e265c0d181a50c9242b41988edf249a40b49438981082a) (q (ReplayFast.packedGroup 6 0x126c24b94ccad2b3cc43fc80af22d942163fc92bd053a45b276bc1a70bb62622b49d69313223b5c0bd898300be260c9b5818524a1590e4c38f8b120e5842a96c1a72a593b5ea9693a191664f82a94c987121254a2b49c17b2d254c5e4838903262e4e82b49d3030c0e18042ff860d0c1e22cc45c88b7132e5a4c76b907528da03bcb21888d125e222c09c8f3100ae4d7ab21c8b3132e066c98186070c0217fc306860f116622e445b96931dae06144cb936b20ea51b436680ef0dbe148428b89832c861744a92934f00ae421481b8139035e5a548b8954f0c5a4e8448294f0ad2b0c9c181834f131e5a54b0093211331590e4cb91a504fa09dc4c789830842130c9a780572c8640da76bc18526d6265c0d381af035a262428b85110a3a3b5ca5791a504ee263caef8fb308425924a8d9687098621dca78965d21323cc4b4854af932e066c0d694af10ee57749428fb5096245c4aa7862aa95f4dac4cb81a71312145c76b819b035a5974a57898f1f9a0c0ca6a91709f9b3f344c454d58a424dac4b389791332090ca6a54af9312145c28e851126d6577c7d9951b213642648b88f312a9e40dca5786d30c5a57aea4694f0ad274c0c303860d0c1e22cc9b586010bfe22e445b8981030a265c0d381ad1312147429085170a2210544c1921b2d26164caf5951b10ee5a5c4c786f7212a4a7c948933f2a221d94a7b56978c1a22cc4cb81ad082a18042c4909b034e262428b89830a424dac303930304ee4b648b89697295f52bc4c3569784ee249c4b3897929ee266412394d585960f4494b924793da0d8ab49c997034e26240d78517130626040d684150a22148428e819b26d6061436686df267e5a4c923928510ee53544c791d52b964212a6ad28510ee486c4c189810dee485484a9027253e4a44a6a9084a48f53a4923858ca9ab4a14a88876529a95a5684b9643291a3bec8269684ad27260c20a91a504ee5a144c794f1242a5a46a469036a0df41bc82e8986ac9f0204b27568f918a4e82b46c999244222fc7668fd0a207106c8815235a46a3f42b45d22d21594ace21f92b2ad13499409e56878c3a15ec2615685898615d4318534591b215dc31755ffabfe53dab40d28b2a5539564c187f925fd3c563d884a1098957fe3b98151048e3fc41ae92c105f257fa94acf31252959c632c9670a5e74bcc78a51e79da2479a959d2b31305398673089969d2f3a5c72a560f8aa2583a8fec32323f958260e69608a48710fc921519b8a8e466a992c55126493efe4828fbeab4f03ccad355a581e656927e2d1850c461632b3dc98108fa59eab11c1510656588a9a3c70122e559ee20a8981088242529a1c881127941764818feca48f553c84d9170aa070af48bb50f3a14e0d82b3ec6a70bce599a992c8870dea583a769cd052223340468c8d151a623e42a52c7fd2949552e220916ca123260c28c916ca1a3262429092e193121a9c8c94f63aa9e435c4a5899929ca3e7285ec9890c7e1ac48c95651aca212faaa6d54d132d47e602d813ea66f3114a8b8c46a24f599c8938630a28b553c8a253498a424d2499b8a292b5a47e42e890bcac2f261c81a9185118e231445888af1f9e3bb4b0b8ee8a46739ac1809232a40f0cd418f8fe8a17b42f44bb86a1240d47e62e891f89f2334b47c88f8f1ec5585e4839616a3cf3bb4b348eab0c6147e6ad68a2912ee1a847a881a70a42145c2918a29266e47e48f395ad25c2090c12589830d4225dc7a881b913321f0c0d181e521a2216c98d842113024614458954521223becaa552e18d4225dc7a892e1222225dc3508983260a22bc45888b5053626443e181b91da626640f2885b230a553c992967ca2231a844bb89831ea206e40d190d122213b4e4c189770d4222cc2ab930522214b860d38f50a6970ab44cd4ea7a9e218aab3ec98312ee1a8416582c920fa433cb3e89871d4e3b6cb4151e7a3f2145c291852112ee1a8498891e71306264414d89991fce260c83e89910536017c0e19026ac6b4a14b2c4f639d264eb46ad8f629daf260c14d9078a3f347e44c351e791161f7c4a04e8d917e3a3491051f9a66e1f0c51489770d42240c35691f9128a222443c91e71dae3a128fcd3370a2e28a42e891f89de34d6c77851f98d4225dc4c188b323f21ab47a888b50f86216c2109635295a42f2b1ad19b2a2e27bcb1a9220a66f148451485230a2e263c99b87c904ee27f49a5899925c23b4c9a589990d421744a5652e1a69626644c7933713fa145c4c18a291116264414d85d10d42222c447898325c2260443c888921e63cfe35094aca697263c99b89fd0a2e260c514934b1112220c44788791116264414d92e11302174479f84150a92540a9a5c98f0a424cdc28b8a290a4625dc9a589870ba2068ca58534d9f9e462cacb89070be23bb29a5c2770f92260c4bb86a1269609a413b87c9130625dc35088b5116222bc4598987269a0a6c86790971322491c2a4905d1301491e03889070ba225dc35092471dda4d0c0e1855f2cf64d1a82ec9091df63ba4038890701f63ebc4619346a66f263c2908517130628a429189770d424cdc4c8888b20ba3f1498188b1115e22cc12182cb059241f48679681268a261c9a3c88b12ee1a849a08907268e59c2b3fc8471f5d59c63539670ad03148428b89830a46090c164829705960a8c1538ee71df6) (ReplayFast.packedGroup 6 0x46648a5810725b558ae4c7928b06b60d84b15824904720aec19f915d1d7645347ce899b1d863b042dd85b706f61a9c0188eaf0c594ce64c08989216a43cc81f898f1c7a3d3c21290390df238fc3599339064e04947f1820f2126263c4c485470ba24c94b72835d04960aec8ae93631d8259c2b72c9890d660cfc7f881db1dfa46648a580fd25b54ce681c903f06b605141b082c507a645c499c96e4adcf261c4c4915112f6502c23b848b144a4fdc9fe847f090a260479d8057281e5b9c933936b01925ad4a03898f2aca426c210941120955596064936b1302500c7fb8ee9209a1284ab25407a52e09dca0392c4ad6b03249b5898912ce2604b5a96e321360bf4181898f08424484a08cfc12821448602b905f22423fc48bc56e3818a032c064936b1302015c4c494032dc603bc7fb833d067e0d0409c81431dd20c9c71a8ff113363bf4007810f1dde3d3ca028033131e1a9c826919127f213042e685d92296126448395aaad6b03249b596e71312259c4bd89810d664644b5a909b05fa0c0c4c78421264a5ba4a08cff728215ad64c0805728063fdc77480ef0272050c35980c926d65ad494b835d131e0b04210904d26c64fe42bb967cad6b0c9c1ea83471fe20b4477e810f234a09dca99937b2316263c9fc890722955b9e4c4896713025b9cb5a8303131e0c1499282fd21360a5c94596eb0d4e456ab75c6a72dd15ad614b928b1302015ca018ff7127e3ba486b89071e025ad407793550272050c81f8327131e413435396e4adcf0a5c945898913021accb73909b060a0bf4181898f264a5ba48adc98f08424c947fb893f1dd241344838f0122b64d543878eed0bda14fcacb8ead0b195ba67e0891520ce179c8f956e793121acc14b928b1302015ca018ff7127e3ba44838f01212e4d540778139028640fc193898f209a5b964c78e37264a3e8cacb85ed25e7452c9798eeca80f0f2c1a382d0a1e704d48795151944a4ff44c4898722a241d47ebc6a71ea145469fe91511fae501a8a8c48513024ff44c38a2522a2499c9b592e0a2a3015c9828fc122a15b8e1ae9179858245e288dc4ab0c594bd69db8b48a97f556480096e118be44d48968f6b27d247949f98f0f27f7325c89d53d9a23a3ffa7aec15126253fde48487df127d4bce387915aa7ef070c9fb4f8fa392346c85d8d2b1f1e34a49f18f8d234e5b7c6d690e31b564bcc7fb8f5ca7ef4fdc9dd93d912e6265c4bc946ca7b34fdc9ec93fb1332261c0e785e7110248b40668605144a122c23b93411dd2449ca788f01297e3b6c933898708fe3cec945829721de4ef445b8eed1f963ab481b93552b2d4fee44093fb27ed4b9677494f125c94fde9ec89890d664fda94cc6f522ad4b96465862ca66f4cdc97292989e0f4cdc9728f06a1c34b9487053ada75a4bd2876d2e5266e43b286ed2e5266e43727ffd3371ffd402e8059337223543a699b900b21d15b8699b8c4eadbf4eb46ac4f2d9e5a301a9eecf2d18113f3699b8c50a7bf4cdc62953e3a75a356a9c8d3ad1ab93c8e7918bd29c5738ac9c853d9a7b24f8c9ef56b593320a5cb5a9096a7bf4f644c480cd27be51b49ecd3d91f9a4eec9ec93dd1f9b265c4be848b08ee220434e88b31d923e5477453d992f23cec9ec8a2508fe122c79d88810d3a3f34066819d1f96409c94590ef0bfa22dc4c39341277a5b7694296749f9b1a7451285db1f995ad683096b4aa63261c3459530adb71ee4a784e7b8cb239ea9e9cd0127a555b676e956cab9f092c94595ceadb3266479586b927ea4492b6bc9830d4a111cac456d5925e54aa799cf251e363d845a58b492c2638f47998982a017402c796cf231e5a544c5e956d3a0c247fab68c9970f864614310952eab1700ecac556cf8c361312b66c05b295d3be668c8d011a62345477c8f90ad973a4c86c56c9a5a23bb282ec9870d724172b63c303252e090c8b883d105953b8691686a721594ece9d98ee12a0d58569b7911f2c295b1602d9637865a08fcb1b56c3837a033414d9266a94b366ca528d9cad830cb49da56bfa29658f2b5ec58d2b764a12b0ad04d2c29476614d91d8ad171b5cb4556bb89b64132b5cd04d2d323ba2b5bd4f126555ad61bc8f9cad67224cac256b1a0ae52d2b24c9830fea5922b57c9892d5b1a9c31f9190ad5741d4b459344ad533ef4b0356a78ba25a92b3fc87911124a14b2c967f0b25596e2c4965b2cb15a963468f20ad47039c77554e393060a6ca714f2b93321ae479554e3930606dca7156a18bb618f4378566f918e447c9b786472cdd5a7e7518ee8a12b265c3209094aa23260c8b69511203d4a462a7847b25215a76b4986070de15a3e7c5968ea45308f4914557383fa55ca94fc7bf234a1f0c4c78299253d58467d49610ad373cc4223900ead333f54a06563fad2e58fa94ec9870d4e179ca98929d2b2d48369068986aa231fc479a560dac1a265a8e0c997108e4702a90d0750ba25482819c857207557e6afc8990a713193c9c2938920654a462f78610a53f08ec1645095932e22fc4b68fd8a577426c7de92bb06c558b60f390752c5a3d42b4bc1e720ea3e5c8c88a4f2065535632088c723094c7e245940cacbb0324b2e909704da4c7ab2ec2cd059209cc8305649888e45b27d9c1a3131152be0a89024a6434caca7884812ad155f68ae8a1f2af95806a7884c4a99b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23fc4a04f759e5a40249ef8c6720165554aad8f0b1e4646e47ba8f7f179e2fac6018fdf1f9a318c86f913d1ed64fa4685911317ca2ffc80096e118be44d489d8f0f27e6341c8f28d1f26e655847c18fff223a3df47b98f1b162e2c6425384a924a94f6678d93d8ab2b565451b9192a53b26242e886a11ea1567ea048fd0a9fb265c774965329f93d7e4a196d51281489ea8b862aa9d717c47de51cb9a6e3ad48e54e67aa3653da74ac23d208d458eb0c92829f1f3d445149594ac0b265c4229604a85750ac7c7560d932e1904b0650179322432c37b87df2afe405c4a0538580be4942743d35b1d0e565ab0bc997243e585a8e5cd2523c942d650984c0a65b1904970542ba8565582a14d36b018e464aa11d1a91eea3dfc5e78be517fe55645fb8f7d0cf63dcc5a58f1aa4c31f74930560d917e5832839c99920e6563448088cb1dd15076a55941d1dd14f667b993d89deb0a4477a542b9ffe3e0a9f1cf7d16ca3dca9ecd5611efa4f647c14f199e324f8a9fec5692bbd58b6b16848513024ff4a15562dac5a508c9fe9428a8472624a12962dac5a12144c093fd1322016423f8f3b284606e4b16d62d265a42d44c486b3144a1a748e5562da65a25e44c4532da65a42d44c486b3090a26049fe899100b2289423f848b08ee3cec34e91932c5a4e14290829b047e458c7a182cd1d2a399c19689890d6653ac1af92271ebe0f544cc81d923ee077cacf82b2a65b4ff44c8898912f608fc14d896713321a7485a86b3090a260402c8a2508fe3cec996832d24e6261c8239263040e4a749b584b90dbe458c9638fe72a660f541b1909b1f6a44142c5917b0bf2154476e96831fd94a76196823f0536262434e9697229e0d7c1ea839d05a14cb69fe8991047e0c149965251a6d64942b61c7dd2d85446e4828946ad8724044a350b5a16a4ff4b618990a6ef41d42ed90aca83b24044a155fb8a421744afd50b5931212144c093fd13220164512847f1e761a744c390b520ea50744cc93770536053c35385e723223d4488d936b096e458c11f91d5258e263ca999531253a435c48a8fa50692411c10282072192583c77e91d6a16b4ff44c48f3b090a11dc245847f144a261c85a8e9d12f21a742ed8fd69d3b26444c08059065a0a6c74e823f258a55dc823835f213a263c89982071dd63bf4072813f021e0a6c4c4869d27764dac2909163258e54cc35385e72b2d4eee4c4869d0d4e179c9709181122a2424483960f1dd253c49428eed119e18ca85ac9871312289485a89790bae52c285ad3fd132228944c490b527a54d9688e8f0f1ffe4fcc7c18d072ac24d92afdc9712bf54ff69fe93bb1cad3b8e7719506a0a73b9c830826905a1537602b94dca7ef3cc484c510da21a3ba29dbd3b71dd1395e4c48e571332259c34e93fd090a260479d93f700ae414c85e53f783924ff272bce5721364ff49fb89890d3a12144c08a2508fe122c23b8f3b053a015c0e6832b24ce414ca0780c923ba26249ed81cd00ae0cac14e869d0272419c82f8e6f214e4b349c582c1131e4c94ad1931d2326412c3599050ab470cac0e68057027239bc833869d1232568a72bd3fd27ee12145128f3b1cae262434e8981039a0cac9ff805720a641d48a354dd829e537272bd3fd13121a745128f3b1cae17447e59053228f56b48c856df86ee0b1c8b84f8d9f1a5b7a72bc1cd27f95b2eb6590a4a7a70cb48a75077931e344483b93d29df306c44cb5289931e34449448ef8a82b090c845533189b226729e9cd1927a54d2e157934a9d3b08fc74e56e7a0025b829fec1c327f9568e4c386a72b45502e76c9158a7fb4ff4512848b08ee502c06696e7132e22cc0a89331133250544458e57215a451c7fb8986a82b11dc2458a2527fa5b9c4cb88b326622664242940b02a203344c0926725165054982893f27824c448a34e57a7fa395cb73c1a728174ff42428981144a122c23b898928165b9c4cb897711664e9486b93c91d92426c7a38f4b09721f0c3d8954f129a464c4c78ee90d6641129e4d0d7132e22cc4c48977090a2604512847f1e7641d4b16925b1f2e3d4425c89511fb2553c9e48f629d935b9c4cb88b327fa26244bb940b08ee122c51293f7090a2604a018ec91dd2551e3d89546adcf183cb73511b9312553c1bd86a722365aba81cc37722e15b9e51293fd1312261cb7390752072122c23b93fd130e454451296e708fe121479d90f31f96222c7fb8ee91e02409c9459097127e241c71e9075029e27b4095811f1e4e40fc85b8589131e214ca9a50f388fe3cec7e5940ea2a35b9c83a8987131228949fe915120734dac81c5151a4ce0a5c945847709164ff48a896e7029e3cec23f84851302015ca079075130e43cc7748f01212e4d548c6893f120e03bc81f8e37131e413499292f30a7e57728c6c98110ee2454077907b207e38dc4c7904d25e617b42cf918ca1e7262479d847f090a260402b940f130e242426e9530adcf261c51293fd2dce43cc9b589890ba240e63539190a5e7263c99292f2a1e7122c23b93fd130e5b9c4458ff71dd23c0451293f7131242d48a8897712ce502c242898108fe3cec02b90f324ce503c945829b052e425c49f9355012238fc71e8093207e40e486b89071e9e263c37c8425209a4ce4b158321064e049496d85470ba24c948cc52dba1920ddc77551999dfa) (ReplayFast.packedGroup 6 0x4994a928980a617144c28f885723424c2c82d95d90b224dfc4c0898f082600ec2b292851322015c8af90570ee6080cabf507982a22622affc989019a57fc94587eb131206e43f4899120f226043f387dd1d2a265c32281a50f7e53c420a805f1d0557fe4c481a51d2a265c3228987131254ac7d888b1115e06e40ca81511dc257fc930d3bd24c24f5aaffc9890372261c74a89972a561efc9a28fb1115e06540a890ad19a2315c5ee95131e4638e460193dd18ce402c63795552ab63c2ca918b31235219144588e011c1a3e4c34a8697181a2d947ef943918c62f3c86f8be522562ffc78996e718be44d4896939b1a16444caff8f3b00f601fc038817d1302458c9bf84151e36264469b8c971d3a50b4806913b092653c488e9413294a3c0c8f78fff1a0e3b9c8d88f831a3e4a4cab08d2f1a0242ec7b48d1b1a5a34a478c8f8d234e438c6d793ad25ea22fcb65d6cb13314bd663795231d2a265c3df86452a2638045ee89871c1a461497a96d8abff334462b8bdd2a263c8c4c38e95132e2624a958fb1115e1efc9a28e3918064f74633819518de555434a8c0d1fbe318c86f912b1e26402caad8f0b2a462cc48d4869716ca50e45e78be517fe5b9c62f9135225a4e6c68591130372054477090ad116238047068f932bfe22fc4638999214a586486c8f1b192e3a4ca16913b223a504c7ff8d071f06347cab091c92176346ca2a8645132234dc7b291ef25a24f5e9429390abff261c34b8b650d2a30344c4815118de3a544cb8fb1115e1efc9a28e392a462cc4322951311624c0c0dc8cd11c022f7470691852db24fd442d9449131e264469b8c9725ea53c49c895ff0af6130297ac85b1a26315c7918c031fbe318c86f91a928722f3c5f28bff2dce317c89a912d273644eca098d071a324f74633955522563c4c6858d1d2136402caad8f0b22263e4c97a91ef1e3650b488e8fff1f0655848e490bb1eca3a4c86c9269214a0f641ae55ff8a26147c4c8864527224434a8d9517031a038c07780f12bfe260274ad46d0c7a261c34881a721a152a68a5898e9d8f26443b987e91d8e206a7afc49b0822130285ad22313013b1ea7b8ec7216958a64c887732c5142d6b0094f1216955de0779576a35726048d59097269d52ae79d807b1302105491b86231d395ac64c887732d6147b64c887731ccd578eaf191eca9f34a14a7c55058c465962b54c6c10d7e43ea9a2c997108e581aa7ec99710a222bc8c153d593e645c2a0ec24b29ed445e88b8997130e50749ea94fd0f7e240c83a86910d4e265c31e927f291251249a289910be2511c9c153d58a42265c3df89870d2218f4970899727aa22c44579303133250742e890750d4e070c92296a9131e216ca6a95050fba2474ae894ab018e3bc4b005505932e261ca0e869120ea17444cc93d5260622bc31e92452d5254144c7885b230a553cb0292e103ca3d7ca5455058ba241d40e195049ebf22bc3488efd1dda241c0f88f5ead53070cb54928b0fd2264474a937f047a4f5ca3456a9932e090c93a8fc106420c9c9de94671dfa5aa477653d5930e507483a86910c7a265c3df899727aa40d43f494491321507634886a70c7a148437854fd8d62265c45f90750c7a425481d87b30f5615dc4288ea329fa5074a5591252d861b6c74f8f88a9531b6c4cc8ff12952432486b95011f820cb49c18990aa0341d4161835eaa0b03c4193937f2882264480689809d3f1ac44cb88bf0c7a470474f950506822484a804f899f824192b22c4152c8a48da88bc9870d2218f40ca90d0a75b4eb488b53dda7ba3e22796cf2d20114fa69ee90089e473c8c5f44f119e224fa27c4cf8927bd402680493de9f0f3e1c7e64fdf9fbe3f32b47c98326aa459294ac4e925295aae47296aaac1f191cb0756c7ad8e265a98bd54f262d494628b9250ad334dbcb4c56878af25a1a9a2c58326893d467a88988a1b7436c4c456e1a0ea5b82996d32d131157ee34695fa9ebb22047ae5615a1625852b6ac9252da94c7e3db931ead3b1804b4e54d5a9aa265a7e1cfc32d1d590e7f29642abe3258caf84f7d81e6156aacad59513113e3e7c78988a81f503c4c1557daafa263a8fec0f923f95826b048982a6871a8c9a14f739ee6437c7be94bea6871fd49a14e9f93321ac44cb865b1d3e4a9c8c7565397ee04445fa541d8f665072953c8bf0cb6425481d92a70aee3a8aa82d6c3128e5414b294f518d4e1a447a850678fde45328eec6a723b9499e48092669fa71ee47e953db909a15542c451dd8d223e3a74ac99100be0cb474a4e7b8abe39ea933c7df128d436e28b90daadc316ac08881409f0b3e14b70523ba4762662733c9911cce48da72bc9870d22241c8f953bb9c1a436291ac999117e48d4a535221aa2e1ac49104f67898618948c24f6baa2e0644a8c5205a40a3bb47b58f66a267174c9775577aa2e06329c8d66f24553da67b493909faf02ac09c560f920223fcb0753539a2a4d4a86ad0d5130157ee32c95fa9d3b130c51584c8a3af191c3509349276d583ea788e8d1dd94ede35886f0a617215c9855619969258649db56839332243492a4fe78a26125c262525593321ae4a8653f39e62411aadfc9970f8656fa787c7db0fca3ba2a79c8ff112253ca800d1af297d4d964c38c971c7244ec9b24f6ba5a24792b13d627230943f607790fc9eff)) (q (ReplayFast.packedGroup 6 0x51ee95691d2ab774a2c15d894721ae45daa45d4792915487e2ca85a71f9e487cadd5261a4c2261a806cc0327b94fc65e793f0aa57265c32290d12b5e3eba868c64511ba211c428960a9ee7318c7b9518f8d2a242449f56bd8c861084b5e51fb9f1647eaa3cd479130e463c4cb81a7131219248684e9588422164aec518fa31e41d43df8e95039254ac0798a3126fe2644195940113024034a3d8ed7258951ee74a81c9231e41d4a958a3101e64dfc4c887bf065650044c0900d28f61fa42be857f130e197c8c28f21248a090c45f88c7133252ac0d29275097e13047af88a70bbe173c86584972c513c8674a81c9231e3c84a958a31065615fc32f87bf206a247c2b79075280226042aa80f326fe264480681410fd256942be898726d6400c29085132a9a42b44c49319032a2664916910f2cde4d1481592652d624e2c1a0958528b21ce491556b18afa22ac2e796b1229a126c1fb8e9caa57261ca9594890cbe52040d39048a9031484a365489aa563a548c790750cbe1efc195924d2911553632f87bf24fe41d49b58521215a26240ca922d117e390caa6909b10ae21442bb960b121a52048ed95c524aa48d49d98eb9290a44e490788112afd520642d898f10ae5202a95c9872956069c74a832b130e52ac8c7947b1e421efc74a952b22aa419483a85b30b5643f2832d075249943f632f9245130e072487e80cd1dc1455632f9075039250044c08415034a13047e2885b26ce263aa95c987133252ac8c7907528f63c8432f87bf1d2a07249b586e1215a4c64a958f3b00f6260420a8e9d22aa3f12a95d18f1332261ca55952b1d2a0724370936b20ea42b4790918f245a41d4a3d865f0f7e3a540e485b30b56455487ed185206a247c8c095170c32063487e9658aa573a540e4918f0dc24dac83a9319215a51ec790865f0f7e50044c084152a563cec0be8e9d201e3f140559065079a0f12a95ce950392463c83a940113024dac37090ad245a51f498c947b2a56144c28c90031e421efcb048991201a4d9c3df8991201a105483a865f230a40d42c68fc5118e24dc8cb85670c325a1478790cb24ea4bf4a0e54ab9312197c868c69121a1463e74a832b231d59161c19176a31f463c066964529563a548c7865f27ce07244c395fb10b6263c42b8151290242b48328195245a5a0ab22c7bf0cbe4f9c8c781a7291152ae8c78f210cbe1efca558e9503920544a008981249a59128c7c65f29564f9c4c486b1231d52aea55943b10b6263c42b852113124dac9f3865f1d2a07240a8938b215a065491689872d0722fc42888472c16226cb4154aba876216c4c788570a424dac9f38e95039252064c4815124820f649c5543b8a424f9c3df946d1c854f9e9f3943b019a468aa1dc65f130e50eca40865f130e50ec0d38e9528f6261c3df94ab27ce197c81a9245039246840c6951729624d140a88ee1053a0f1445789392c2154ae49d952aa9573a540e4936b133214844c4851927ce51ec3df924102a207440e981a7130e4d14a55885710a2216c83290f528923f3c4c7833d079a09144c883c52d021a54959807b02fa05c40558981233605142229672a5670724959898101de015c97c8e2b206d4ace2a492b30b7d52ae79087bf1d2a07249b589990a4251f44c481a7268a49044c381a503a2054428c93e728f6197c8d092ef230a2604a558057031a40dc0a28e3f1c9238d42cc943d02da46fc0898f0929fa53e29f3c9991e42197c3df8e9527ce3f740a89287130251fc9b39645834a069cb229184a7cf51ec74a81c926d61484920898902a24f9c8aad065079a0a741e253e79e4214844c48151250e2604a3f84150f7e3a540e4936b034e4d140d2910f0a26147ca3d865f206a46149f39155295648dc79e902b126e56942b385652d62399c1259274a8f751ec4c494651d2951de0969026a8f7197c3df8e95221651eca3b8e94ab8b2664ae292550be2406ab05d60b1dd9433679c8360aba32d947ba4f0f8b9e264420a858d1f8a159cb42847521963c3cb145261a4ca044a790cf21130d57fe150832907893c867d986a70d22068c790566d924659b274ace950346261caff869124c13e967ed91311f493cde7508f36a4c319248684f218a4219748c951178c7e4b82affcfb31d2b3a544cb95ff0cb6261c3488521222e176c79055ff8c92262406695ff13124984441910ea4c326240d28e95132e57fc42b939711621efc4c481b924c24a2c3ee87e92ba243344c880a325be53c474152619d2a265caff8857272e22c445789890372261c83c90ad032a48b49308989037241e474a89970f7e57fc42b8987272e22c48c2869526163cec03d817d236a543ca558fe71302147c2e784151d3a53c49bf9628a61726240dc9079032a261c74a89972bfe215c9cb88af0f7e4d1445886950d2e292c8568e4313324c0c98589870d2e1a5474a89970f7e57fc42b89890372390c4cc90ad272e22c4457930323da2604a2a8ec6a3db06e407794c103194c2e289851f245a215c0dc930b01e64dfc0c689910ee653044c08415205647b4a7b856f0e724e42a60c1d10372015ca009525206e55bc1908fa31c9238d40898e3f022a52e4a60530b8a26147c98588ab1146574c8b194551321458e942951b22c65614a7f832d2d11574eae9841509622604abb8630a2c74a14a8d958529ee) (ReplayFast.packedGroup 6 0x27b41ae50878d6242543dc960f210d47eea3c897720b622fc3588e4320761f0c8d28fc7131e0b2c14b945f2b3d416e934824320b5525e8c39455132225dc324947925564e4c35888bf292e27cc0cd83a3031a0b24a8b928b23f6546443b8ecca92f461c45f86b128aa26449c992ab28b225dc32494972136215c423944f2c1e421c981818d2a2e4884a8c94f110ee1f7c766cecd130d421e45f86b112ee51e484a91a51f8e0b2c9458297266a554c4a38fd106823f041b1544fa30e5154a275497a30e22fc358947928aa26449c992ab12ee1924721903b234a4c0c164818d24724a2ca8b951910ee3d62b14cfc1288e4c4c0a08efd05fe4b328c3c9770c9251e44cc91872c522604077805728be263ca4b81a713e64cec0c68e3f281e522e4c393d78d4e436aa2fc98100ae03bca3c908b280a517c752940f017a06343519303260a3f0488794411fc1525e4bb86490f86525c98d94fd2c0a41ec98188b1031a545c771c9870d4e4994771890712124f5ab14d187133258a4a2a899112ee192420a92ab291603cc9b4817f01de03c40718ff1210e4fac83f909b234251449ab9285131e1bdcb3d902725163d62a45d455132251648c3899912ee1924a3c948b2446069c4f9933b0742063477d9517130e1a4435391dd221a41d476b93132681488ea45945513224aaca2c9187133225dc32494792446216c423898f21163bec7a9930311b20634a8b89870d221a9cb05910d10ee4d027a9d22328aa2644a2c918710b6263c4bb8f532b7547061938ff0ab7751544c89459230e216c4c789770c923f6446395baa447522cb14945513224aac20a9459230e26644bb864928f2488c4c7908b1df64704981818d2a2e261c34886a7221a47ec9a0911b90ee40aa8e0d2ab082a51648e0918320561ec443b8ee90fbe446a911d48b2c5251544c892ab082a461c4cc89770c9251e43e1931b2c0a4c0c815818d10ee488c8458efb1e425a32911d51710ee1f0c4bb86492446432c04795cf1eb1522ea2a899128b2461c4bb94972472263c9818f530c9225dca2a8991230e066ca2c8fd9130e231ca454f538f6256ea8c3d62928aa26444bb824b24d209241219393131e26043e1842101de015c8ab907b0de61be48c3915f1ea6392c046803f0082566471681b5292e3c344f9818d1d4a50f2786d4970c924c6ca6a8f0d2606443c0c694ab2879525e3249496a8ab25dc32494790536515402f92df24a21a8c11f82c9011e4694997898101de56b4a01d4af2325564e45f8977207622c499a8f2b130d567e45893352b3d3b8e3489180ad1b25dca0c918329aa22c47745087a5563f04440887706be4a1495d9075246d428e14d805f01793b3635394532c1558364c887f5294558a64bb864913c2065c0d696291332053c9bf89912c1a3fa4766898100ae4864a0490cf2146409a766c64912ee27840cb814f26fe2644b148999117e1ac4a2c8ecd260622bc843951728125a347714ecd93c2053c9bf89912c5252844cc560d933222fc35889770486263c3e1960d2c0a4c0c45788b12c1e421c7e8951724423b34771cee32b2558a64f0814f26fe2644b14940325724cf44c094dd2a4a0c9c19094ef1c9206344c3930328894cf695c864912ee27840d681ab032e053c9bf899128063fa4b149459267a4c0c8438f952a2e591299ed4792c1a4cf49339487131d4ae6a01962913c2053c9bf8991035a25dc3249479257256fc4c0898f00ae422ca0293431d4a4c0c0c65403832e58a445f86b113c2053c9bf8991035a068c4bb86490486263c3e1960d2b7e58147219303115e22c484d90872c1e545c91094e929e21f7ca0192191281500e7e08877280624c4a2381392cd242f47588f31250158a64f0814f26fe26440d689770c9258a47f4913713025374a92832706424c64a778e49031a261c98195470fde3ec298cc1a312ee55362ed9499a3ba261a9a1d47920524d0c4c7903728be422a89bd62913c2053c9bf899128b24ae4aa391371f2b421c0a794790612422c93a93e502c63e5289bd0872a2e19244bb89e1035a06ac0cb814f26fe26447f49645931e432e86589869f2b0c9ca7750cba8b225dc34886a72682432aaa3c64912ee06b4981954713c2053c9bf89912b764c0c0d689770c924c6c4c752b993c2053c9bf899128b225dc0d691d1257206349818f952b77522c4c34fe9829e3f0444093131fd24274184830122623bac4c78efd0f865814a23562993c2053c9bf8991035a068c4bb86490486263c3e196291302537402b8fc1068e0c9cadd9303210e48648a096450a2e44dab22c057269e40dc14882970576433c71f90d72c8a3b9aaddcfd92a9e56ec81386a3293158a64f0814f26fe4e4c4c850cba9e2443423a9540ab73422c4c752b9aa2e19244bb81a32572065ca3c95b913224744a2c908b1df6261c34886a726824432aa0c7c32a8156e6a2a85170d4644de88b8986a573220495c899120ea3f84a2a505b931e1f0c721521b9e76260420a921b00ee19744c787c31e92216c82d90150986144428e92b10b9a10d489b95b89e5310544c8945900ee01c479d865d12ee51e44cc907d21164cec165898f234a3d2442d84c30a3a4ac48c287650c463ca42e69236a92751e4a494f5fa8f24cfca3586a320ea3faaa55cefb1c7e3ba44c393d1281d3c864c386912681))) (q (q (ReplayFast.packedGroup 6 0x5446068c6f1b52315c71c8bff2dce317c89a913b2826341c8f28d1f25a247bc71892851dda4e4477e9459238226040778057280255bc1908eeb28ce39cc6888cfb22213eb6a3c8fad065a3fea797c24b24d2092411f8243047248bc4c88f2f131d55460a89479019a3f04943924d130248bcabd841506be23141ea92af1f5a04e44c8955122353fa68c38989032a069ca3c80cd0c923fa403f807b13024a0c3e187b90f6246944c792d913224aac8e88999117e054482d90ad059648b499a92351fa24a14480969ea057224444a902aa3a33fa403d8981230e2624a3c80cd25061f0c4c791a525b22644038939321154a0e8c38989034a3fa403d8981082a3cec0d39479019a1924a7e84c309264a0c4cc8f67117e390c4c78fd9213649a442b88b129e205449268f03215a0d741938f17245a493c8419072a5073e4c8c38989034a06547f48f3b034601ec4c084150c92130c24981a7268a53f403f947900e249e40be80cd221e334462b8bdd2a263c8c60693e918ce402c63795552ab63c2c5989523235238047068da902a24dfc4c88d37272642344c38c97211653c4941942f1c724f44ab1898f1a2247448f78f1b179e300c5b28f131ece46bcb658be51fbe3dca7f4d187131206540d39479019a19247f48151215a48b474a87b90f6246947e382cb052e3ec44cc88bf266a3f4491a89011dd253c47518e8d250a3ef4457903a9f633e4ca3c91871312033474a92d7132206947e3829725163fa48d282cb0f86344c4c787b10f720544856922d221e06546378c5703462f74a898f23181a4fa463395551662548c8d481a71c0233443248e0d1b520f6c951908b214a261c64b94171df64364a178fb12ac63c6c7748bcf260622bc47188db1e264f448f78be516ca47b4602942d13023f7caac841518c65b9c86f8c5f227a44d49cd8d0b1a3a34bca718f8b0ad23daca28818c9d2b461c4c480cd02a242b49168fe9032a069c32494fd268a3a5445f8e431fb2426c42b924d11620d74193960f07b240b274acf93230e26240d18195034e4d14a7e9479019a05447f4910f19a2315c5ee95131e4630349f48c67201631bcaaa955b1e1606945989523235238043248e0d1b5226648528ff921b2261c64b942f1c72558c5e78c031e262f947ef8bff18c65b9c86f8c5f227a44d49cd913b1a16504c8898d071a3e3a544c78d1322fe4a8c8458d19282e3bec6988f1b29c63acc84d885728924704b6589911a6e3bf4b6491e4a9c7325c6068f23130e38e46018fdf18c6437c89e939b2276504c68393e918ce5554ab18f132016556c7858d0b22263fe49e88b6529c650b44c88d37223a4d948f78f6928553a567c9918719a226240ca8c6f18ae068c5ee95131e4630349f48c672aaa51e40668999192e558c789900b2ab63c2c0d3934529fa261c71c8c031fbe318c86f913d2736342c88981a52a462cc48d4942f179e2f945ff96e718be44d47fc910f1c0219247068da910b6108498d91851162231cb0c8f1b1d2a5b2c9b2942d16ca4f44b5b4e95a30e26240ca8649034e068c42d9185118e069498d88b126061084a3c80cd02a242b44c3934529fa48b47f4910f1d2a5a144558697126a538c8f689911302474481594f721161ce484f4e95a6364c0c8c28421130e53f40a880cd221e468474a858b26fe063431189912656130c3b694c11302405c1fa91d6ad0b261c7948ee9272253c42f992852d0a241c77850cb8c464caa7f4d187131203340d3824b24d20544856824920b608fc1218239133226444c781d303a24e4c3e18f2f884226048ab80ef00ae549437c8f2e9e534d049e894e3132147061ae91c106b53d9e3e1885b1c85461e8c381f126d63f264bb9431a156261aaa0c6492da1475e4c886f7205224d48a650ab8d22445a8c3c9770c9251e48c3807100f6260485593491e92263c8e1908b133217448eb50aba30e01ec4c089cd00e23cec4bb864928f242ac20a95410d6222fca49899128b250c4261849329e224047e48f03230a3c5c42d898f2116420c7e84fc9a8f20e8c99d8fc9059550c645f807112ee51e43e191a51f8e263c165909721160aaca185541a30e01ec4c089cd082a42ac0be80711e7625dc324947913324cec83e908b1f5a0b2c4c78991234a216caa08f671e5246147f4861b219542ae85591869e5351e403d8981238610540388977133241f48458fad0596264479491a524364aac43b920b2111461e8c393490d4225dc32485d12b5a1bc28c3c97728f251544c89187292e4da407780f101c626049c9945924a60e841d190c727d60b2c14b86b1255e3ce499a94a6a4a7525c0789455132203bc4c080e326d24e4c8c392532b2545fea3c917eab2751544c8949701de2604955841528f24da49c980e301e2461c4bb86492342514483a8e43250a1f0c8d28fc71e12263c165829728ce564aa4bd18728aa26444bb864928f2525c4c08057289e27cc0cd83a3031a545c3589221117e53a425085690abe511c77182c905964a2c14b94a12b3e50244738946a94323a4a50559f917e23f4458959f29564182771c6b1117e545ca7485690c92015c12592690486263c83d87c3084257c48ab86f31dc5513ea4b898100ae461c4bb8649289e1ac483d905b23f6426c42d8857108e21444c794051c96421c98188b12886583ca6d8ecd86c6) (ReplayFast.packedGroup 6 0x724aa6945513220cac1e2923f238a263caa095952c72536485a554d9fd225dc8c3954d28f20a7416483a326ba24e432d885b230a442c0e488bf1332597477d8eb3218a03cc07780f101c6260420d91030b123d6c83a832b259543164bb90c52142545cad69528aa9b461c4bb8fe903460424aa68fba9d2f261c85586a70a2e3fb474b968ea30f261c7f491872386260407794d8a30f25dc7f491c313020caca2091dc9f2748fc1e24fe983863fa2b65d6cb1f2542968528f92a35b46b47c94fe99fd251e48c38989019a3ca43e1898f234a4b644c8888b233626644b1824305924a2caed8986ad3f4a14b4f519b9fd251e48c38989019a3ca43e1898f234a4b644c8888b0f621ee48cd8a591f8e090c945908b1df63ba48c78986a3373fa4a3c91871312033479487c3131e469496c899111161ec43dc824321160b2477d8ee92622261c34a90ce9e533fa48c38989032a06940d181a728f203343248f291e7601c403d818302e226048cd841509863f14934885b2b72263c4cc8963117e3f6445894f11e06240478b90831fa25a1c30996ab0b253f167e28a591f4d56e6a3c926910b656e2794d1871312069c0ca80cd0c923ca44cc89631ece22fc721927f2be2263c7ec909b24d2215c98188b11d0e42b4926835d245a583ca86924f227e4b547b5818c9d0f461c83c4f299fd2461c4c4819528f20334794897314b2532c743909b24d2460c0f1922d06ba261c1ea869521a20b34ae5928b127d3a1e32491871312069c0d18f2914b256bc4b98fe9299651e4066957b118e3a1c0f1922d130e1a547d68ff71f9e3f942a593472d7a3ba44c78efb28293f3e7f489870d2a3fdc8c38989032a068ca3c80cd0c923f3c9a695452cb24e4421084150fde263c4c0893f0486422c01d89070cf23ebc776863100ae560c25680191fa6080c7f75545930e1a5430c964325093eb60668991047e3eb2b6acfa726554d364c3869526993a1e8c39183931203349204f29a30e26240d181a7268a53f47f481a528f203343248151248248b44c386951f9e3ca48c18fad1322222c9a08e87131e422c77d8eb3213649348e081351dfa058c776818d260649aa743c85b08423acc2498e86a3073fa48c38989034e53f49a289871f9e1a540d280cd0c92092c934823f0486460c4c8898f11625b549a084212a8a53c4743ce8709853ca64c38695268a53f444188570ba63ca4a7c8eb30be6590a7f4cf93230e26240d18bdd032a544c79181a51662548c8d481a71c0231bc0668cd10c92383462b900b181a4fa463395552ab63c2c7f4897312c62964b658999214a054486c968b130e325ca179563179e3c4c5f28c051fbe318c86f913d2736342c88992d72b5e3cbc03d817d13024dfc4c88d3727264aac71c52d79f26461c6688989032a31bc62b81a317ba544c7918c0d27d2319caaa8fe912c62664a3c80cd12e6490464b95631e26402caad8f0b034a548c59891a9130e50bc5e78be5180a3f7c63190df227a4e6c685911302a25a2c7fc81a71c023834b658a591b52237c3e187b90f62469496b93f5131e58644c88d371dd2090c78d91ef059652fc1ea942d06be2d947e086971fed3cbe7c9918719a226240ca8c6f18ae068c5ee95131e4630349f48c672aaa3fa44b18999019a25cc9208c972ac63c4c805955b1e160694a918b312352261ca178bcf17ca30147ef8c6321be44f49cd8d0b222607440e981512d16069c7008e0d214a4364b658a590c923cbc7d689911a6e56bc71c8f052556260407780572802549419092e7131e3e4c8c38cd1131206546378c5703462f74a898f23181a4fa463395551fd2258c4cc9479019a25cc9208c972ac63c4c805955b1e160694a918b312352261ca178bcf17ca30147ef8c6321be44f49cd8d0b22264a947188649034e380470696cb214a43640a8968b03a607447978fad132234dc52c95af1c721bd421092ab1302500419088511e0a55447fc8da91a224e048ab876f1d06489477f87ef26422d948708b4b282e0a9c1658e5b19f6341468c8d311f2234546809413227644d462f96e717fe508c5fb866b127d43865b28c571e464fa463395552ac63c4c805955b1e1630147ef8c6321be44f49cd8d0b22264a9471894791ff236a478d942d2ab25b9c62f91352276504c68393731a3255846988f911f0634547ff8d0121c233ec8d593b92bc93a0e7c99187131206547f48a59034e19240d18cd1034a25cc70089631c1a5b2c4cc90a521b251e406681512d1649044c38c9718de315c5ee95131e4630349f48c672aaa558c7899523166246a4a178bcf17ca30147ef8c6321be44f49cd900b2ab63c2c685911303a607447978fad132234dcad78e3910a255ec46395511ff236a4b0c8f1b1d0647bc7fb94bf0d2e4f8a741cf931fd2258c4cc9187131251e406689732482261c0ca8a59034e19240d18cd1034a380470696cb214a43640a8968b192e31bc62b8bdd2a263c8c60693e918ce5554ab18f132a462cc48d4942f179e2f946028fdf18c6437c89e939b2016556c7858d0b2226074c0e88f2f1f5a264469b95af1c722144abd88c72c324aac4c0952500ae03bc7828ff91b523ba49c894f11df61594261932b1d064d6c5b2940f05220a5c7ba8e3501322fdc04e809b021e5674a5c9301287a0632ad7c8472b5d38e668594791ff2)) (q (ReplayFast.packedGroup 6 0x57d412596bf235a409c098921506c20f1424384b9202e3fc479c9073293a55f28d6c29d0576433c7068d9b120646b2b5fc877110e5afa8d6c0e316ca3f2470189992d963fc4a11944d06c13cce62b8f2327d2319caaa8b65235250e45e78be5180a3f7c63190df22563c4c805955b1e1634448d7898f1302038c6f58fc91c06265ca3c8da9234a09ac799942d2ab25b9c62f9135225a4fec9cd94131c9a409c098836106b60f147f882bd2a1638344cc91ad1b362124429920521b139361629313238243c687890cea4c341d493095f504863932a9bcfc9132e069c324819b27ae1a9c34891eb2a2e54dc77f829704e245948b8948d2a9e58c2a9bc16f2a2e3f244cb81a7199e066c6378c57181a06b45ee95131e464fa463395550c9206bc9eb8b652a462cc48d49439179e2f946028fdf18c6437c8958f132016556c78591dd1dae41d4353869123d6380ca3c8da92a6e058c7248e91192e49e45fa95212a4a05047b0913d17fe38347e08f2527365b9ca168d0b18be447489a8fff22763e0ca0995611a0e566c8898d1f26e65b2aacdcfc928f2240c8678e6120dd54de7e48997034e066c8ee8ed720ea05bc9f2951723d6192435393d70d224b849c291c71dd64984aa7837f06ee4fbc8108f2b13320d844a7906f1f82433a930cfc9132e45c41359261057a0b1483795371331498698991c11332240c867906e9c9b41d4aa795f50c5a53a425985772a15471e4c88fc9132e3c148e38e6b05fa0c9c07894011fea050409c836106b64b0c0c689810e0e014c726824b2a2e10547c5926102320454acd94b925923944a1e4f8b931e3e2c424940b2a3147ae7e489f3132d4a1e78b9297250e3c0c826898ea847344462b8f2327d2319c80595552ab63c2c8d4942f179e2f946028fdf18c6437c8958f13235e51e46d494232dce317c89a912d273647949fd9412a3cb263c9528e311a22341c8f28d1923d634c483b4fe9869645da971d1a5245d3e3e34886a71f1d4a1e249847509913f267e4928725c63fa27e4cfc9250e4b4c7f45287a50e461c34a8986a50f51e49438989019a3eec8c38fe9053a3a049878f3b00e201dc03d89810cbe152420a84c328da48044c7885b1f89578616691ff0496263c2109298a61f4c3c94389891fd207248c380cd2bc241d4856922d1d023ea42d5829d039257548c095d72a2e04cc0c64f9992c6390aaf0cfbb1fd2461c9438e811f524c3c3228989019a0a740e4832b02a242b4926922d25de46844c0818d00ae545caf056a5930e16b49a780572baa135c05e554189ce5a3a987cfe9076e3a067f4829d03923a040c18fe903924a1c987907513120334856922d1f7619141b39303230e0a7419585ab249a40d4abd89192a8246044c08619082a5962987d30f1f7619149438989019a461c7f4829d03920cac0a88919249a05fc9778981130e015caeb81450b325752987cfe90c8a4a1c4c4910b261e215c93494c6a50f25dc9438fe9130e461c2e8865b039248fcb525287a50e3fa414e81c91d014a1e8c386a1250e196c8c385d112ee3e62943c9771fd24a1c1b39303230e196c14e81c91e86442c987935d131e174432d832b26ce4b0ca3994769f7703a47d991870cba17444bb8fbb26d60334a2a4fbba30e17447dd96052da63cfc4cc54558d423e5ab69c07100fe1974a3c8fe9053a0724b69898f28aa3d22b02cfbb1fd2072491c81ad031a19748c39479053a5814a588999212a22fc3589221123e3f4424988b123ed52c68c394b128f23fa40e4829d1f76063491c96052a2e068c4c38a3d0cba3fa414e81c9265a4f5c353923f2b7a4594b3695ff20c2590ca4689911dfe53c488693910c5a136c76d8fed2b2e247c90f898f048645faa58d187034652c2b02d517034606b432e82cd23fe0b3c4c79605212a1ac491084930936125c11f899120e252b42e585d5111624dc458909925fa4b92a56c93929595816a8b94b1147a261c32e9605265a4f5c353923f22ca590ca4683c52c2e0d1c9ce91771d0a247c8a254b18cba52c44c34fbb9f763eca7a1cf3b00ee01ec4c084150986461c2a492450a2e3fa41b3930328f20a740e4910b1fb24d749348ec5131e0b347a190c31e2e3cc4781919f2b8245ac7508ee90e06264419495729f7719244bb8fe9261e442c93488571f754e4e7ba96caad733ba424096b8aa83015c2d595409f373e6cab452878cb625f442b910aa9b3058c77550019e2640028c3d4791fd20a740e4918713120334a6c9287059a4e4c4b18999065649041e783c4a727461c4c48fe9250e4e4c84d954ca727461c4c494d9250e51e40668fe9053a069c0e482cd1c8626640a890ad079e3a02943cfe9230e2624195823f02a24a1c4c8939313015506aeb95d4a9b351e48c38989019a3fa414e81c9077e5364166954112e6258c4cc924102a23feaaa0c64922164c3caa6d509298d53668c3898902fe3fa4934922f29b226028c3d1871f934dac0668fc8a30f461c32d94791fd20a740e4954d2a8238bc8e294791fd2072414e918705925534aa083a30cb625dc95b9479053a0b2413c81c91c862664845945f2142105499755418cb625dc1df910b26ce493483a9498aa9b196c4bb8fe9053a07244c7885b221655348e2d24528ab48fc740554d9fd225dc8c39479053a0b241d1898f26ba24e432d885b2216) (q (ReplayFast.packedGroup 6 0xd8c1258243131e452c94c4ff5ab5a3f244cb91eb282e0e4ca9b8979064e3fd47829479072a4b1c4c8954f24720634a8b81a70c92259c4cc8a4d0c5a53a4a8c849710ee53fca8d85d90a3a4642a7fd479258e2644a7f83630496090c4c786f922ea4a3cabf54ffa8f20f4416582cf04960d3494594ff0271505e8f592391f92265c0d79523035a2f745988c6f034e19240c69537149a505c9b58f9d05fa0bdcb4b965b8ba2451ab4bd36b199e54dc526914718ae544c7918c0d27d2319caaa91a928f254dc4b389991ff225e47e48e031b5241d42e685d926fe45044c88d37015202845b28b4928723c6c5e7942d17ca55646028f8718c6437c8958f132192392464b8bf52a423dd47fece0d2d9543264cc8ff11dd643248bb83211ff93e769b5953712ce26644bc8a4d1f92265c8b8937b057e0b1cad691771f3a464419c96970ba20d6c19391c12282058c02b963b1301505e7e4899723d60634a8b81ad0c9254dc4b38999149a51e4a0b8efd02c6392499d898704861a9c4c784212cb645c484d8355069e05042e896432cb257347da565b8486263c210823f1322261c3539517234a0af416291771f3a0d1c1a681410ba2590c8a5965b2bc23daaa0bcfc9132e47ac0d68649031a54dc4b3899912f22934a3c94171fe243248bb86b32c7e426c18182f7073a408c4c792c71e1210848f285d12cb63ed42a58f6aa3cb34dc4c88f091a22263c3598fc9132e47ac0d78b312472548c8d49513035a2f7479181a7199e31bc0c695170c9254dc4bc8967149a315c8058c0d2ca60c849f48c0318ce3f7c4c38c972aaa318ca1795572ac6437c5e78f0b1e2644f45f291af27362ffcb738c5f226a44eca0991e523225a5ca2096e106be45044c0918104963cc437b8917122a45328f2cfc9132e263c21081ad0c9251e44cc8ff91c0636a436f952d0a2214742c58565250a479479e96cb1302383414e934eac7f0a8c324899722e20af415c8fa12c7e54b485054179f92265c8f582fd22e256b4a0b8fc9132e47ac0d39537149a19242e891912a5a09dc4c7897905fa3c140c695172472259c4cc8327270a3fd44c886f91f1638fc8509037058a04b48e04f8b9f92265ca3c937b04ee09c4135933b212e092cb478f8b2699505ea9b8979064e3f244cb91eb05fa069c3249239149a505c8c89075229e471aa0bcfc9132e47aca9b897905fa45c413b8d11034e333c62b92392a2606b45ee8f23035e2cc4a9191a904e209aca0b8f1b1eee2f3c5f28c0527ba319c8058c6f2aaa556c7858c0d1fbe318c86f912b1e2646bc4c78967133254b49c28b65285a5564b738c5f226a44b49fd8f11254a38c47529061200645da752cfc9132e069c6678c57181a06b45ee923918de06bc59895231e36544c5b2942d23523ddc5e78be52ab25b9c62f913527f6504c7918c051fbe318c86f912d1e22341c69b8649031a51e44cc8ff91c0636a471f8ea52142325c81b829d238e015c08e8e0d1ec22fd4b6593372365400e7e489970c9248e4a3c933b069a471a7c7cf0901e603a49f580ef0642090c4c08361131e105483a95d91cf6452aa49c9991f92265ca3c90611fd24ceaa9bd537019a524c4c3563ba34a58ec7d05493a6d642aab1dd6511e0658eaa9bd537130d474e4c8951929d221dca8d9098a563263c4c886f708364ac475d91d2aa6f3f244cb929d2a6e01ec4c0807716623cec34891eb1f92265ca3c8c0d0c92066c0d681a702fa524c6378bdd199e4b849eb8f8f132234dc35395232a261054801851116ca41d476b85cd22620c0c1ce898f2c2a3ee416480ab2536508a7dcc9811322263c37b909b20ea1054125834f2a16456409c87b71e6248547dc856f222a48ac97e87df2b0d44c683a80711f92265c8988277048648ea898d075200601ec4c08415132201c47e4898f226245c4aa793f52476092ca8784b3209a18a43ef856f0ace157c97e96bf29ed543e03d8f3b2a1e55f291dd47905924a2c91d557d9302263c37b90030496542cabe857f1092214c80a960b086a21dc48390572a722674a109584a26301ec4c08991131e1bdc83a8077082a01c479d8fc9132e46947d084c32a1e3c0ca7887ef2476092ca85957d0afe405490a8435027226747e08e412afd48ee7e4899728f24c4c1ad933b065648eaa9bcfc9132e54dc94ec649034e1a9c94e55378d2247ac7e4899728f23034324819b035e06b40d38c6f16622f7466792e10d4e4774a91951327ae400c288938520ea3b5c2e68b65132234dc8e3953721360c0c1ce898f084244c40c680f301de51444c0855f0dee5afca1190270592598c798950b1d7651eaa11cfc91c060a748678e0d12062664b658ff9284544c67e48997073a0e4c17b830321363b5c83a94792a2e05bc8a08057130244c481181631c9205047e0834f05924cec8785131931e41d419096e122624ccc8c0959706be45dc484950b0576413426d9164aa6f47ac3248fc9132e066c0d781ad0d4e069c9eb869125c24e148ee90751dae471c4c885cd0a22333c5988c0d2a6e063407780e3130257d44c786f724c2478414b82712aea409c8b893070262083c1b091191fe24fbc92b52619f9241d407195f5130226448018c6f24c217c42f98f32abeb265c13b82432bea45c2799c981082a038c0798d371322544ca918bdd1f92263c37b8f3322e2) (ReplayFast.packedGroup 6 0x221cb5f8f31242a45a4942919d0956592a726cfc90336265a851d45b01de26044cb91d5131e106c9579203234a4cbc8138131024e0d941b08859245d3d46b1d80ef1302038c07880f31f92265c0d686592a6e4a2c14d89911ea2426c1819023131e39f473b841b0dee51442c4910120ea1744835813d04963cc48ac914d22d23b7481cceb1288d3d464c38fc9132e47aca9b81ad2c76069c0778981082a0a6c4c880e301e203cc86b86590d223d4481c899912ce512c86793d7289a41d48518e4d2b6a45c281cd2af20713d4614d899112f22204867503981c603c44cb8f8f27d63bac1629038a147220443b888706c24a1483a8592ac7758eca9b91eb031a428c4c88fc9132e06b432c947921ae3d448ea898f0842550484d839d05920d541a793f70d4217448368fb52d4a26029fbcfdb27ed55067e4899723d648e40c69517034e54dca3c8e612a8226643588967130e1a4482493d720ba48fc8b2906f2682136c77f92e4aa8347ac7e494791cc254dc86b818d2a2e265c0d79203234a09c44c386912a813d46a9b90d72c7647ac0c68fc9132e51e4945829d243224fc867896713323d449aa8e77069e408c0b1933aa6ab3f244cb91eb035a19640c69517130e1a9c8c093550606263c210909b22963b442c490752dc24fde0a08e492045452e7e4899723d619640c69517130e1a9c8c093550606263c17e963b2a6e428c8f9914b20f63b949fb53558ba216b47da4f51aa6e47ac0c690d72c764864867896713323f244cb8f5105224d5473b89ed064e53648b882c51f42058c8e054d99f92265c1bc837729b2425a9aad53721ae58ec90c90cf12ce26647e4899723d606348518f51053a0a5c14889912a2e069c32c89870d4e3fb49aa917104ee0b147d09533131e0d6c1b1816320ea39e4a5d91911eae1be4a9683b5206e3de402b92c8a6ab4864a9b90d723d60634a8b9239130e1a9c7f6963b219e259c4cc8fc9132e428c7a8829705224a2c4c881a70cb2553c1bc83c706ee18b4317935506c20d8c24b9075048646444c7952d0a3a4a6481b8f051e62474a7a8cfc9132e069c32c89790bb63d42b1dcfc12a6e47ac0c690a3132248e4a8b8fc9132e06bc0d6865928f2435c440888b10ee221cb1d8a4d12ce26648a595191cc2480c8d2827126f6261caa0c6a71fda5504b47952d097d54669428fc92a3246f28a5cfc9132e47ac0d69285031a545c32c909b05fa0c0c4c7898708421a9c2c591f320ea05028dec99722e209dc9bd82c5131e0d6c83a89870b26162c35391bd229558ee7e4899723d648e4942818d2a2e069c32c963b282e2664358862f2a9e45c471f92191f92265c135953721ae47ac91c818d2a2e069c32c8e96a82f47ac91c92852a6e435c7e48997031a545c0d3865928f2505c7309203130e1a4474bc9871d2e1a9cb3354179f925464a0b563baa6e435c7e4899723d60634a8b81a705fa261c8ee86a720ea050434891f2a82f45c471fc2c506b641d47a8cf51130d5466a8b954f2b5a5462851cfc9132e51e414d823f214638fc90955379f92265ca3c953712ce2664a0b8f3b00ee01ec83e89810cb210548f5963b26d6276c25f84c9234a0b44121898f0f6e53c47818f1706f245dc1a59170ac77505c038807f2a6e259c4cc8fc9132e51e4b1d949307220de477a563baa6e259ca0b807123d63f244cb899928f24cec03d898120fa01dc79d81ad02fa58ec1bc83951de958ee121898f047e264437b824b082a19644b3899722ee45c41a3834d234a58ec7d0950b09861b7c781884929e239ec3f79447229a3cc422281389deb3bd478b5417aa6e259c4bc8fc9132e47aca0b80f31e121964078950305ee3ed483a80e307264322784d41701e63f244cb86591e1217447da8fc92a6e25e44b391eb282e03c4a814f09aa6e29344bc91eb282e03c432c80f312ce26647e48997035a03bc07192af1302540c84d83032046263c784832108365764a2890750b9a17642af8567250a51ac1af86fd1322092c75d915722b25afca3d960d22e63cc494784351226550c81b94f7130e044472093312ba9540e4cc92af01c6265c9f58f8f1dd60ddca819170a82f47aca9b8967133229347e48997031a48e432481af035a069c5ee94172a9e0e4c1bb964326d639ac2e89393ad5e261a735cb312a2e39acad68c6f18ae544c7918c0d27d2319caaa936b199e545ca3c953712ce26647fc8979149a3f247018da929d246442b290750bb24f949bf91411dd6264469b80a9014239245b28b49192e2fd4a9095631c1a3c4c9c94e6ba6d656b4a9b8979064e39ac78289671332293431694e92322546425090750ade15d42bb944125864dfc09c91c11302263c4c88f3104961bdca85887728f5590ead696432a6e25e4a3c8fc9132e47aca0b8395258e26447fa85d112ce266477a837706f20e4caa79239034e0634a8b8649149a18b4a7492992321590ea9b91eb282e3fd4aa79239031a2934ad68f052a2e1924b2195189feb3f244cb953712ce2664a0b837706f247ac1c983952a9e25e45268ff52b5a51e496389911dea3f244cb9239031a545c0d386490c5a53a494c919120ea15bc2bb96c727ca45044c78eeb1e62015c0b1901513024cec257950aa5333f244cb95172a5a12c4259929902c6425c77391651dfe57aa94cc55f1fe23bac7848321250a))))) (q (q (q (ReplayFast.packedGroup 6 0x409c9b585172d214f0e4c393c320aa070c7e4864d2c5a1a742f386a723b218449a7853f0aa226449d2926b12123ef47769285118a18ccb6d88fca3b33f24326962d0d3a469413b937126f643bc4c7936b0a2e216c8ec88fd13223b149d2926b264a4c7c9c089091db23ba477685ef2b85409e8d282770986263c98f94f0a78741547e4864d2c5a1a749e186110bce261a9e1d055130e066c0e18fc90a9e260403d85fb0d3a1a9c9e19027131d4f0e2a789810aa217ec13b93c3262e4f52813c6a71f92153c4c080570aa203cc326962d0d3a108481384bf0de2500c3db93411321409e7e4869d0d4e4164326851724a2409ca078991260a4e9cb20931f2db941560e18fc90c9a58b434e9303116e22ccb4985ff26e24154859917112ce069c0c0899929ce261a7b8c61d2321539eaa78fc92c5a4f3c34e86a72be65ab4a7390750aea5b1c4c79323027241ec1938e56a0ab069c9708986ad9f5b3c7ec56c7ad8e276c94b905525894d3e9e78fc90d3a4f4c92d92c6a1df46949bd84c2a6833f242f3864b20ea15bc7d596751f824d02b4ed31112914f3e7e4869d279e5a72869d54f06f618b425090d2ad3b19242ed898712f23f2434e969d21de1a9c2f386f10a2e58b4308934f1ee15a764c389791f921a9cb4e56038406580a98fc7ef263d3b567e4962d132e3b544c481bd0cae22cc0a890ad032a48b44c386930bce18447e1853f0aa2153c9948eed13020c9cae591f32a493b5676a8fc9132e22cc327897729363d5498e898f275e3f1c7a2909b1f9258b445981c3048652444bb864f0d3a22cc961907502a23f847cb9435269e3e4c7364f55a9363f244cb864f1f823d544cb89771f92500498e898f29363f24b1689770c9e1a7445981c3221e3962a00d4012865526e4cb89771f921a744599305132e25dc7e4949b263a263c459869d274e3f04b16864f0386443c97489971f9258b49ac549b9f8250044c7949b132e25dc71d8fc8a8033f244cb864f01d225dc0e1814f28024ea276ac1871f9150060e18fc9132e22cc7e08877280204e47988981132e3f24b168ed49f933f244cb947928d9532632194c92bc551e60e19479205e03cc8f5965b00f6260479d95371f92265c83a85d101c610541819023131e39f473b9215027940bea3c80f323d6426cb2d807b13023f244cb83050cb240baa3cd1eb2cb601ec4c080771e7651e490c8a4d12ce266483e8659082a4bbc83a85d10dbe4b8c25f89db014e4694a4c52ef80f626047e48997060a266484d92ef24064b8e84d807b130201c47e4899728f24cec9718fd6a433196490c936b019a261c34892e0a43348648f58fc9132e47742e8907526fe2644b2d807b13020c0c4c786f70bb2173420a8659213601c479d953728f2484c125922f1d7646944c38fd70336069c4cc90490d5a14447dc5219a3ba54dc2e89075243147767e48997130e069c8ee549985a20d3c09c4fd7a8f241f40388fc9132e4cec1678355069e3f5a8f5d65b02fa596c03d898100ee54dc7e4899723d6196420a949920ea176c94d89670dbe266492291a522e20de41e39286a53752648f5929b1cc24dac0669430a53752642e890752a6e486686b965b24324a6a730d65b00f6260403b84150cb201c479d95371f92265ca3c8e612426475478b898f1cca39a416791a5265e48bc8b3857f24294a6e055929b219d5266a4c8a4d1cf6480e9b580cd272539eea4c89671332596c03d898100ee105432c91eb00e23ceca9b8fc9132e51e499d824b047e090c4c8898f0dee06b473d9203234a3e84162932f098648bc7818e6922ce2124a788f31288e419a901cfc9132e51e4901917106f2425aa4ccfc9132e069ca4c565bacb643dc73780f3213654dc7e48997035a03bc07189810cb210548d09451220241d42e8946b0606408c4c8898f1cfa39dc37b906b027a092c8ac922ea1ef4864b2d8fc9132e43dc17b82fd23d606b45ee923918de19240c6963b019a4daca9b8e032072259c4cc8ff9130e450435396cb2322383483a83b90ba24fda87bd63b0c9203344bc90f6acb74864b1d8fc9019a47ac9e7965b01e2265c071916912ce266495793eb1f1e5b7ab2dd63b019a19649b5965b23d606347e48997033631bcb1d8e99279e19645ee8e032072259c4cc8ff928f641d436793e5238e3f6c8dd8e49228254847fe4fdb932e4704b6fd6df1dd5471e9bf91c6a8f71964066936b228d40e60669169a6d650c28accf3122b23aec8b48edd207251ea8a0d5130cb203349b59537130e325c353919120ea17442e685d926fe45047ed89911a6e02845a49479019a333c62b8f23181a4fa463395552ac63c4c0648b311b523bac8a08e4901522fd4ae8563baa6e3f244cb9479035a1964b1d80f301e203bc07189811ea247544c7841b2906428c84d902328a2162473e8e7720ea1744a35813d20d62644798824b0dee45a495691591d624ac476e9446a14747aca3c8fc92a6e265c0d686592c763d44851899912ce03cc8ea898f01de260420d948301c603c486b89870d221ab472681a7253a3d7c824944b21b6264491f9075204e1bdca2293411e62485495693611dd2232c810944d21993936a3c8fc92a6e47ac4cb81ad0cb258ec7a890a313321ab44b380f323aa263c07789810836520c0788e4d034e4a747af904921b6264481386f710ee) (ReplayFast.packedGroup 6 0x3cdc23984810d4e51c4b62c7af09424caa79bd25d1306145c32484c9097e3afc3db90bfa17e4bfa9d5c98313025a549d5847d25ee3cc426487af0f6e395497f90470fc61bfc79b8ee8a13b0cb4b35925d1306145c324909d20ea04e4b628f312755427692e89830a2e19247da93d3a7a605448a3566ba4ba260c28b864901e603a4b3589e301de038c078898108fa1054b4a8991034e404484e90751ee2164a9d5c983130211f48b693ab20855a564c1898108fa110487593ab203d42764c1954b047e0cb49e5909d258a5a54b23898eacd71924b358f1c9fd722a4a848fea9ee313240d38f70acd749744c185172cd610fc23e841525ee410c75b84c8a757132425f93ab1f3d394e7e48982aa97260c3fa954aa36f46dc7299279051a472a847c5170c7e423a906d6c5241a26427bacebf1d9542c64c19217216211cc97f500da37250e49f8900d18ce31bcaaa8c031fbe318c86f912b1e2634dc4c885d90b9a325c7ba50078fe642faaafd1b928724fc48068c6718062f3c78d942d17ce2ffc7c38c632aba558c789900b2ab63c2cb738c5f2abe44f49cd8d0b2226515c8038fff2ace44eca098d0726e655847c18f0718de067c5ee5429887e11f482156afa4ba260c35185172d5d51c64c38f351dd224248c551a3a4ba260c3518f1f8a2e5ab2937c9811e7603bc93755f99f82220c44095f8a13b427478f835ea0033c2c80056a18d4e5a82b49d6930c21398e20a84211302263c01d8e62a4bb19244c3925d12f6468c29096a6a347261c7e4869d24ba468ca38897b0d4e50a476a51a3835e51c692e8fc90a4251c44bd869d03e2464ead69192a8e349747e4869d28e249748d189970f7e3f2445992bf0a4258b44bd869d0a8e5b3c30851a3a57e49744bd81a723454afe95f925d0a423f24b1692f1131e4f3c19592c51da94afe95f925d0a423f24b1692f1131e49747e493cf0d3a525476a52bfa57e49749e78fc91166265cb16852125e2263c18192a9132222dc981869d26e2090c8b893132a9e4e0caf98986a57f3f24b1692bf24bb49747e4899721ca517492e899712ee4d249e6932326923f24b16925d132e439414e92d3132e25dc459864f0d3a151c308818706563e4cb675323839243929a4cfc90d3a49744cb8977269149767e4864b24ba4394496892b12ee0a747e4869d26463b749d8938d019209f4976898f05922644125953b2132453437a8ef91f92151caef53b1a1ca0d9c9d890751dba3f24a30962d264649744b3899921ca25dc14e869d256a4dac0669146a56b04bc95a53b1a1ca0d9c9d880cd26d63b749e78fc928c258b492e8967133225dc34e85470ba24dc48c891711d325b1c9e1898ea763439476e8fc92c5a4c8c92e8967133225dc14e946106564ad276ed0e506ce3f2487293cf06564c8c92e896713320a7434e83c51f260e9c4c38edd1f9258b49d8525d8c924972aefc5d12bbe4ff42df8ead1dca3bb292ec1af264649747e4869d21ca0d9c14e85d11cfa3e4c9d14e7d8656439295ac3c51f264ad2991c1cd21c949767e4869d21ca0d9c14e81cd06563e4c92e93cf21ca3f2434e8367039a0a741958f93078a4b144c78fc92c5a10849b89041264604f409c8e7d1c8a408c1b09171078e069c85e8998a1cb439484d8fc90d3a192c87785d1207a43bc7e4946121c943be7e4864b21ca426c9e7869d21de265c76a8f45116625dc9c489db24b6416481d93952a9e58b48ef50ef835e4f3c8728303131e3f2434e962d08424c8c87781c3130e4c944c892c72c6e4dac06690752d594c968728fc90c96261c0e18303131e1084b16932305fa426c34e932525c23fb4a4f84c326d6145c36f86d31f6a46842fd854f20f626047d191f300f6565c48496bb206d3fb67e48303131e4c94325898703861084b1693230d3a3fb49c095b31f920c0c4c7931f130e1a747d58edda0ea3fde0a896ac9f573f240e18fab1f823fdca78538185fa0c14181909b09661b7c36993811f6a162c88291a11dba17ec83d8e571dd93fb64c38303131e0bf434e860d2d2617fc4898fb5097e1b3c7f691f31cfe57dc83d904d03125234a0752e1a1ca261c18192e121ca0c0c4c784211f9258b4325869d293e130c9b585172d264e9485790d7121226648268efb25224cec1bc82a71fd14b867e4898f0d3a4b8498f93a5121253c2970cfc9034e5a4c325869d25c143be8728303131e10847e4962d060a192c84d869d234a09ac9b890ef26d6145cb49933f130e26449929381263e3b0c9488ee912123fdc9d288770dbe1b4cab6858aa5233f2477d9291212e4d42872d0e5291e41547e490e501921a74984945b21c9415687280c9035e3b52af9c6a7120e57ca872d0e520aa265c4bb8fc911661a7498e898f0486458482a899712ee3f2434e93499daa56b482c50e5a0aa265c4bb8fc9116619348d28fd91e8a58b434e90e51daa4d242e884c50c421bc2872cfc92c5a439282ac9871f9241542a3962d0d3a1934ad985d11f921a74b4981a727254f0eaef861d293d415682a93c3130e259c4cc897703863f24326962d0d3a179c353861101e6153c4c0807b00ae066c8138991065a5b3492894412321409e7e4962d0d3a19342f386110aa21a9c81393d52a9e4c5caf988771fee434c3f7893ea04f3f24b16869d0c9a18442a7898100ae01ec0e1937126f6)) (q (ReplayFast.packedGroup 6 0x4c0c92e89830c92265ca1296ad20ea49347db903b117e261c9eb81f103ca4962b56d425260649744c18649132e5ab481d936729155ab61b6836b02fe05e40c19303132e22fc4c3925d1306145c32489970d1e5ab40f881e526ce496497d91232af6231c7195259a4ba260c34785170f621ee47e38f351c664a2ca6b4e3384860cac92e8983130238cc92c8f2c9c67260419582431e5a3cc42238f6f027605540a589811332090ca028e4b1c663fc47669195055a0abcaa49060a247260c97d898106564dbc24090412246263c12191091e5a1fc4a8896032ad1496692e92589c9f49747274f2d93220a64924519fa4ba260c351919ea8c746a4a1c946318063f7c63190df227a4e6c5e78be517fe5b9c62f91352276504c6838f2d18ce5554ab18f132016439c7858d0b2226515c9b9961327b13b2e9868ecaa33f467c324925d1306145c0d39010a33f467c324966b24ba260c4f989871c8e3afc305847308fa120462b8981034e3c7c83a85d10b9a17642c0856f0afa30345ee92391c1a066c667925d16c6260c95091b92872518c9f48c67178e2f3c5f28c051fbe318caae8c972ac63c4c805955b1e16145c598864913e631bca9186a7222e437c78d897712ce25ec89e942d1c0626648528da927365564b6590d91ff2491c68594572dce34448898e3118be44d489d94131a0e4a249b98d191dd251c4ab08d31200a3a247c190771ffe125c88e932b0c52594c8d2954f20464f5291cd25d130612043058f3b0a2e07141959239031a5694a8b90050d4e449a75fc649233e261c72381a724ba260c28b8f1f20ea15bc2be84c9097e3afc9dc897721554ee692e89830a2e19244f9819b0d4e4ee43db898f060657d29dcc98325fe1f8c9154e47930e391c0db8f1f24ba260c28b864927724dc472381c5130e467c4f990750ade15f426484bf1d7e42fc3f987b9270e1edc8c4898f0606090c85991712626553c353893f0cf253a285fd25d1306145c85f53b99c8e325c0e28e0d036e333ca0f925d1306261c950919f0a2e2d8c598860b08fa315c9dc95132a465ab488b85d112ee259c4bd8c0d1c0626646d496cb1ff2557a723c987233e1924b35925d1306145c4f98e471e76182c2409239031a069ca8b86a72d5a15bca9496749c8f261c8cf86492cd649744c185171c8e571c4c8832d2b4e498cb0f55c7930659243fa95c720f5391e3248987233e49744c185171c8e26441968f75034e3c7a7fbd6cd13013dd683a857d2b4a132425f930d1ee9391e723898724ba260c28b919f192e507caa587f5277245b47fb832b034e0cb469b8e0d24ba260c28b9649181a407c26784d5178a467c3248f1f0b0215f45ee84bf209a344c7b64ff7a4ba260c28b95a526da3fda931d28b24c6473c82156358a9658d2923c3030486510cafa8ff1248d467e0d3919f2d5e261a8cfd19f24ba260c8c8937b0842263c3248517034e40441818e63082a2604884824329a2080469b958f1c1a344c83a85d10b0e15d494b92c5181a2f745e393ed06423baca0f93b9130e325c7b6c19b24ba260c9508ccf1e464fa46018fdf18d243a45b18f6d28722f3c5f28bff2dce3194aae955b1e16145c5988c6f2a46437c792912b285a3c4c88e91af1ffe318489a912d2736515c7189117227643b44bb896712f6504cab08e03133236a468396cb1ff246ca8cfd1910842263c8cf90751dae4f128cfc1a724ba260c28b96ad130d55c694587eb05a255c472f919f2c9d46460d39190ab2b392c7a75191ab5a066c92e89830a2e19248c885d120ea56548a3909d132259ac4f981ad0b1a49744c187f50a2e261c8588fb52bee188c75e8619099254a4b2b55f79f6a49744c195f71e7611fc257951eabef3ed44c385690abe511c92e89830fea145c264901f2c3e3afc30b95f71e623dbc79a934720f60c9c72b960aab2b06b492e89830c9242744c889871e3e17440e28e0d0a2e56b4aca89671fd625dc70196cb13323fe44bd8da9181a41d49509147199e34dc5b18b3113e62f742c691ef04ee0c0cafa90b30ad6507c0bd8bc518ae40328f7d25d16c6260c4c392a1237250e4a3193e921d23fe428b87f52162325c3248b31131e34440cd8c6f2a26548caab8bcf1e362f94a168c052ab23f7cb738c6918ca555486f95631f6a1ebc3db904d1e6a47bc484953118ae40027dad25d13064cac84786172a513c7e92e8f1f1305451e0d68feb213a2f748a395ad2136333c324925d1306145c5b18b3113e64644aca90750ba215dc4768c0d178e380c0e28e0d130e259c4bd92a113325b2c6d48ff91f6a11fc62b94a903364032a54d09b17ee2fd4a0f85a50b3e57d4a544fb5a4ba260c2e8898725422f1c60689910c92145c5b18b3113e64dc480f93d52166553c0bd862f18ae19d45fb900ca28f426c7f5864924ba260c28b909d13225a54b3589f3228e41d42e885772b5a56544768fb526e2132425f901f27aa42cc75f91cf2a9e45b43178f6f1f820cac9068987270e19e449f4fb593063cec23f848124720634a8b9529224d4efe92e93bea28f192492e89830a2e451a7f5c64924ba260c28b9010a13b42742ed925d130619247f581ad0b11427692e89830a2e192484e85d11f6a19249e9509da13a06dc4c393ab20ea468a9d5c987065a08fcb35925d1306145c32492c5131e4eac8fc928d021e) (ReplayFast.packedGroup 6 0x4c9c1ae89871efe4824a0692fe9c8b06dc09c813d22a6391407889811eb6482497d5557a0f259544b1899912ee26244b98f3b130606ec495892d22da3cc41959557201e04f48a98e4501e24abca518980aaaf260c79d9655125a45b4195908520d2263c805c65f208141e64bb9078acab25dc4c481512ca9541632f87c310b61084abd9505265559564c1850f0a2a4dac9198e0112c625dc668898912e625d46d48a591e762d8c59896550c92068c0c2817d032a2f7462b8c6f130e325ca89900b2a46555c95086971e4646a4a178f1b1e162f3ca168be52ab230147c393dd18d2318caaa90df2ac644f4789939b28ae342c88994ef181a5b9c62f91351c623834496900f06563cc49269589297a263c3e1948b1e6a503490b54bd92c626644bb8989130e260c79d892d0d2e53bc0be8973201e3cc4ac484d5099e0cac0c18975297a5474b45864904864a8c7a6938b2c9e0bfc4c08e71082a48c4087932b242e1284a384e31992e44eca098d0726ea34c4718898713323fe485296cb21b24dccab08f831ffe44745fb8bf52ca6507c2ce85a320ee090ca3391c1287e4b32a77c97719a2258c4cc8989192e065463781a317ba544c79189871662548c8d4942f179e2f9460293dd16c6260c9508f1b285a55647c38c692aaa558c789818518ae402caab8f0b18c6437c89e939b1a16444c34b968b0c9248cc700897314b225d4a659271223a3e1462f91352276504ca7787b90fe65a64706893f2d96572c868952b2daa105421089812102263ab4ccf3b14b21fcca06832b242d5036121823f131e50344c85217a42e25dc0c190ad12c626644b9897514b23cec1af83cd2ad62644b4c908d131e260403994faa9df325c5ee898724663ceca77832b249a57baa77c97719a2544c7918b312a4646a4a178bcf17ca30145b1898325423c6ca1695591f0e318c86f913d273649c488e8f8518be44d489d94131a0e2624a6593dd18d25554ab18f132016555c7858d0b2226515c9198e0112ea258c4cc8ff912e636a452c8e0d29de5b2c9b995611f06437486a9081131e1f0c210932aa103090c9519080a1ab260486a84152bd24caa840cda900e6593c8db9080abdf260c4c3869714b225d448c892d2bde55ec4638f35231616c4ac455ef930646943d892091d5257bab2ac977036e2622a77d007231e53c2af4c9771312532c52c91a50f721ec490495e9231e3ba2919c97728d959de13b96769eff191c78a52f7a6d6034c06692f713054e7e798805b273e2642ae4c68f0d16394a7e1cfc32b914fce821901f27e549ee93d8f7f1dd948a69148990a4131f0c9045207a40e48cca774f0585460a3c16654eda4ba53b2966cc972276504c68393732ac23e0c7ff911d17ea38c41ad92cd1e0a0bfcb2a56ada4ba2622918c7b10f7248c2a31d51317ba518a819c9970c8a40ca769c8b10fe624f29b2c8b10fe6250a7f9c7b51fe55956b2a9364a6a734246808d1d26a54dd668d8d1926ea3402b2ac98f1a225954769548b932e231c3d6957aa833265c42d899728323acaa51c1231eb64b04125823f2946263a87fd25d132e25dc87f4ecd86720be476650ffa1fe06944c18649291543fe324899721fe2664b56925d1306145c35193b6ad5b265c87f899912da5ab492e89830a2e192483a921d1c86211c42d88510aee15fc2c2898f217a3f1c0ca86d12cde4f1c45f89911d4618bcb4a8fd52a2e03bc9df969b26da3f04a13960f116224f27e3c96d24ba260c86d8986a17b49743518982a1b71ab486d521d8c9227c490e4e43932e43fc4cc896d1ece192487f8999131e265c4b692eb24ba260c45f8e4320761a8c3dc86b10bb6090c2e8907512da49744c185170c9242f40f881951f8e4a2cb4f92c305fe39749e5569f917e3f041958941120223fc457969ea96b26044c8876911021ccca5a957f1e62586c8af565788e6595a87fd0ff132e25dc92e89830d465a9c28b864923e251bc97d898126fa4c54196915323254df6324937d24ba260c28b86a3132e25dc8c9537da1fe51bc9be96a7132e49744c186490d4625dc8f896ad03d60794ad6909b24d2531c98991c11dfa3d647de55ad932e49744c185170d4625dc8c295ad2a9e090c847554fa4ba260c28b899712ee1a8c97d898101de47c472191852a9e3e9481a88b129aa53f49a289912886423e4c784212a5e423c30d9528a88703bc92e89830d46145ca2194672c523bf4776898721624e7cb4d9452a6fb265c4bb925d130619242ed95ad26f951be87f899712ee49744c186a32d4e5ab48d287b10f861efc3dc946f131e264412194312d42260c28b90eb130207c4165906303d6510c32491f125ce3cc487c935f2bfa49d47748ecf284d50c692e89830a2e50c287fc99712ee49744c186a30a2e192487f546f93061a8c98a87c3131e090c3dc87b112ee145c32491f128de4da480881eb20494b9e4c080ef03d607c40f7915320f60b2c190906325cd5a864bb96a0ad4f265c4bb96a6a99b10dca669664ad4f192492e89830a2e5a9c4c353b792da4edab56c6492d5a49744c1899712ee522ab56c9972d5a25dc92e89830d4605fc0bc93030a2e19240f7931b131e39d44c396a71c9d5ab64cb96ad12fa5a864c3925d1306145c34796a0ad5b5ab44c78649132e1f0c42d899712ee442ab56c32b06da0dac0bf81790306))) (q (q (ReplayFast.packedGroup 6 0x1fd49cc81a7132e22c49888e53082a110486595890f624302b66cef71f92260c9cc90410a324dac0d3899712e622bc458819513e2068c32489912d9a260420a90cb234a236c3d887c309664a7c8a1898f047657b416482932056418477d8ee926c24a149ed8629245a4dda815cef71f92260c9cc90410a3226449b581a32d9a260420a90cb234a069c4cb87c3131e08ec16482932286236c4b988af116227c4a848649133240ac99a958d29e648b49bb93daad9b264489989f101de5b32865d04126d63bdc0d3899712e64e644588fc9130627c4a8481a52622068c32491850986432ca78861b2bb24dda820cef7034e265c4b9939911623f240d293110c92410478a898f1306394c4c392ff1e6a24bc48e89370fc61fac8f196010be6469482e94e1133144ce77b81a7132e25cc9cc88b11f92260ca8481a52622068c3248e531106174c89992eb2c6626044c796611e2a59241219085130e4f4497f96010fd64694a705085a10a4922b30c6491dee069c4cb89731f92260c9cc81a32a1206942e99633131e220c45788b12622090c4cb89830c92394c4c396612c0e4614a7c89072c9959864c1851926d6394c8d287b1097a57b479a9661277a3aa4ac452eba5d63bdc32481a7132e25cc7e489832732068ca8481a50ba658cc4c7899904863e643df91a5115e22c4729936b097a0b2416595ed220a5964b30856929e649ec14a9334a5d73bdc32481a7132e25cc7e489832732068ca848195034a174cb19898f1332090c7cc87bf234a4bac45f9133130222bc45889f126224c0c7299649132207ec8098e5f2a2a0b4499a94f3250a5984b3c84b5244e063272fce531cbd404e7299399034a4c4477b8fc92c9219240d3899712e6260c0d195090ba658cc4c7899904863e643df91a525d622bc458901305a2397e72a8986a0271924a849133130202044c7899103f6069c4cb8973048626647cc91a50ba64cd4a7996612212398c1a894b32026397cb2754f3a9e6266277bd3a127314d867298875120a2502a93c98103f6016c14995271dcd545e3ef94f1019a3b8431853118c92069ca84899712e63e04988962d1f92260c32481a72a12265c4b98f811e764e6498189f108fa2604077818d2a2e11cc51181a526c23bdc4c187e3223e26044cb89731ca6261ca9494cf273e1adcb6886b52c4e263c88492dd296a43eaaecce53245a54a277bd62d1f92260c32481a72a1206544cb89731f021f8c79d9399260627c423e898101de0634a8b88af1446394c46d84af0c5618b42b385651dee4a144a095d920ea174c2ef956b01de3cc4271915302860ccca7a89910e7210e47df96b323995766b1681a7132e1f0c4c78e5312e63f244c186492a1206547c087e32732068c2578f3b260627c423e898101de0634a8b88db0c563bdc4a0862d245a22bc2af85650976288c87f95d923ea492c7be855d22524e3c798900ea71f260c3f18e53200a45bc26686c4a497394c2dd956ba00a261a7c0d62d1f92260c23989972cae1ec475951f59ca6265c4b989412c5a3f244c1847314464d849818f9925d647d425d8f811dd222b42c595d92ad6159c2b280f313225a6c3ba876924954e660d39398ac5b11fcb16509193061fac848562dac5a260a9ccc1a327324e3c4c1899712e61924814898f10ae40d48d295ed0f6240ecb2b847d13020544729969ca07727c40ca899712e64e649c789830c9240a44c78857206a4694af687b10f7240ec72990330c2a186491b9075130e4bfc79a922b097a562448494511e6258bc4a45237932e25cc3248857207640cc30c9399206a4e3c4c19029131e4694af687b10f7248dc2c58981097a0544afc9018a06719244cb939912e6215c81a938f130640a44c791a52bda40cc4cc89f121fe06549cb87b10f72394c0a890ad245a261ca948ee924563bec77b893d048653ea9c7d399132e25cc3248e531f9258b476a81a310ae174c2a3903b0c2218642c8539983da265c4b986491ca6215c81a87b1019a260c9cc965708fa1f8c4c0969dabf25a729ccc99712e640cc4cc864910ae40d4066898327321ee43d891a513aa4dac814898f1ca64e3ca70d28b0fc61fd48038ee91322132477d823b29c2442420a9053130207fc04080ef24d94066729918912924064a6f4e539ca6261aab7c05701ea55ba819c997117e40ca9edc4150c864f6ca64524993220ccc92450cba196162ab19c4210f86162cb19932aa03b163c50d8590a3eb190c8fa88971122260c45888af117e4074942859121523aac4aa96a90c563a9c26984b1095a55e4745917ca39b47344ce567b93021554382967aaaaf190c2644e538d2e1a4c72950b9930642e4aab52fb930610fc97d925f0f6248f2aabd55720f259549198963133225dc4c4897312ea296479d8983036e191c7bf949f231245b47228f310b7a592492f893f13222604767823f065a26dc818835b028a426c86b96012af655a494a8207240e5684b0e50d78f724e3e97f8986a93f3dfc32389830fc61fcc8039601293e4694904938e9c8b25dc4b1899920f226240db947d0c8e555cb2a897314b23cec4c1918922da3cc47228fc106420c9c196893f1322435c767954b130226dc831814322ee392c4c38679216219ccac587b92219562e4c086471efe5944b0096b92ad2263c101958aa2ef26647f88eeb22ee) (ReplayFast.packedGroup 6 0x108442d917b22ae506ca6655b79daa447448495b7231f463c52c93d0ab133b5488e9588a7af26244bb93d6a31f3b548c75209a412258c0d390daa4134824a8b896321b65b047b38f99131e426c93481512be1545e904896321b6240c45f86b90c8e545c7bf84bf098a401c76592ff1e6222c4ab493651fb25b3447e872307e61d24a1b832b06ce426c452898f13022644b3b92112cbe090c43c924f2576541aa8bd2090c8e545c802927d2656401493e896321b622fc35c8647034e0654b108f98aa2f258c8c9898121b63cc4a8b91e32b924b3c1959677257a4de2ae4d5c91e62464c4c08f3b12c6436c48186b90c8e3f04b3b90cb10f222242da85af13224a1496e868929d659e28f1d2090c8e4cac25091e3131e258c86d81a71ecd478e4b190db2326260448186472a7a05448f1553d9e623f04a9e967782a2454aa9ecfc12196220c2da89912a7a59fa904c96321b6240c32391a50f861ee43d892090f7e263c79a96772aa60b449458e5529ae45bc25d89811e6238c48f18fc12bf247a48a985b52cfd554eb3b87b10f723cd44b18903117e191caa98f2b23ee202c9da84932086132474d9580aaa7258c3df89030d7222fcaa996770f621ee41eb9429293e4bfaa14d67712c6436c3e1898f24121ec44818e3123c63f04450835ea3c7595c8028f31232626049da91e328524af48a94e3192c6054486d567792c6436c3df87b10f723cd490491a52d82240c45f864726d649ac8c0956f09660b2cac08f2b07b653160a88f4193e242b2ac0c6b923ee20242f995810d123d0431955f1a0f64dacaf8896312061ae4a62946d1f32215c926835d2cee0b3494583c3259d59de92688bf0d72554c193924ea98b22fc7e09313249a0d94a6288992aa659daa14d3b50656478a92fd25f28525ab479a55e7930e5564af38e30a84b586ca61519fa33e50929f9d18925164fca778c9871e6a3ba47789588aab35564b7352bda196264495e832920d142964cc90a529f64eea899ced5121244ca8cfd0ff233d4e8645989972742516c4c4525da4ba4242988d3111f0e518a883cf87220d52bea579310ad8b5b149885429a4ba50a2803d00726215416a829310a173497485c567bacf64c42b19d63326214bee92e92fa9d97497476553f3a4ba4fcaa4fd25d293d595eb2b9310a4fb49f4988530da4ba4c32937d26f2621552e92e954aa99b53349885365a6ca4c428f1d1e326213b4e7699310a00b49748025571aae24c4286dd0db26214f5e9eb9310a85b3e1ca164f7b9f0e3deaa1ccf8728714f469e89310ac934974b2456b9ad724c42b6bd25d2dad5a6eb4d93109cab497472a5529aa524c42995d32b26213dbe7b79310a5ff497497f561fa4ba587a950d2a1262156de92e95b6a487490c988525fa4ba497a87cd0f9262141a683493109e6b3cd498854d7a4ba535a8c4d25d2311562692e9588a197111c98856ad8fe64c4276ac7e32621534e3fa9310a7831fac988522d887e4c428c0c515262149ae2879310aa2f13c49884fa389024c42967d2cf262141ee28c9310aadf288c98853b588e64c428c9c47d262157262719310a23b13549885271899e4c42821d25d208545be92e916ea2db49748b65557a9e2555aacacf312b2a4c447988447028543fe0d781a521fe26227c2c6d72d815b9eb738f85181a49c488e5277a6220cac93b56c1a622145c32496c12b92464ab60c1a721fd407e92e9311203e135481855c9ab92261aa2dd45b233d3e1e92e8b62a623260c92ed25d26222622a14d42913053f7e7ef8f87181a49c45ff510797ce544ca16504182a24e2a74ec4c91d3a4dac1645035a1360c0c81a5311832a4c42ad8cf7f2b6149de7e0832d24ee4102a57d4af027226447e087f5208154f60ac953c9f934dac06984bea09f0bfc827562d8c7258b2988d311132e4974a3653119ca64c447e489870bce18ec459962dac5a1842988d3111f92153c4c0854700ae154451980f3130e179c729910724ba22cc4c481bd2d824ed4ab7815120f626447e08fa32a2e4a14483926b230248b49e05517a4ba26240de8fc92a2e4f04a6980cd11c23b52a8bd25d13123f2445985e720821fbca8b5107a20e5ab2988d3e12d594dd66839374a1b7436c4c453d7a7ae2622a84ce53127d44ce7298942a083394c49e53999ca62502b19d633132d3f167e28996aa4f0a34a934eb39d66265a95dc85725753b2e7298ecaa4df11f493753659ca64d9286dc64921b54f5e32493d69f333e644cb55afab5e265a7b3cf67132d4c36729930caa97394caa550059ca640129dad3b51f915b06b608fc8ac93394cb2455299ca654a2883d1071f915b367298948a7e3544c9f84fb3835a43fc7d94ef79dee3f244c196cd0fea4e64820936b034e43fc899899712e622bc45889f12a121924988898101de432c25e9607230a231c9208e53245a078c4c38f3521f2050c932962528e1432e77b9311130203bc7e489832d9a1fd4820936b22664e640d38997115e22c40ca89f10c92394c86588db0f6212cc882907526ee48b431489870ad24a1479a89072ba9441677b81a7132e4e6486587b1262226040778fc913065b343fa9133115e22c44f895090346192472991050b16578c2b490c103c6572c4c38f352bab43e4aea9265028543060d3904126d643fc4f89240a6233bdc7e489832d9a)) (q (ReplayFast.packedGroup 6 0x2604b3d8415255e4cac92184a109263f14ac48ee9289251644c85135992e2f74aac8c5718be44d489d941326ea4a2c1378d0b28ae4f5c0a8899904864a8c6d480ef1ff24aa47a692c323824c4c4c88e0d1dfa5424b6595e7120e46dc8408c0d1f7a3b9c09b801728093fe607781b7048626647fc8da905fe087c10c8d1319f64d4cb658e931c1a42941e0962300e6058c0c653a18bce4e84b16553f9efe53b46688b312a4646a4a1c93f125423c6c7bd9107180a4f747ef8c692a2650b47d98bdd2ab23194aae920913324f5c0a8907b232606dca9f8c972ac63c4c874955b1e1651f463790df227a4e6c685911328ae090c77b8ecd28da38046d4918124d649cc32383d51de659ec960835d27163d0483180ef1f820cb41908327213638344c88eeb29a6003ca848907280a43e409b8679181a5a4c62b95e6a80b191ca0290b725553bce7bf936b24e63eccb3d80551de53d067bf94ed27ae48244cc936b1e820f547d99273278259ee4c0841504864f5c3238ef725820d749c58fc1065a426c4c8858d29a659eca84890725094f067bf920913324f5c9b594ed27824d2c7a083d51f66090c939864720c603bc0288ef71d9a4b041ae938b1f820cb419083272136264477594d300265424a0290b7120e4aae955963ca78305340e88f409eff464c90489991efe4f04a4f4f7fa3263dfc9eb8647231245b497f911d20623cc445887b92ad21054884898104063b54b3b80ef217249da76ac6472326462488e9031082a26047bf92ff1daa4dba939d27301e6464c7d9920913324f5ca918b31036e05449b38991047a0cb4ad2961f24ba4daca768da928da42b49518cd128fa3fe47008ef718de4aa49608c9705fe3fc41ea941f059647fc10e82992a4e38342a785492d96315c6069310a6cf4f5c0a89193036e49cc079864726ce59247bf916d203e4bfcaa58f312d36442445887b92ad22604a57961b217342e48af5367a7ae05448c981b701e648244cc864726d653b4a368ee128fa3bdc12193671f82221c7ae88771ede4b0494282ff2b123fc49c88efd11621ee4ad79446a6cf4dac904899927ae41ec12192a3232606dca768151215a3bdca3e8ee124e603cc3239367096210548848571097a18a476f89812cde23148f395092d36410478294fb23fa56247788ff12c9e005c45894252ad1479e483890923ce3bb47cd9390a6cf53b46688b312a4646a4a1c93f125423c6c7bd9107180a4f747ef8c692a2650b47d98bdd2ab23194aae920927ae06dc0a8936b192e558c78990e92ab63c2ca3e8c6f21be44f49cd8d0b2226515c77b946d1c0241ec6d48ee1230249ac9b392730c8e3bec7069509120e58d460695e718ae179c7e14efba0f6090c904899927ae0544a769193036e4dac77b90ad28da4d9c07986472d363d3482094fb2b120bfc7f883d51df60b2c8d2821b043a4cac75994f121725164ad494c2a6cf49cc904899927ae426c42b815104864d9c8e093131dfa54244838fbca8930544a245273a326191c94594d3200e264411e92732656469474e5273a9a64a2c20a92731301464e8c989812ade3e8c9eb8647244a3cec802916f29e2595ca6288c702a2069c7c0857b26ce49347e095090cf219cc319515382a203bc8a9900f1f82542279dd193130248949eb86471e623ceca9e94c51212542419596012ced53167d1864729e25314b2b4f3b9e62464c4c092251e7648244cc93d7221203bc0db926f02a2457c4c8959504023dbcb4d8ff11f820c84a848eeb12120be40d38f8110ae44ba912d28b29a649ca9b7d36f244a4c347d196ad11621ee4ab4925f1e62555c4c0910904064af485c80ef22bd4af695e8ed29dab44749eb8ed51f6648244cc864710f2222494294cb032a4e42a65c88b132207ec11e887911124a14a658fc10c8e4c347d188b10f723cc42da953d0b72402c81a92292b22442480e94b71d6a593cb3f4ed5a7ae191c76a94e52ca24bec4c0927d2c92402c7bf8991131e08f40fd952f21ea4fcc93886731e6a56c498696ad116213143109601299623f2b00d2bd2a1154beaab900b131e44244c881fb047a3dfc3238fc106520c7c192952f2d5a580479a91a52086398ca598f3105f255c4b5192dcaa5f46243399508a4fb5394b288ed50c8e595c93e87b12a5e4cac4c7910921963cc47c293989f03595c46387b10c8e3e027c2d657118e1ec49eb8f850c8e534c445916f0ce65424195946d249a3e06abd8a591f01432e3238ed524fa595c3d8932b29ca54bc4c791091e764f5cb2892fb1302432c95d899129a6222c8b786732a1206ec8fe80ef0656090c0a28f4f1dee531c7258e7125814aeeb2b87b12656442493750cb8c8e3b5493e96570f624caca72952f131e44248659399a4de2642b28c15127ad555eaab87b92ca153163d8932aa9cb48244cc94e527ae3e149b594c4aa13542452c9398acff216c4c786471f8221e4b3f92bb25ba51d48274ed5a4122664a7293d71f0a3ecc76a911d223e4dacab795892dae3d04916899120ea260411f914910b6263c95e918f1f82532c43c913325764c0c8275149a23a3b54ab796d7132245248c78879111216e4942901ca29341ec9b5864722924af41d1898f2a0a58ce52c9632a23f447c35a86b71482191c802925f1e62432c4c089912b6e0cac11f8299257a411c4c782070f86) (q (ReplayFast.packedGroup 3 0x26248cf96c0a327191c8c9898f0f86108499590071f664f5cb62936b1f924bdca628981121240147989153034e5412b62c6470f861084995900709265b1442d93d7034e27c47e280f32a0a0544770918514b255ec30d95292cae53c4b5c8ff31fee2642a82c6470f861084995885b1f8a54145189632a30b4614a0c861b0c4254a28c9d19324e64e847bf907b04862cc4a9191a928724fc49508f1b1ef6441c60293dd1fbe31a48749513285a3ecc5ee955918ca5574aad94ed19a23c2c8c0926b26d648244cc93d70c8e06dc0a8947d28da3bdc6378e01192e437cab1913d1e264e6c68591132a7e0b2c8ff91a5226a) (ReplayFast.packedGroup 0 0x4f869f090ff1ca6261a9f0d3e1233d394e7299192a33f)))))))
set_option maxRecDepth 65536 in
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 1863, ReplayFast.get4 done.1 2544] = [0x2000000000000000004002000200000100020002000000000620200000000000, 0x2000000000000000008002000200000100020002000000000620200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ ([0x2000000000000000004002000200000100020002000000000620200000000000, 0x2000000000000000008002000200000100020002000000000620200000000000] : List Nat), Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 1863
  · exact hg 2544
end TripleACollective

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000004002000200000100020002000000000620200000000000 := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x2000000000000000004002000200000100020002000000000620200000000000 (by decide)
  refine peel_all [45, 53, 57, 58, 97, 113, 128, 153, 169, 182, 253] 0x2000000000000000004002000200000100020002000000000620200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000008002000200000100020002000000000620200000000000 := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x2000000000000000008002000200000100020002000000000620200000000000 (by decide)
  refine peel_all [45, 53, 57, 58, 97, 113, 128, 153, 169, 183, 253] 0x2000000000000000008002000200000100020002000000000620200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1)
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
