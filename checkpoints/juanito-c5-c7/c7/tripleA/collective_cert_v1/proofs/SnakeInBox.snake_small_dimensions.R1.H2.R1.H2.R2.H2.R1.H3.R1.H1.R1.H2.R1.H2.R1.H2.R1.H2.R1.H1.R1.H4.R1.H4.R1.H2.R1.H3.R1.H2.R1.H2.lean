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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23c4748c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xe35bf24e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x1141f7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10914b) (leaf 0xce595242)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x820e418829)) (.fork (leaf 0x15229c51887) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf8dea25a)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1f21e434859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc0d7a2f2)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1478de))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12b8a6)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x15226444809) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd8daa352)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x1722dc548a7)) (.fork (leaf 0x1762b4558a3) (leaf 0x158880))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x104e02262)) (leaf 0x1c237c50861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 2 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ee1e43b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e4788c1)) (.fork (leaf 0x1722844c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xe8dca252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xd3da0246)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23643c859)) (.fork (leaf 0x1622a453829) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfddf425e)) (leaf 0x1fa3846e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xc758730c)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf45e13c0)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1a625c49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xdd5b3364)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023fc7c8f7)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x10a60d418)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 16 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 10 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 25 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x108175) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb8569236)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe65c5250)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23d474879)) (.fork (leaf 0x11621441803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c244)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16e29c51827) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfb5ef3dc)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e635468))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc3d8023c)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5a09406805)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf1ddc256)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x15e23c4380f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x108609264)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 5 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 25 2 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc34859) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x64048)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xec5d1254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x18e29c47887) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd65a5246)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23244c889)) (.fork (leaf 0x1622a444829) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1015fb260)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1f23dc738b7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x124641274))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0xcad8e240)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13225c0c817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12d8aa)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdfdb824c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x10ce12266)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 17 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 10 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 2 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23a464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11b806)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e2644b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1288a0)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2a453887) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xfa5ed25c)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x114a27)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11d633270))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc1d7c23c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1201c02803)) (.fork (leaf 0x1822844c821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf0dda256)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd9dac356)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x1822f4588ad)) (.fork (leaf 0x17a2b45582d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x106605262)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 21 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 11 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 24 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbc571238)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5b036)) (.fork (leaf 0x1b22844c889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xeadce252)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x12e23c43883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd55a3246)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a43c869)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xffdf825e)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x120890)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x1a624c29813)) (.fork (leaf 0x15a2a452885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf55e33c4)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a25449885) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdedb624c)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb0d5a2b2)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x1338b6)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xb9d6c2d6)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1b22644b895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x14a25446885) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd2d9e244)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x19a32c2684b)) (.fork (leaf 0x1622a4538a5) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfc5f13e0)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3e47a875)) (.fork (leaf 0x102a03) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc4d82302)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c62cc51883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf35df258)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a625c4a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b1360)) (leaf 0x38c3986b0ce19031c61086))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a46c8c9)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x10960b414)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 21 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 25 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1f21e43a869) (leaf 0x1378be))) (.fork (.fork (leaf 0x18210418821) (leaf 0xbed7623a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x7c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xeddd4254)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x110a1f)) (.fork (leaf 0x19226444885) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd7da8248)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1822e450899)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff260)) (leaf 0x3bc3f86f8da1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121892)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c228430821)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf7de825a)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x13225c49817) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb3d60234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10de14266)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 4 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1d432855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb65652c8)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x13225c43817) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c124e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1181f7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcf597242)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf95eb3d4)) (leaf 0x1b23244c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1f21e42c839) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1822844c891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf05d9256)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x15623c4688b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd95ab354)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1762ac5182b) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x105603404)) (leaf 0x1c236468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 11 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 24 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbbd70238)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x42004)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xe9dcc252)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xd4da2246)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ce38c33863)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xfedf625e)) (leaf 0x1fa3746685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1141f5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc8589310)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3a06c0a813)) (.fork (leaf 0x16a29451885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf4de23c2)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13225449885) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12689c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x119882)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x10ae0e41a)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1e43b857) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb8d6a2d2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023fc708c1)) (.fork (leaf 0x1422644b895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xe75c7250)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x12621441803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd259d244)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc216428849)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf03de)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xca15422805) (leaf 0xc458123c)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1c62cc558a3) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf25dd3b8)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x1a22844888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xdbdb024a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023fc608bf)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x108e0a412)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 2 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 5 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 18 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 25 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc2c839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x73)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xecdd23a2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15226444887) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x124818)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722d44c895)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1025fd260)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23dc5b877)) (.fork (leaf 0xfe1dc3785f) (leaf 0x124e42482))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xcbd90240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2a452885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf75e725a)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x13225c49887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe0dba24c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11a804)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x10d613266)) (leaf 0x1d239c648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 7 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1f63b4758e3)) (.fork (leaf 0xea1942a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb7567236)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe5dc4250)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14621c42883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2a453827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xfadee3da)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23a468871)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11de34466))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc2d7e23c)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x9211404805)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf15db256)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x19a24446885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12589a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x10a139) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x107607262)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0xbcd722e2)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x43)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x12a824)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x14e25c47887) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd5da4246)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15229444885)) (.fork (leaf 0x1d22e4588a9) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x130830)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1322540c815)) (.fork (leaf 0x15a2a452825) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf5de43c6)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1aa2644a885) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb1d5c2b6)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x10c611266)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11c808)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x2023f4788c1)) (.fork (leaf 0x1b22844c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x129822)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3105209411822042804) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x123816)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f82e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1fa1f43d875) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x107145) (leaf 0xc6585308)) (leaf 0x1722a44c839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf3de03be)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdcdb2362)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023e4788e9)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x109e0c416)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 6 3 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 19 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1f21e43a839) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbfd7823a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2702e03c04005006)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xeedd63aa)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15226448889) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd85a9350)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23645c899)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x131832)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xcd593242)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x720d414825)) (.fork (leaf 0x1ca2d452885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf85e925a)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe25bd24e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb45612c0)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10e615266)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1ea1e43a835) (leaf 0x10f617268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb5d642c6)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x142854))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1161f7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x127e48276))) (.fork (.fork (leaf 0xba13425845) (leaf 0xced96242)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xe21a418829)) (.fork (leaf 0x15229c51827) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf8dea3d2)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1f21e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc157b2f4)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xefdd8256)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd95ab248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1822e4588a9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x105603262)) (leaf 0x1c237450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbb56f238)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x2023c4708c1)) (.fork (leaf 0x1b22844c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xe218428811) (leaf 0xd45a1246)) (leaf 0x1822f45c8a1))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c32863)) (.fork (leaf 0x1d22e4548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfe5f525e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10f1f5)) (.fork (leaf 0x1fa1f43685d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423807) (leaf 0xc7d8830e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a29451885) (leaf 0x14a864))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf4de2258)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1a62cc4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12681c)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x119802)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x10ae0e264)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1e43b867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb85692d0)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x115197) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xe6dc6250)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d46c879)) (.fork (leaf 0x14624c42883) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c336)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19231c24847)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc3d802fe)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11e21c07807)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf1ddc3b6)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1622844888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdb5af35c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023f4608bd)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x108e0a264)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 2 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 18 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 25 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc34839) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11d80a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x6604c)) (.fork (leaf 0x3605009912c25044018) (leaf 0x14685c))) (.fork (.fork (leaf 0xc216428821) (leaf 0xecdd2254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x13222443885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd65a5348)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d232454889)) (.fork (leaf 0x1d22c454829) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x101dfc260)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14226410819)) (.fork (leaf 0x16a2a452825) (leaf 0x14c868))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf6de625a)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe05b924c)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x10ce12422)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23a454869)) (.fork (leaf 0x1ea1f43a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11b886)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ae2644b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe55c3250)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd0599244)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf21d41c835)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xfadee25c)) (leaf 0x1ba36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1e23b474871)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc257d23c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10a20c02803)) (.fork (leaf 0x1c629c528a3) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf0dda3b2)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x19a23445885) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12581a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b9))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x106e06262)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 15 2 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 18 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 24 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11662526c))) (.fork (.fork (leaf 0x10113f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x60040)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xeb5cf252)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x18e23c43883) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd55a3344)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13225444885)) (.fork (leaf 0x1d22c4548a5) (leaf 0x154878))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1005f925e)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc958b240)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x720d40c815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf5de4258)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16a2644a885) (leaf 0x140850))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdedb636a)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x10be10266)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 10 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 22 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 13 3 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 26 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1d638c658ab)) (.fork (leaf 0xf21dc33857) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xba56d2d8)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x18a2944a885) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d22a4538a5) (leaf 0x151872))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xfcdf23e2)) (leaf 0x1fa3846e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10a17b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x102145) (leaf 0xc5d84306)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf3de0258)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1a625449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b46e8cd)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x109e0c264)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xf21d42c839) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xbf57723a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7f07e)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xee5d5254)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1181fb)) (.fork (leaf 0x1922a444885) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd85a9248)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c236450899)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x103e00260)) (leaf 0x1121df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x126645274))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xccd92242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c628c31823)) (.fork (leaf 0x1ca2b452885) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf7de83ce)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe1dbc24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xb4561234)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10de14426)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfa1d432835) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb6d662ca)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x128820)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x128649490))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122814)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe21b41882d)) (.fork (leaf 0x15e2a453827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12e8ac)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11e88c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1c230450899) (leaf 0x15369f53c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf05d93b0)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x19623c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd9dac248)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x105e04262)) (leaf 0x20238450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 18 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x4e01c)) (.fork (leaf 0x13225444819) (leaf 0x14585a))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xea5cd252)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x12e23c44887) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd4da2342)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d638c35863)) (.fork (leaf 0x1d22a453829) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xff5f725e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce12423807) (leaf 0x120810)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x6a0cc0a813)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf55e3258)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xde5b524c)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb0559232)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x133836)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 10 4 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 13 2 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 0 1 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfe1e43b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xe75c738c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x14621441803) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd259d338)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe21a428849)) (.fork (leaf 0x1161a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xfc5f125c)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc4581300)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12c828)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x340580a012223044010) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1a2334648c5)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x10960b264)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 25 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1f21e43b839) (leaf 0x13783e))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xbe57523a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf3)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xed5d3254)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x15226444885) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd75a7248)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc4c897)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1fe37c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x121812)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc21741081d)) (.fork (leaf 0x16a2b452885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf75e73cc)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11a884)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x10d613424)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 11 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb7d68236)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e25c43817) (leaf 0x143856))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe5dc4386)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d4748b9)) (.fork (leaf 0x14622c42883) (leaf 0x12964b494))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd159b244)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ce2a453827) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xfb5ef25c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a458871)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc357f2fc)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11221404805)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf15db3b4)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19a2b446885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdadae24a)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd))) (.fork (.fork (leaf 0x108a0f) (leaf 0x1328b4)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 15 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 9 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fa3c47686d)) (.fork (leaf 0x101177) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12a8a4)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x18e25c47887) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd5da4346)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x19a31446885)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x1308b0)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19216428849) (leaf 0xca58d240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2a452885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d82a)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fe3dc778df)) (.fork (leaf 0x13225442815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x10c611420)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3c4768eb)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11c888)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f4708c1)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x1298a2)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3105209411021441004) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x123896)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d22c4548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f8ae)) (leaf 0x1fa3846e8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc6d8630a)) (leaf 0x1f22e44c839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15229451885) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf45e1258)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1a626c4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc216424819) (leaf 0xdd5b324a)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f47c8f5)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x10a60d264)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 4 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xf21a42c839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc057923a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12b826)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1922a44c889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd8daa248)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1622b4548a5)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1318b2)) (leaf 0x1c237c6c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x112a23)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x13b846))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xcdd94242)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x15229c14827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf85e93d0)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13e2644b817) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe2dbe24e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xb4d622c2)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10e615428)) (leaf 0x1d2394648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 4 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c6ef8f61160e2b6c56e8acb157e2aac7ba8a4d14be29bc53f8a8f150e025c4934f7595962c1c5228099124d3dc67b98f7116093dce57b8f3b15f13dc67b88ae515e937766ee8ac29edf3dac7b78a969ed73dac7b08a809ed73dac6ef8a709ed73d9c7b58a609ee33d8c7b84f679ec63d9c5274f639ec63d9451d4f639ec63db47af8a25144e287450f8a0f13f627d44a789f69ee33dc47b38f6b1ede3d846ef8ae11bba2b0c56f8acb149e29845388a81152e2abc5488a93150e29fc5378a5f149a291404d89269bbb3dbc7b18f651ece3dac6ef8f611d0237747b48a95144a2ab451d8ac5149e2aa45308a9114e22a027b7cf6f1ec22a0a7b7cf6f1bbe29ca7b7cf6b1ede298a7b5cf671ed6294a7b3cf671eca28f27b3cf631ece28aa7b1cf6d1ec628427b6ca091e6a282a7b4cf6915693dc67b88f611bbe3dbc7b58f651ece2b1c5648ab51d022ab46ee8a95150629cc5318a53147a28a47b4ca1d12aa287a6eecab5150e25b45444e81956a2a744b88a9e9ee33dc47b58f6f1ec2377c7b28f6315622acc54e8a9f1d0228f45298a6314e62a0c54a8a9715122a045388a61149e28ec6ee8a11144a145c50f4ddd941237745054e819ece3d8c5148a2b143e28447408a0a9ee33dc47b08ddf1ede3dac7b28f671ec63d7c54c8a9b150e2a0c5398a6314a2294c5228a3d145228ac50e8a13003227d44fd4f6b9eca3dac51f4f6594663cdc51a4f719ec23dc45424f6194ee3d0453c4f719bbe3dc453a4ddf94ce3ce45344f719ede3dc45324f6f9ede3dac52a8a57148a28fc5198ddf14693dc67b88f6f14b13dc67b88f6114853dc67b88f6514613dc67b88f6914353dc67b88f6d140d3dc66e88dcf13e53dbe7b08f6b14813d867b28f61145d3d967b48f6514313da67b68f6914093db66e78dcd13e13dae7b08f6714593d867b28f61142d3d967b48f6514053da66e68dcb13dd3d9e7b08f6314293d867b28f6114013d966e58dc913d93d8e7b08f5f13fd3d866e48dc713d53d7e6e38dc513d13d766ce89351b353d467a88c6a9eb73d446344f599ea2319a7abcf5118c93d567a88c629ea731847a8c92d18bd3d3e00489a700153d3600489a500153d2e00489a300153d26002899f000d3d1e002899d000d3d16002899b000d3d0e004897b00153d060028969000d3cfe000896300053cf6000896100053cee000895f00053ce6000895d00053cde000895700053cd6000895300053cce49b892f128d3cc649a892d12893cbe497893712853cb6496893512813cae40d800a9e5320640054f27902e002a792c81500153c8e409800a9e4320440054f1f901e002a78ec80d00153c6e3f5800a9e331fa40054f178fce002a78ac7e500153c4e3f1800a9e231f840054f0f8fbe002a786c7dd00153c2e3ed800a9e131f5c0054f078faa002a782c7d300153c0e00587d100113c0600587cf00113bfe00587cd00113bf600587cb00113bee3cb80069df31e540034ef78f26001a77ac791000d3bce3c780069de31e340034eef8f16001a776c789000d3bae3b180069dd31d840034ee78ebe001a772c75d000d3b8e3ad80069dc31d640034edf8eae001a76ec753000d3b6e3a880069db3001c3a780049daf001c3a680049dab001c3a580049da7001c3a480049da3001c3a380049d9f1cbc0014ecd8e5a000a765c72b00053b2639480029d8f1c9c0014ec58e4a000a761c5d700053b062ea80029d7f174c0014ebd8ba2000a75dc55900153ae62ab800a9d6f15540054eb58aa6002a759c55100153ac62a7800a9d5f15340054ead8a96002a755c53f00053aa629e80029d4f14ec0014ea58a72000a751c4e3000d3a8627080069d3f137c0034e9d89ba001a74dc4db000d3a6626c80069d2f13540014e9589a6000a749c00309a20002748c4c700053a3e26280029d1b130c0014e8b8962000a744c4af00053a1e25680029d0b12ac0014e838952000a740c4a7000539fe1ce80089cfb0e6c0044e7b8732002273cc397001139de1ca80089ceb0e4c0044e7387220022738c375001139be1b980089cdb0dc40044e6b86de0022734c36d0011399e1b580089ccb0da40044e6386ce0022730c3630011397e1b080089cbb0d7c0044e5b86ba002272cc35b0011395e1ac80089cab0d5c0044e5386aa0022728c3530011393e004835100153936004834f0015392e004834d00153926004834b0015391e00483490015391600483470015390e17980049c830bc40024e3f85de001271ec2ed000938ee17580049c730ba40024e378592001271ac2c7000938ce16280049c630b0c0024e2f85820012716c2bf000938ae15e80049c530aec0024e27856e0012712c2b50009388e15980049c430ac40024e1f800a0abc0034e1d800a0ab40034e1b800a0aac0034e19800a0aa40034e17800a0a9c0034e15851e0002709c28d0001384614580009c1f055c0004e0d82aa0002705c153000138260a880009c0f053c0004e0581aa0022701c0d30011380606880089bff033c0044dfd819a00226fdc0cb001137e605c80009bef02dc0004df5816a00026f9c05d000937c602d80049bdf01640024ded80ae00126f5c055000937a602980049bcf01440004de5808200026f1c03f0001378601e80009bbf00ec0004ddd805600026edc0290001376601380009baf00940004dd58046) (ReplayFast.packedGroup 6 0x4396872894d1f3143ae873841721d3228449c50e7a036108449c50e5924a37a46f7801ca1c702c449350e1913224e286fc743126543760718142a1b703a4076892521b312dc2da50d79276244c43590d58d062402869c047215d43464998297219f090414250cd9272200444c50cb814e249a864c3ab02853bf649988211e4e1c8a780cf011dfa0f24860893aa18f24ec455867d121a2402862c2731261430e41f883b1e65430642288471e6540ae2bf902aa17f24ac49185e50d6542f6362849ca177210441e8f32a1730a641f650b782c20ea41f650b5a10a0fca816c929205a18c2859c26f04e20fb2858c93910ae246444c50af83fe05841d48142a15b0b9c49850ab9272243c7c54f89927224447c450a992621b1425d88070e6e1bb284fd09f1a29429e84f8d12a13b42746b750a5a13e345a851d09f1a31428684e8d70a13f343c7a38d10a13b35ac7a68d6ca0a3170c8285065a0ca34b284dd0651a5542668328d2ea12f41946985095864e11ec1f850939a7e0c646a050919b160f246c6508f87da0fc47299084a11b0fd4842908b9e960d92844c93b1272111c1bb837f1e624214228848aa10f390c7965085877a0ed479850838cfa1aea82ec93b090641741de8f30a1030fd44c183f0a0ff0a6c19f507d84ee24c283dc66f20f319ec35d50779fe2226478687f71e6541d616b82cf1e5941ce33a844b08aa20d448d9012a0e324ac489906f8d061aea714c93b1c5238b42434f8d9272246c7c6506d8b1a03f4494506b822e0e840a250699e960ec41b250678f361e7c79750659a4e3d246945063896e157c2df50618a8e19543594e739ce639f40a4505f9cea39fc0a4505d890639e4243505b913e24e282cc7a120af20d446b505590aa1e8c3aa505391fe24ea828c5c11e65413e3be9030a09b3dfc27580a72097011c4925049913a278444c50318f021e1c4989035853e0cea819cf4b105240ca811c20f041a084481190350ffa40c2823ce6f1e6140c681880c3124d40c649d892910d6241c42b88a1114a26843c0877d206224c445488ff0f660a7c19e50458ee61da479750298eca40a2819c6cf0fb13fee19e833b1c6a38e47965035a0460844106820f1276241c494886b206a08b47fd89a9100e40cc49888a7207224027fdc93b125221ac7fd890710ae22948228f331276241c494886b114e240441d8845206e1e0449850459276241c42b892910d62294822883f108e40dc3c08930a06f0e1c81b50299276241c3b79028a08b24a449d886b120e215c45288fb12023bdc8185043853e0fb419d846311ae410641b83ad126540fe73b8e7d07e540f60628926a06b24ec4838857125221ac44f88a1206a058449d8907125221ac48089d91262202c81c9032a0771ea479750399076211481bc29f07dd40d6494886b10ae241c44f88a9206140ce7fd87f31e6540c649487770eda40be79785f309ee18ba816cffb2057162c79950299e5e1ea4813c8a911fd40963f987fd1e65408e326863b125608344945021841a08847cd501f8752057c1f6501d8946249280dc87510da24a4214893aa0330e241c59017897e16d280ac5790ac23cca809c85711bd40462b5855b1e65403e17e833ea01b03c40a1500b8292402608881171e61401e0268932a00b207c45988e0a007122449d500185aa0b347964fff89d614aa7fec48712753fee494857f0be218c27fcc92b0a921aca7fbc0c3018e3fd6359892a9fe72484061892a9fe324e444f89dd11393fbe13c89309fdb370c6e94f3f9e7e33a27f5cf3f19cd3fa679f8ce49fcf3cfc6714fe59e7e33826eecddd17553f8e6ee8ba89fc337745d34fdf9bba2e927eecddd17453f6e6ee8ba09ee33dc459e4f759eea2ca27eccf75164d3f5e7ba8b249fab3dd45914fd39eea2c827b9cf7316053f467b98b009f9f3dcc57f4fcd9ee62bf27e5cf7315f53dbe7b78af29ed73dac56c4f679ece2a9a7e4cf6715493e067c08a8c9f8f3e045454f619ec229f27e2cf6114f5377e6ef8a6c9f87377c5354f639ec629727bdcf7b14953f067bd8a489ecb3d9451c4fbf9eca28da7b6cf6d141d3ef67b68a0c9ebf3d7c4fe4fbb9ebe27ea7dccdc513cd3ede49b88b69f6b24dc43e4fb3926e21827d8c92f0db13ebe49786d69f5b24d422b4fab926a10b27d4c92d04fd3e9e49682589f4b24b412b4fa392760ef421184889f4323e41de842709113e7e492801b129200727cec3d308ea0d127cdc6bb12553e6600f89249f2f0a7c1d4816107d93e5649c864d10ae22827c9c935127221642074f919efe019c29584b912493e3e49c86531f1b215c44c4f8b9272191c7c4c86b11353e1e19d8e29067d3e162c1858f1e653e0e45588da9efb0eec1e18f309e7f337479f8cde9bbb2e7479e8b9e9edf3dac56e8f6f1bb93dae7b38f6b1ef93dbe7b58f6f155d3d9e7c08f67151d3dae7b38f6b15253e065438a891eff249c03584ef12493df65558abf15823a045524f679ece3d8453f4f679ece377c5374f679ec63d9c52f4f639ef63d8c5264f7b948a291c7bbc04f124d3dc67ba8f7116553dd658e8f43163d3dc67b88f6f1ed62c645848f791eea2b0c5568aaf153e2a4428a8a889eeb3dcc7b88f631ece377c7b58f6116323de458d8b0315ca2bcc56d8f75149a297c7bb8a6f14fe2a4a7bccb09160e25cc55a4f779ec6)) (q (ReplayFast.packedGroup 6 0x5841d481489d7b3af449d518781d2011c0a55185953a142454f51839e823cba8c0c3f11cc60fb28bfc06f057145f659f858d1681457e2c4893ea24344840a4516f809a45ba8bdc38b071e24e44048930a2b7456c35580c91e4a3ca48bd915f037e24e28bdc1f302c208ea8b3c9330e3a275c38d4e8f85ea0bec7964e97862245828b1c49d12493a967bf806500ce249428084b30a5d457e107820d042224ec4948ebd90d645e2898c93b21ce45e28bac1bf100624e28adc1f322b63c7c794892b0d4a1a8c34b89270cf204648ba91692262011c07491469d8f09d44a68fee9c333d947bd5131924e0bec78f82ff1e520c0447082fd05ea046406391311e4a3cac4929133054a38647638ebd1276439c8af893908063a9449c91630716111a752c933124e0b3416e9113126202c43628ea4a2c724e419e844706220e2479690db02e206628afc85910d6221c494816b0362436c0cc4ebd924e0bf41809133054a24cc17d82f5018e0c6475e8939067a457c4c8915d059624c436291631d4b3ddc38d4ec79e563c7c49382fd060224948998ec71e4a0a9417f8f2911c20bec17a8119018e3a94898917906323af449c8e9711360cf4170878312613af617d82f5067a457c166899122b93a5e49380c72262216474b80db01d6201c4018931210a0cf48ac913f01613a5e7958f1f124a44cc74b8933226206640b8816b02e63cb449486310c5e3af4743893f1d1e1c6c373893105960cf270cc2fd060244cc15282ff11c20bec17a80c7014a02740318f2d062238648a380e1030e436c0f581e3110e26448bc4e1992720b3419e5175924e031c0f9915b226245048ba804d22aa0c4414d833ea283249c0239140a2eb24cc495913103e6456c3518927018e19e408c8f1f1e5645d44988e19054a45bc8b3818d228d386619f8f87061645548968f771c3145d649586a303e645d48ad5179920224ea8bbc2dd067545d649380c7226245d282ac6cd20a945d68b691551eee0a7c4998e19225a0c2c19f517398da1b44637517198fe3204130826b127945b614f916ca2df24cc7bb80470e3e1b144924e19924a3d1470d8e19067e0cec18c907505b20b4c49d89310f661ed425c86c51e5e13942978ea1094545b618882cb068544b64939113225945ae49382d3227e44b679680630159456e7928f2922b624ac064912ca2d30bfc18089cb11c14586165833ca21f0cfc19d82d32235456e89886a50d461a5c49380c722b63ca4792912b124e3c7c79581190b92443c33b916122d2451c074892522d60bf41809133a26644ba8b5c18d22cd45a649391450602459c8b4809b125205ac0f55161924e454c22982a522be0cfc19d8f8708de446c8ab8e2305a645540568931009a077449981990e7245628afd15305fa0c0417d893322be0cf47969001059624e449889d70e363ddc8a380e122c1454e0b8808b03d5457e187911b222605c40f5514985f6446a887c92722b604640f28091221e07a47948f2522563c7c795816b12524524152915f1c2e0bec8aa833f06763ddc026915320020b6449989311272275c38d88d1100e22628afc1e902d624a40f28091221e44ac8af9113067a38a4800914b1271456e7948f252256087c494915b22933ca4792912b124e3c7c7958679023245a417e8301228a45228b4c92722ce3dfc032806722ae249419f834120fe0a7c49989310d8a1e1425c87230a5e1e8c3ce9150a2cf249c05380ad1eee01340238933124a1c7c362893122cb0a7c89f833aa2b73c9478f8f291e5604642e482a52256087c4948991124e456c17f82fd06020bd417d893311c219dc8af833d22ba0b2c1668e2d126224e44eb914b0e36122c7bb9163013a078c0c3814507aa052a8b1c859124e02c40e8819912fa45860769114a2bb444c8ae8f2ca2bf0c3c88d911322bb05c40f1515b9322249c19f833b1f0e11ec8a9893122aa3ddc02680471266249439c89d722ae02b40e891131c4612e48ac81990c12183424e5159827204bc1f8515780c601b488d5155924e432c055806d2225454e49382d3227e446c056896703c5454627b914f8a0e3cba8a6c4531e5944c68988926a29721ac4825131a2623ca43e187c71e3e236c10489790f823c942a3912ca29344bc899892501d2451e0a28987029544b6495912d02c208ea8a2cf77009a44ba8a1c0492283019c865513f85960b4c889513d920624ea89dc16f01b2066289cc86920b544de0b185eb125544d60b383a9028d44c62a39130a26724cc4d78722a26324ac0ff8161125625e43e087c71e4a3ca4896823aa25f1c74499512d841e0844895c8fd127544a686580671249440e1109102a24f15a425d85b4a24b0fc41f68e792247398c798512192a2051a88fc80b10060fca88ec68302d624a288dc309061e3cb288cc9290c6226dc3145117808e03740a15115897e201c2da5019870e4064498511381160244796511192721df480d889ea21f07946f881e8a21b24ac2a4864b0d71442e37d8705127d44264998eed1dea1c8a883c2ff2195441610d82271256440e3428928a203013405350ff8ed61dd479750fd84ba0f3c20850fb8cfa1ae287cc1f103cd439e873887b125143de4938049015143d61428932a1e7041479850f1897e1e0429550d5927621ec86190d4a1df22b422a893aa1db24e4401901b1141) (ReplayFast.packedGroup 6 0x42ba903c20f240d48b6416922ca1b7038486d50559e8a4152886c0c3221945a68b491d0a0f741ec4955061a0c224aa7d0d1051f4146ce8d98938a5cb3d0402f52e39e86035a970c1ad12514b7e241893aa5bb1ae44954f3d9e7a176296dc6bd12554b6635b892aa5af1ad44954f3b9e76150296ac27512614b4e47d893aa5a3007449252cf8c5624a2966c89b12714b2e4518938a59318cc49452c78c6224a2962c62d12513eae80d8faa9e6f3cdc26452c38e4224ca960cf490f314afe38d8932a57b3d3c40e52bb8de224c295cc48512754ade245893aa56b1c7c49952b38e4624ca958c6f712614abe7a587d89f6b406c7da52ad888e24e2824d04912714aae44e8938a553129449252a789422492952c0ab124d4a8e0568926a54302bc493529f850e24ca94ecf4505714a6e1448932a53302a449352978036249279ccf3909ad4a5637a8930a5271bbc49852918de624c2947c6ed12614a360b083a502854a2e0fb80e902854a260a38143022e044472b8f30a50f0a6c1f652858fee43a2941c71912654a06433889aa4ff1ffc3fa8f32a4fb3d143aa527b915624ea873c639205616f280dd01b21cd49e679e8158a4ef0a6c19d52758b8620942e7527387ea42048bd90d89edb3db451151eba3d62ec2938d1eb176549be8f58bb4a3d347a4602526da3d2301a935d1e91805479e8f38c2ca4d3479c6175267a3ce30aa8f2d1e5187949968f28c3ea4c7479461d51e3a3c63422930d1e31a0d47868f08d38a4bf478469b51dfa3be359a8eed1dd1aed476e8ed8d7ea4bb47ac5db525ba3d62ee292cd1e91811495e8f48c0aa4ab47a46065253a3ce30c2928d1e71865493e8f38c34a49b4794620524ba3ca310a924d1e31a15491e8f18d0ca48b478469d5243a3c234f2920d1df1ad148fe8ee8d78a47b476c6c0523ba3d62eea91cd1e5188947668ec8db49eeb3dd459d519fa33e368a8ccd1991b513dc67b88b54a02f194480b5237a2f20c64482523581b2039c798501b8832406c49c5233822a010c8a3523192721df4323889ea45f3ddc02680471266249436287a10e3148b6417882b200e050a915c48f091a24fa914c04d0766050a913d11303cd489620583fb1131488e49382090cf2461c07480470332075c058500d8ade159c4928047201948862be85651e6542be2b9856f209642ba90fc5b71d5a16d290ec1c91271486e40192198bd216d2894c9271eee133c8945217896e249290ac4bd096a24fa909c5b70c3a14d2908d02b1e66157c2dc520f9e2a483675a8f32a417200c40583eca413037c8e65207841a084449d892910d623fa902c5b50b7e1fcc7588f32a40720ac4995035818640d2900c56f0ace15cc4928047028947fe81585bea3fb3c9479951fb889624ea8fcc9290bf613dc321862ea3ef190c86c51f580c63cb28f9c0e9124947c624f8924a3df08543468928a3db24a4799902b0bfa18c27b7c7a11216236a7ddc9270116018c0544f5f8a5e14b47bf903d21953de649889272282013449289330d8a12e437a4f73812a3cb27b2c16b02e624a4322886b1ef740ac3184e81a23624ea7b4cf6915753dc67b88f759eea3a047b38f811ec2377c7b18f7b1eca3db45118a1f09822872740ce811ed63dcc58a8f7915753a067b98b171fa22b945784f699ed23a047e48abc9ed33da47b68a231eca3dec7b18ddf1ec23e047408aa29edb3db47af8fb913ca278c7dd89f5129627da7b9cf7315ca3dba8f5cbad226e2eba8f4c65d1801479e61381f3185147968f2892b1872084461b51e59872440c61b51e39a063d1468251e1924e34d41808d32a3bf358c7a58d64a3bb35d48bd8d72a3b735ec7a78d7ca3b336cc8778db0a33f367c8cf8939080636828cfcd9f10b236828cccda51b4e4664873d0e7127546668cc919f1271475e4be8198a3ab435c0d88928a3a7201c89351d185fe0c0446d51cf9e6242141bd83eea39b05bc0cc51cb91363b9c37851c989ca3cba8e3d08520054716222833aa387066421d88591131448e1f6814907e2395c06d91229c4b249c05580a712ca0cec19f8f871c4a38fc79651c1a03621ac7fe51bf8cb203d407291bd8bbe44528ddcc6d0d8e31ba8dccc7f19021b54369893ea36f21cc82d4f1f926224cc36288070976413c37651ad924e387c70e8e1b03de44b2822c93912623cbc822889b1dce1bba8d4c9291c6a38cc0d6515ba2b6249c06391a9235a25bc78f51b58ace40628d9c98d088d46c631789289e3f249c8ad80c723523ca478f88db060246b48d88975015d41e6495898d0c9e41e449451b1924e3c7c14f8931054a3cac8b751ad924e3c7c14f8931054a3cac8b78f2b1e3e0a9414d829f1262249c79488db0602432c8d691af00ce24928d7c9330d8a133c38f51ad823206348a351ab897214ba8d4c927018e0a7c498829b12660a9478f8f2b05fe07d48d489250d8a1c7c7bb84cf219604640c69146a353249c063892703ea0bfc8a051a7847624aa8d2cf491e5d468e7748f2ea34317d40bd8928a33f369420c8da6a33b03740779084a33736f46df51999b4a406c6d351979276435c75e892b0d1a08ea8cac9291efe14540cc81730c5d453e49284a50a5e3a848a75193838624e28c8c2671279437e14e90dea2b719848ad518f80c602b46f88198a31b057c0708148a3173ddc0269166a313))) (q (q (ReplayFast.packedGroup 6 0x24e449382ff209e4d3487088071261433649c878121994d3e14f8930a69b0a7c8b5833aa17b12e485e53378f6a4cda9a5c4b724354d266c688431b1540ce3fb9032a68f15bc49289270a920bfc8a05345868211a49565343868238cc956534185a63cb299fc341132a0cfa99ec29f06754c4e124908a9bf337e40419312a6771ce4428531992621e0449886c5100212e498c53399be237ac97053378f663cba99acde1001e24f2999ce3d1e594cc627a8f2ea65f32cc3818cb0a64b324c64792ed26493cde79b893ea65b141449f532b90ce43a2994c29f071a0fb2993c86711494c966548ca5197e32ec91d92f1a4ce33d467992f124c2355c9375323a646249a8fdc68323f54c8e86f8739200e3892990c3f108de0cfa98fc29b1c494c7634391faa2ef0a7c8bb531ba5064ad476d8eef1e5d4c6639c928ea62f01840348f2ca62b446c989d00106814c46172877f127140fe81f839f02914c3e32184bf0a594c362ba91f69fcb3f946775265a4ca32e28cfcc9d1971386664e8cb49ea731cc6424fc39f86322a7abcc731915498e9318f56a0cb41947a9526ba4c63d4a936cbd324d94916922926a9fab2f4c93551eba3d62f0a8eecb5b16e9476e8ed8b7aa4872d6c5bd509f96662d127e9cb3316953f2e7e58fd2a4cb4994926d24d1f873f0c84f9065a0ca47868f09245a48a490c8ee923fa47e476e8ed923da47a3f5470c919ea61719740e550318efa40c270ccf691c313d8e0d7892a9edb3db47b14fc99eda3f227b3cf6d1ecd4bd67b692f4a4cb3db4932524d9eda49327e1cf6d1f85427e7b6909ea0cb3db483251e19eda4782922cf6d2489490e7b69242a3bb3db48ee523f9eda48fa8edcf6d23b548f67b6923c9fab3db47ea519f9eda467a70ccf6d1c313da67b68f68a6131a4c45d53078d262212982c7bd0dc14c0e3de8512a603212436f52ff90fe1b7297ec8b910c54bee18d8280a5f30c6c01c52f788b210ba7b5c45904553d9e7b38f6aa5eb3d9c56a4fc99f924bd27b1cf6315a14bd67b18ad69ed33d8c7b451d9a3b236e28cccd9323314bce6c89198a4e3364c9384f619b2249c2920d2411b1149be9378d88a48f491c7b0525da4ba3d82978d2471a994bbe92e8d4c9e7f331479f525b998a496a976ccc324b54bae64b8cac9f733254656524f992e32ba7a8cf5118f9492e9258c7ca4ab495492750a5a4aa429284cd09921493efe5e68be29f832f345f24ddd970a37727b8cf7116d93f467b88b6a9ed73dac7e84f639ec62ae26efcdbb1b7d3ef64fa8fbc9f8b27dc7de4f5d93ea3d727c0c9f71eb9477e8ef8d86a49349247c04f61a492353a930d2491a91478e8f192609f8f478c6a24f81a3c6352a930d2611a8d3f6e9308d429ec73d8c5514f679ec63d9a8eccdaf23b146666cc9198a4e3365c8cc52419aba4902937cd5b2481491e67c9246a4bb33dc9234f3f99b63cfa92dccd91e7d3fae66b8feaa47733547f54fe999a63fa2933ccd11fd13f9e6678fe6a3cb33347f34fe599963f92932d265193d49369268c86a4cb49346414fc39f8631d2926cfc318e13d4662e8f50a497316c7a84f5b98b23d6a91ccc571eb53d6662a8f58a14f314c7ac4f5798a23d5a7aacc4f1ead427e84f8f549ea7312c7aa4fc39f863d4a84fcfc31899493e612924ea14b308c927525198424942851cc1f24a1494e60e9252a137306c9295269983249a28f3cc1724d1419683291e6a4c7304c8f34fc39f86498a832cfc3182949565ff9254a1332ff492a525797f6495a84bcbf924ad49665fb9258a4bf2fd492c526d97e649b28f4cbf124d947868f091e8a4d72fb48f44fc39f8649aa8f0cbef1f873f0c5e8524597aa3f0e7e18bc0a4873f0c5e24ddd973637727f1cb991fc542765cb8fe29fc32e547f050a197263f827efcb911fbd3f765c78fdea3bb47747ee51eb97163f727e1cfc323d547765c68fc39f862dca91fcb771f873f0c5ac51db96ba3f0e7e18b42a47b2d1c7e1cfc316613f567e18b349fb32c4c7ec4fd796223f5a8cfd19f1fa93f4e5868fd49f873f0c7e9519f9f862c3a7e8caf11fa13f3e5778fce9f9b2bb47e74e199c323f327e5cae91f993f0e7e18fca9c332bac7e1cfc3159d3da67e18ad29ecf3d9c7b44fc99f923da27e1cab71f862a827b6cf6d1c313fb66e08fec9f7b278c7de4f5d93ca3ef28ccd1991eba467a920d2412479477e8ef91daa483490491f51dfa3be4772920d2412141477e8ef909ca483358492051df9abe477a923d247248549269249244a3c7478c8f05261a4c2497a923d247212d49269249098a3c7478c8325261a4c2426a923d2471a4949269248d22a3c7478c6905261a4c2347a923d2472145492692490a4a3c7478c84f5261a4c2429a923cd01248d492667f9248a3c733f48f1526199f649827a9cc491ea5493e9279238a4a349449255253a4a64932934d26924c9479e8f391e4a4c7498c6089266a4d72fac9354ddd9bba48ea7f1cfe324b53f867f0925c9fbf3f7c9374fdd9fba49c28f5d1eb17123f6a7e9cb0b1fa53f2e5738fca9ec73d8c7c04fc39f863f1a7b1cf631ec13f0e7e18fc49ec73d8c6ef4fc39f86296c7e08a211f7d3ef67de8fb913f14ba617092e78f0a24c28cac521232945ae165916aa44719dc91151078a92441a83bd07712713e460328f90a2ff3d148bf50af8ace) (ReplayFast.packedGroup 6 0x1fe4402893105ba46cc9569345125224ec8fd857f218644c29bcc54726de152449382ff24e6200c82793789e5715242a3892705fe4dbc2f492731372436c4029177126149ce2a3936f0a9226e49a88939124249cc07688031e56437c49382ff228224942ba855f0bd2421c861935f90a20fac9165087889624ea79ec98903314d362b4856d124a019c0cc4f2b924e0bfc8a0892506763cac9749225231d49ce9b785470a92249c17f9273137224e4490840b219a24c499f8e3d269949ce4dc893926de15242a3892705fe4d448a08925269649cc79e90871e564d7c14d89329e7b19e479e50ab900242aa98eceb3259d3cf622e89b912724dbc2a4892705fe4504492934b01c224848438f3d26be24cc91485ed02ba3e6a9afc5470a92249c17f936f26a2450449289b9269649cc49090ef26324cfc71e935f12764c740368f2d0622414c43581b112514d7e49391570bd24d7a79ec9b912724dbc2a4892705fe4504492934b210e3cf4498878110024daa79ec5470a924d449b789b9124e0bfc8a08925269649cc225893b124243bc99f8e3d263a01b4796831120a621ac0d88928a63b4a8c0ee91d69e57249c19d833f1f0e389471e8f2d009a0b4c98c8932a10f47ec0d88928a3e324948f889af2551464e43591b0a6df152449382ff26de464c2b49141124941d681585b6a327151c2a4892705fe464c49c935107f64dbc07683a9231e4d5483a806d210e4ba41a08e3d1e5a4d0c1bb83e506fe402a843d351124e41d40328f7f0a8e152417f9193127245dc4989141124a0fec9b780ed231e4d5414d89330d8a0a942af84bf0a8a26e42a19377252a14bc8bd859b24fe16ac74493431042421c8b78f2b22163c8c98e8f3ca0eb15249a8936f2326249c17f893907f603b495181dd0331463e8c78926a327151c2a4892705fe464c8bb8931209e201c9bcd177228224948e29321854a0a6c9bb8932a327117c8c95373a2a221cc8d85193a326151c14d8933054a15249b98931124e0bfc8279141124a201c9bb535fa6be475a8c9d1930a8e249c17f8549067e4204237893b12264c844c1901ea6e7249c17f933f1c7a4dca8c9c5490a8e249c17f904f26de26e48c986ad0bbe17ac2d585a921c24b3478480ed228248a40a1892512663ddc2af937912624ddc36282a525760cec19f8f171c7a41d47995379a35a4d028c9c549124e0bfc8279193126212fc4039379054a0a6c94789330d8a450449253799372464c4988807097e487c2db85470a92249c17f8e251eee0cfc71e833b209e24c440384bf26de4504026892512661b142ba92bb1e363ccc83ac9311266249436289b91236208487091cb11a621548b386ff1e5e47247a0901d20ea3a84297536b8d524daa8c9c547124e0bfc2a491ad26814dbe9b7919307524de29bdc6c526e14de62a3936f127215249bc8547053624cc1528549124e0bfc49c9177126212fc1fd9141124a1b149bd86ad0d32177c2f5936526ee148c9ab9135210e050c73f8dfd268603ac1bb8f30a6cb15242a3892705fe450449284bf12720fec877917b2686421c7bb935726e213b427292a326ca390c16a912ca6f7151c2a4892705fe24e48bb89312282249425f83fb137240642da85bf2686421c7bb935726f6148c7bc5087924e0bfc2a49107254a018c0369086a6f73a2c2a38549124e0bfc8bb89311266450449286c5097e15142a192a726e23ad4865927f104245bc8858585036a24a29bcc92705fe46b49aa536f87524dba9bbc93109721b149475375a54607748eb536f8a8e152449382ff26de413c4dc81c326e94d5619d833f1c7a40029bad177126244542f584bf100e45044929375054a0a6c9aa928ea6eb0cec22083eca6df152449382ff26de4504492535b8fe24d6a9b9c29f22d60cea9b7c3a926dd4d6e3fd8f329d8b45ec1f75341a67e0a7c71e833b1f0e4d02939c92700c64a8c6f891d6a6df15242a3892705fe413c9b792730d5a05a499082a505360a7c49989310d8a12e4403928ea6e33dfc0339162a643413c1f6932122f624ec7c581b1125149ce939829f0a92249c17f904f054a24c425c829b12661b14403928ea6bf06ec4c4935ea4e74dbc2a48547124e0bfc8279351137249cc19d833f1f0e38942378e3d1276244c8b5893126e2102489653718972249c80f80e102be201c9ab83831f163dfc892892902da06629b7c5490a8e249c17f904f26a215144dc8543096e4dbc35685df0bd617749b882a505360a7c49989310d8a201c9475371924e0bfc8a0833b067e3e1c71283f124164c8471e8f77009a39e491290e1259a16e449d89332246234c467886b024a24a49b889310d8a459c94792bb254e3b14745935aa6e30fb416983811e5a4494031817d03314dbe2a3892705fe26e42a4911512624cfc71e934ca6db3ae479951c989da47229b5c8d521c14d0e1669342a6d324c449c87f1259a3c5c94953678e6224fa9b2c341255a4d1480d893b26c74cdc829536186ee0dfc798535f9f3647ec494535d900a405a9adce91127d4d6669f93371a814d1e6c690c11b154d462a38549124e0bfc9a8917712624d1c8269359008e249425c9356a6b3249c0ca9106a6af3ddc026804726ad42f685e89249e1b4384786905aa6af458c9aac6c512654d4e3ce883511c54d462a3893910ae246c4dc8549089e)) (q (ReplayFast.packedGroup 6 0x4a2c0768925217206fc49c50b9896e197440185b9278a06bc49453ef8abe4d2aa42c29705fa0cea782cf3d1251413e0df904f107220d44998f0503f20a6c1f6917b037619744198823290a177c0d789292056517c9f75485a59a24e48d381af125221ac107893a9e0b3c1449c94850ef642e44985485a5d249da782c77d0f0e49daa32c2ff2061413e0fc904f035e24a40df8939037606f432e91a7075e51949af8f052516249425b81f9259a517ca4286af0a5a189c2dc80ed0abe050c8038f32a8cb0ebc945892503f2413c0dd84b7035e24a40df89390cba469c3be87870f0240c493b893105fe4d7c499829f290220c441083ed230240aca4283810b721a9c076900d28ca050c0a48e7310b20294798948f9c060662827c1bf209d523606d9419a30250641f8504fa09e24e41d781af12524d7c7c5820f1275522e1f883b5224552266eb893ca09f0ebc0df904ea4ef0bf493b548790ee3ccaa42d3cb21b640ac0a190079042401aa41c387232f0a7c1f6504fa5d207e449c904f0cbe1df43c082fd126224cc14f948110620fb419e917b070211ec49d937f232e06bc4945197927624e44359197117a43a2a40c3f1132e0fcaa3fc387126151f6498873726ed51ee8a885fd25894fae49d93c127d551e68a8852ea8ef24948e4905523e2124c79754759e864212a39c0e1245951c687489d920b551be2b193e4a8db0384914546ba24a1192a34c56912493c1e1838932a3df44148f74f059e0a3c1aa33d02b0bf24b1aa32c8dd21d23c744389210a8c712ec94754618c8a3e22a2fc9390c8a517643892cca8b70e8408b8146a8b303aca2bc0db2109515608880db02955086a1085bca8a746041f8837f2831514606d9418a89f0fb41f783a5073e3de2816c5750d9e4abaa13d4272059376e6ed893ca89b18e42f7902ca78f05dc9e3544ba3223b1aa21c7fd2885512614c83ab07d942e61c390b8a88f36349bf8d8aa847159ca11544599da0a94675537fa6fe3df2a21c64510d6214c4525435876250d2a20cc81132631faa1fcc6d04a631baa1ecb4127f22cfaa1dc14520d6044479854398ade47faa1bcf191e6550d61c283ff01d64eaaa19ccb3133232c2a18cf5d092a3ef2a17cc6d0d9631ba7d2c933124a1b447d2542d83aa438a788d12b1e22414aa15c7ef0ff23cca7c2cb411f0a2cfaa14cc8104ca31faa13c639125150967bb93ff2195508e31c90e7205650864d985bea3ff18e48ff53a788024e9aa0fcf5d092e3ef2a0ed1132829506e2dd89c10b69506673e8f30a82f4f3c1fa5415a1c6256c95154138b7e16d43fc902aa82316fc4e285b8a8072f5ca01540fa226078aa06d3ff0f4244068808932a8170bdc1818f2ca79b00d49e653fd8e724ff2a04ccb304fa32c2a03cf491e5950162af8f32a80747a48f3540191ae274447053ff8f4a249c9fec2fd12654fee4538f64a517011c94553f99f0a3d3c83652f19eae329c660923b1ea6328c65e92f0a7d34fa449c53f79e8e3cba9fac87121d14b2e87089cd25954fce33988ab11bd4fc669f87ad1a814fbe80885bca7db1fcc96653eba076414a9f4d05b138e4b2a9f3d34f06754f9641188331e654f8e8158871258d47be8f7893aa7b3164c9ec53e18c8a40ac9e553df996609ec65853078d224c1c7da53dd927224ec494886b20b643a481487bf0fe61ff482991ed914e47b29edcd3f1a820c2c1888f2ca7b3164479953d78d8a4a0a9eacf7702854f4e3d08932a7a3083c49d53cf877e0edc79853cd805a24f29ddd3bb12554f2e2de89ad0b6d4f260b793c7822207a29e2c81f104e40aa9e1c3ab12654f069678ea3258d4efe636824318dd4ef65b8811916dd4eee0b091a6a77322c441088dea69f201c9a753b788f60fc29dace9d2769457e2c2915ea76b3a648d85369a59a3c5c498936913ae4aea9d9c92722264a8a826d04d124d4ec61529376a75f24a48a88f2f0bf64b229d6d0851efa435a9d5c23f21154ea62e385c51e653c1e78390e0a74f08f494e4ec79d8e24c2867c9330532433a86fc06521bd4e9689b939ca747057c1c683f6a74324ec88292dea73f441449d4df79bee01dc49e539d84723fd29cdc4eb2096249a9cbc3a9272d4e666598cb127261c0c27984fd1e5d4e5e14f9180a72b36347be8d8aa72732cc65893510dfa24fa85dcd8d2176362a9c8cb4101f22cfa9c7c31305220d129c6c9251eee01348b186d112654e2e8c88e6d24f14e2620282452115464612f9190a0771eac81d538780f201cc79650f38cb215a49a5506da0da43ca9c2d1a926723cb29c1c6590ade4d2a861c6592696157c2ba90c29cd304147348e710b6e130496a538192620444798837907ea38549be537f9e8643029bec115022224f47988e6f9cde39b49708dd525a93de67358f30a26b03a406d80eb124a44949b2c29f26414d7e403934f24154dae94c9087824207aa867c9330096433a9bcc9390fe64b3478c85bca1bf3dfc03392170a553cae566809315954d46659870919614dbe640826918fd433e86789329bf737ec8795273a4e6070c9b7891d0a8e4dbc2a4892705fe49cc9a883fb1e56463c9aa90df2282249425b85e913724de4843855f0aea4dac49d90c3053e24c4402935ea6d7151c9b78549124e0bfc939935107f6463c9aa844920020f9c9a250878bd243bc2da85bf22f6) (ReplayFast.packedGroup 6 0x427a784cf091d5a3ccaa9fc65b0a5541c632e81c3037606c449c9071125154f6152833aa7e724349f9553ba7fe4502a9cd01b03564b12976d2ed197e48ec67a8cbb24ce33cc9238cb723ca33c492492411ab2424c7e3517f88020b5417c824f22fd54de6798cf1248e530aa9acd532a67477c6c754ef924a3f1400a8f809faf3f5ca77549f86fe0ffc128949eaa5333d492392612a5154c678c9010aa5f16dc4df85b8aa5b1d943b78f2ea77f26dc299543fa87e4efc492552ba48e4924a94cd5724dd4f665a093d9167d549e43888a49d3314ac74c852ca5974b2c49c51fd8c8640aca104f119e2247f48955525a59a548e313852caa43355c9388d5323bd547e2c28589221640aa72ac831205554766ca90911ec1545e3ff885d255d54663ce86ff25814c8e81d913ca9eb53d43588655037e24e44038781259a406c49394ff03f253e442c86ab207a1abc25f93232a3224ec1079517037644542db951d01da189c72a852f02c23dfc0cc817102de546c95181dd03ae471c1d28148aa3b21c440389270caa12fc88a921f224e4d349f2892502e24504a8dc2fb23a2446c87791c0aa3353d435881bf1272201c3c08f8b035e24a2a8bc1af1251469627c91a4aa2b04d40a083eca647249c9fe9322aa2720d44995511808e24942b79356aa1f0bec88954f5a9ea246c0df8938aa0313b4a80550d9efe41349cd94fba9f6438aa85c2cd2a130c3c19e55078a0e24a2a82c8af11b1540e81585b8aa03454429654ff9272215ca7c54fd85fa432aa7dc2fb22254e1e4549150a9eb53d40df8938a8d70ea4a3551a58a1646949c354f99272201c3c090e0a9ef24ec3418928a31319ec33e89292317105c49d5453a192051c6fe9452a91b050c0a380eb291953d6a7a865b097e1e042968807208f06bc0dd81bf208e24a2a7ad4f5097e196c3c0852d231643c27d1d04107d9462e49380c30bbe07f42f482a50d4e44dc32d88072172462c7d1861529d641328c5c927018642e40fe8e991efe1e041f691812516110c49292cd09da3bac797910111b63bec8c59288a203249c3ce830122013e8e2ef8927018642e42f385dd1efe0e941d589330e623e8c49284ed226a06bc49451359266140427d9151127e1e74265870122cd3e8e2ef8927018642e40fe869d0d4e44dc07480472282438c8e894eb21de21644298199045e39dc6f893fb1f463a3aa7ad4f5226e17a42ef8927054a42dc1d4865b21e207ec3c08f7f100e0bfc0618443209a438442c8465226a06640ec9188a9eb53d40d78928a9eb195c25f87810a5a201c0dd81bf208f16dc31392cc9c03380482354f3874e4a1aa78c807269e43127ecd17b087243826eec92b0cae3fd2926c65b21b150be882821325b952a645590529cef052c73b8142a9830c241a054c3a9865304a5452f1a982530c9785325a982530c9925249a98649228f1d4c323c53f6ea618fdaa97f52fca17924ca3c352fca1791e0a47f50bca5f923ea47b52fca17923c9fa33f446ee4f6da85e3db27e4d42f1f913da6a178f68a3b750bca5f91da9fa752fc7e94f679ece3f6297ad42f25e94996a5f942f24c94976a61925c9f8752fca178fc2a48f530c9235241a982490284fd4bf213d49bea60926ea3bf53048ef52efa9864bba930d4c324c13f1ea618fc6a48b52fca179244a0cb50bca5f9064a9df52fc59b54eda97e2ce27bacf7516a5480e17e920329d539de73b8e031e6153ae18082ff11ad53a68ab893a9de70eac02681472192036ca294e9f9d3e3bcc7975453a8a60fb2a73c65902e605ac88e892910d645448d854e590b2100c49c54e3a20a24ec341902112513de673c8f78a8c724c43629462a9c31ce439e83ec9fe324e43b6864710e63fc2a6fc049060e432aa6ed01b10d6400aa6dd13329b31c0437c893ea9af188429654d5924a1ea43d591c92552458c29b86cd1d4240eaa69c7fd2409534649d886b25a5411e73e9046a99f169496754cd877a0dec1f954cb99661c1c65852ab8b72189c9554de3a5a23e7c6f1893ca99306f44954eab9dca3aac79787a7127d4c4e1c093129fff12dc7ff54c78c3a14b2a62c6c7251d49f6360927c9ee347947f38e13a86638626eccdd91c2624f2867c8b511b54f0e9e190ce9fa33dd47e88b571ee22cfc4bf8b409ecf50bc5728f66a867331ca198cc8a987346c9748d1ca98336148208d829eeb3dd4a5fcb2d01da2cbaa17ca1f098228727b8cb511ee14efe9df942f126152f62b18924a9773ddc86554b9a6fe3af2a5bc4bf0a5552ce25b94b2a96b40c445254b38ad216d285cce5502c242e2a1bc9390cb6487c2db943721d152c633e86bea95f21a49664e55a09e07e40b08e54a8a321ac9184e55875e4ffc4ed8933053601341f6918107e243d40a181471caa5142a56c9ab0a6152ae3be8787290952a692492411aae35646a893f11f8d4c8e3a29322a94f2a749c38a9ea94b12dc492504f82c2413aa51cc6d049631baa50c249293f03cc845549d8b7a16dc9e580ed124a0124803549b9efe019c49284b720c6526675a91f0a92f01c403a8f2ca82f0a4ca0b54958cf61afa8e3d1c71275524e7ae84911f7947ce02684b723e6401aa48c82b126601349e286430b6e436c803c4bf126212dc4928067098212dc4928241252d3a6e9538e9b22c5413e82790b9905e07e4416922d28e6)))) (q (q (q (ReplayFast.packedGroup 6 0x50540f795452ad643bc77881e711ae44060458835126649dc14d9101201d55ae49388dd2a8e4ffc49991ad24ee41fc880ce232235505633c891b02d63d2449388b511ba551c9ff893324ee0a6c7c381ef2a8a388c8965513a00249da9bac549124e07bc34c854727ce246caa789b90cf24dd4457954712663bb42b48924a6eb249c0f788591276441448d87810cf2411c0b5892926ea22f445f8efb2a26249477685cd22cd52f640384bf205654baa22d51d288a33cca94551390a6158c8e9935b1e6621c40e192cca6eb05ac494892703de214c7a4954712663bb4492856323a63ccc43893749ddb249c17e9142a6eb05c449381ef10b206040e192cd26b63abc2b1892526ea3bb470b82fb22aa450ca8994bc9ddb24ec796955d1c5249dc7768340a6eb249c0f781dd26ea5054776d51323a1411e0f7934ca7cf249c2a493e710b221544298857208e3bb4880956b223a5512ab5c1ef1eca4d32880c92703de246c33c8823114e474446d879d1266450c2b489249ddb249c0f794e72699411e49393e710ae07bc42a88592a9e1e044dc891b0cf246f48238823114e236c77694e723ae3dfc0328067124a12e42979151036224a2776c679137246f4776869920e13bb63ce89331dda249c0f785492202215c2a486791236249c2a388a71046474442c806d123606c4494886b20a6556483f5047923619e482388a92ad624ccaa3c8350f3a236aab5d0472a9e4f9c2a385492ad6249c17e8f7722aa0bf414d8f86aad715242a3892705fa46b40f791431e921e044dc891b2ad644740b9816b232624a4aaa886b22323ad49ad8f8b200249daab5c5490a8e249c17e88571e9226e48de885923ae01b4796829b1f0d411eaa789b9237a249c9f3885703de215442c878129ce475c7bf806500ce249425c852f22a206c4494537b80ce2494267937aa7cf177c9f3531d925221ac98e9192a7cf19e448d93e711be229c46b892729d6411caa7878113721524ab589332a8e4c9c49281ef2281551e3d188a71de243bc48d8679124e53ac3c089b9237a551c452935b124e26e42a4891b0cf207bca7391290b9e534c7588eb71d72557c0f4955529c64084964554790d6239c49481b71f3555ae33c956b20e246f2ab5c6791236237c453892729d61e04993956b12494c9e2b1857b264e551a9f3d54f0f02249c4dc8549123620d49f3893305fa177cab28563124a55ae0f79142aacb19e483891bca08f553c4dc8549208e19e448d88ab11be20d449988dd27fe249c0f79143124a177c83891d2a7cf208c9f29327a6b64c9a823d54f1372177c33c891b124e215c0f7867d1f3621643c08807097e411c83891bca08f4d340b98989208e464aaa7c54713721524498954f0f0e0b744ca82df05960b4c9f3893b2aca55ac2ef9569229e3c2c9f9514f924e444c2ef891b0cf2216442a8857293607bc7478f2d27664a947a48f7f00ce3ddca738925269a12dc8a794d3125251a681081eaa7e7177c493891b0cf24fcc455867d10a647440f794691266450c49290f3296645eca8a5469a0a2249c8a0946922d955ae9f3956a9e1724ec48d8867259a3c2c863556b8cf224ec2ef9070aad3246c33c88df20b64fcc87788e710d624a449391131f3640840f6816b03cd559e473905aaacb24c4aa782cb124e152441a893305fa20d44938933009a45529f3c9310a8e553c4ca89270a924f9c41a893305fa46b488753e79262151caa7854927cd52f67bb85cf008e52f2a8ac9272a2a3e6c0fc8e24aac73faca948cf32ac3499c7f49433196d555ea758e8f10b2215c03181ef2aad4f9e4ca8927123619e49f394eb235a443a9f3c2cb132a216442b93e6aabf249c1019140a7cf249ca4d8e8f221d526e49381ef00c6526aaa7c9310a8e249c2a4954f12664f9caa994e510ae0a7c19e833b06120c3c8ab82fb1e5a07bca4d555d90ae5394aac549ba936249aaacc1ef2ab1556e0b88198a93705c4045949b21c555668ab911b2aaf05c48eb50cf8f3a433aaaac5150a364aa2aa9c835124e246c33c94eb053e0cea8b6c5cf040644a2792d2a112ea432aa5ace311d8d4f9e498829f27ce15242a3833ca7cf553c4998931137215249f385df29694816434876d20b552d648d8679106a249ca75893b03de44a4a5a54d3930a173aa5ac67920e2249c0f786791236237c45388d7296a173ca9d8925296612dca6954b58cf2246c46f88a729d640443f988672969526e09d8198a7cf24ec41a8547124e26e42a4891b0cf2539442a885310ae177c0f793e729c61a0c33e911d12525514a4d91d111b644a43ce85cf228206c449294b3096e221c9028f25227a45b43da954d22aa4724036938d2539526e493885729ca551433c89b903de43bc45381e920e2526c0948f3ca937019ca4d8925204a52ca9f3c679123624ec42988551f364f9c45388a9035e24a4435902b2aa3454496753e78cf2246c7cd8927127607bc42b885529ca20d48e888db0f3a4f9c829886b035e24a29f3c9272a9a01b494e8247124a539c8eb93e72965553e4988547124e1524a42554d862255328c9d1931251553618593371e823cb28aac92703de45529c3d38720a5552e87781e8aa9322a47975143a286249aaa3d3e51e66229c46f554583de4d32aa1c1c3127137ae6f58f2caa830a7c16f833a9d5b2d7c5b08b572722) (ReplayFast.packedGroup 6 0x39ba8e5c769239539c6738938aa70b38fc9c24df59bea37e29a1d343127153c68bd94f0a9ff1944a7f5205a40a24e2a6fd4df124d51b6103946ca7df19649f753a785b64e9a9c6c04727194d362b3934ca69719649a555178ae2545aa4fc3a3293d546645795189fb321647ec541fa83e2492896d2cd0c4e16e28d0d1a103d14c868d989289f2f45ec4018f96aaa743bc47050459942328c8228c9aa6db24ec1f8833d1efa4cdc89551c1a03645ec9564f1f86464ada8b2d19d07e5556633e8e289dbf4a4476f928ea89b51344945557a1de400a711ce231255545e41886c32a2d388e2f486491fe946eea1f91bb12654dd69ba8926a7a73e8c9e9537ba9ca117487788dea7a70fb4a72846107564f4c46b50159256151caadc92b0cf64b7275fcfc71ab1526e49c88070cae43829add01b26b54f962ad93e4a6b743bc4738e289f6f24ac2a386591fe94c262a3852a9c5324ec8828ffcaa3724ac31f868325b94efe9df852aa8a3514449c51bd85ba24c29f3cbbd02e62efaa0ec92703de5072778d0131de2235aa89c8350f3a235a792cf25124d553e2a3954f0a9220d498f8932aa9f553c4dc951327ce177c8de514190de3cba8ded1bd123619e40dd8f9aa7cf177c9f35045993251047a95527997a3facab09444a6eb07bc9d953e7aa2626e448d86791f3606fc2a385491372553c9f393752a26549c14f82a5124e19e448d8f9b03f224ec3c081bb045e06bc8e98929100e53e425f8925259a215482291411e82546aa93c67912363e6ca938e29123619e449394eb10b21e040fc9309127608bc40392cd20363edc9ad4e298cf2246c4938f9b03f206ec8e9914112494c26493891b0cf2215c2bb94eb22822492a93c1bf1f35544e9ba93e71276553c2a38927137215242a186992a26549c42c885726122244714949b2a17542c747833b067e0c248004e29927644144938549123619e47148ebf082a526c7474e29853624cc3c0829f27622494493854903de4502984c54727ce24ec2a185491372553c9ba86992a26441448d89270cf24c247148ebf2ab552f687791c6aab71524aaf856912493afe8e8831f1d7d38a63c089b91236406c40392cca3473a848d1555d9252454496253099276544ca93885710b24414493891b0cf24c7c49982030b9a03b498493ff23a20bec8b390ef1e4e557419e8e291d1e018caad555d90ae214c42c91572aba3cf4a5e8928a613249c1019105067e557c712918f22ae24940a08135221e3cf48e9931923020fb449483f1070619ec23783b527923cc27dbd1d1063a3afe8778ffca0ff43bc8e85293a576275c949535b924e0cf419d830f29363a3a98fc92705fa080c98f5527924e246c33c88df03de246c33c892729d6549c33d8929228224940d891d2aa4f43bc48d8679124e53ac49d91050f02450449291d32792549c9ad81b11251549e7a78f2702be4c7c49991af054a1ce471291cf02820e0ca70531f924e013498f535b8ac615ec9ad95271e65544e49d9105124e246c33c951311ae237ca7590ef03de41fc3338ebf1e523edc8d69309202a1a44347507f924e53ac2e794252252455c83f8932aa27249c0f7885710b2544c8de892723ae019c49284b926f6388c49955139276441449381ef02e205ac49490152a26388c4995513925221548a8885710b2249c8de893b0f02246c33c951323a20becaab951b21de55647fe8415100e4b32a89c92703de07043c095132abe057c49284b90d8a4dec29790cb254647240e1814122ca472c8bd94e11e3d405680a8927123619e446f94eb23821fc4a89893326da557c492536d8972557c9b65513924e013498f536da2521b142e792a71e524db28e0c6791236237c877892729d6235c3c090e1114a47041849513200254ec499833b2aa64c8449250158ff6214c95786c30d9224cc7768924a6eb4f9caa789b90a92151c48d867926ea40548969547124e24cc17e829b1f0e249c49982fd009a4552896c93b220a46f47a4891b0f02249c33c90ef1de23bec0f7912d11ae216442b8e231266459c88080e11eee44a449282fb2aae019caac91d721c6075c0af8e29257205341e9833c9c47249c0f7893b05fa0134865915720fd44b649381ef21de24ec48d882d107220d445e893324ee0a6c17e8e29210246b489683bd076a544c7118e21246a3c3487093e522f63d0c8465015aa9e26e49ba91bd0bbe4052880c933099e459a80ac91b0cf206ec7cd5375aa9e1e0449389b90a92246c33c9375202a4404457816b1252177c7cd81bf100e517c8085101924e246c33c9547126607bc77685691249405648d8679202a44042e594151f36232c0df94f8a20319e448d88df202621642ef934d03f23e6a80acef1282a235c42c885703de4d32a0ac5cb209e3e6a9bacf492a9e1e042a389271372152448d867926ea215c2bb8561124a505477888af11ae405441a8f0d126649dc16682d505fa012498b91132541505642b8781124e246c33c88df2a8e4f944998f0d088a49da9bacf4927ce24ecaa787810a8e249c4dc8549123619e49ba9415125219ec0f7910102e255ac77888d7106a51baab5cf49124e246c33c88df2a8e51be4998eed2a262494786946ea203249c48d8679220255ac823510183de441448d867921de3bc40f388d72202411aa0ac93b220a249c48d867902d6)) (q (ReplayFast.packedGroup 6 0x30c495949f2b7f24742f48ff6a93f0a6c49c81f1009a030c49582fd28a644dc32a949f124a56fcade837706fe4064076943aab7b56f41fa55bf817e12dc061892b0caa40f497482cd05aa14ac8898f7f253156f649c834508ea262c956549f83e20134a2991370536030c4958655293e03b48ce901907e9527e0f8804d05360514835811126c20fd4a4f9084ab77030c49586550cf2177c7fb55b992721e049668621261d56de0a181471bfa50627b3cf672b6b2c2481e8b06ab673f247e68fcf15c63cac7b654a39e5e45443b3852ca2e745cca518924ab6337bc79655af822a043c8c89008ab5b186c29855aba2f6200ca2455a9a7fe1e849e151ff809647faad3d023234d569648d80c3234d51e6a8e91d8aa6f24cc66394cb2a6d3b561c39037053e4ab423a833ca2f3104c8e34f239162236a793cf271e4645e2768ced11daa51e2a29c3ab0536514aad1c20101860bfc8265445ab0e566465f923b24b6323c8488d951ec251149929267193232eca208c89194d56860fe80c305fa4132a82c79d2a09567e800959d882a4ab2a81d27f2a05566e7f093bd16f156666498ca919563264a208c8ca8f343fca3c559785fa24cc88588a72579565689b900aaa6b49847e38d572a69564e048911b1e5a564620a8ffcab1f104c80453d191524f42ac6c8050bc2159c80b558b81b603ac798908506ee0fcaac4c5470ef63e428fac06d23e95076493804d2839393e7278e471bbe47649ca8f60aa6f561c7ab8cf5194e411465d8cb724ce4794a9b558799da0a9467555859256105c8c489290c7e4b6aaa3d1372a8e4e2aac1d02528bd52562ef9494aa6316d4a98952ea92b19bca4a5581a84a24caa54c93b0d1652a2a30d4611271554649488731daa3b443239550aaff4f04797556992721904ab44f1d91ae3c7446e557d91ba276c46f557b9f1624a2abccc8924ce329c65d50ad8f0a42b2abbc91f11ad55d62f286750d7d4a6e121929aaae724e448c95718efa4382ab7c31f257155b600692e4a2db4ba41a2829f0f0224c2a8acf99129a4b42879c47507e951c6a388938a7eb24e43f993f4a7e70a7c16f82ff067537ae1d494809c6b38fc71a8deaa73f43a430f85bca73b40f489b939c9d6f1934aa28eb7273d3c2e1878340a29f02640f15569927221ac489905aaacb088488289290d1a24ea964c93b089640869e491c6a0af4ffc17e82ff20ae24ca75cd17b204a51d41fa4eb78c9a244caa2868d044224a2a71c231226e538c7cd5327846244dc7fa92db13aa4e7aaa2d03d04664b72984c77d2611486e2f4921b100615d49fc93caa08f247c3d088daa8df4a4c498527d89e249f2a84d1d1063e43bc95c556b817e55ac74782cf2a1155ae19f833b05ae446a83ccdab23b1457e2ef86571f353b96296852b1dca4722a12c04d2191458e84291c71c664ae277ec2dd097e24c2a0ac1bb125547fe0b090c8a5634a544d992b0a66738cc999553b923e3fd2a87d009029547f664d944119313bb60df85e91255423684689330316249c0268927207a065417e90caa83b249c8aa940b0606018ca0e54279cf2078a846c18b2119462e45888ab2316509a846d4e50c1e1814301861310ae21748468eed226e03a48fe89292a1e20dc41a8143008e249a8fec1b51271543e42b8939036a539430786050c06184c42b885f10ba42347768195127240f489b94390d3203a435689272a1e177c8c3955f008e45a40a191fd255a406c8d89427115e45428fec3a506ee4022a87c939059a249caaf80472a1e438aa1cc1bf12553bb60ca903d127206fc0e181b5125624a42a18545124e3bb4a1c82dd059a24c4a1091fd2a3e2084a9d955f22ce3a3c7bb808b21c550e649c81b51252070ca1c882123fe40ac80c851b255a406c9625439a07a24e40df892b1dda249c0da892903860614a9d94391262557ca0a83871dfa4ab2a0ac92b1f3645a4a71867b0d0643bca0a893b082a0c3c7144efd8a8e40f4486891d12760a7c19e8475206e261c1fa54399256249c2a28543125240f449c9421202e47f4a8f917b22ce4ab47bb90e321960beca1c890d12761054889543985f645a44539113082a24ea846d4e50c26185442b903d0c0a180c42e8925032a24e40df81c3036a24ac49485450a8e150c25b91f1211a16fca1c951f10423bf449886c522c63a34a12931f22be1cc48994efd8c26215c49c81c3096e18142da917b037e24ac4938547036a24a40c2903d0c2a183ca7282dd290a4ab477e90791f36538c341893b082a50548659375271b4e3494e541585f645a488990ef03cd3bf616e88c9121a2474899893b05420cf423a90372383261c1fa508d927206fc4958927124a070c25b85430a8e15140da8929207a065489b86990d5a17a498f908d238240ac4108efd126245dc1c3829f22d24ab4a27833d21de229c45893c908ee24ea77ed02b104247c449389250d8a4d5c8b190cb1d1a509477e9168a38344648e085b89dfb40ac8af87311df9423649384b705aa0b74166893126ae444c8715235867a38cc7474e219d1e4552880c4bb24353c867909052aa8f47bc8d34df98c3a1694297538b910e167c96351998e7e0a84a0c5381822e4e029bece0d26f9477e8ef9198a4e3477c9384f759eea2da2a76cf7516cd3d9e7b394eca07b152481e892a9cd303dc7344e6f9cc6) (ReplayFast.packedGroup 6 0x3a3c152829f05460a5418f88d91e8e105449890ef1e5e564495b8efb04464acc49e86c7233a3e7aa44c92b2bee243448f95f927ee183427589251efe011caff94891f3239344c8845103c2051c8a383a501ba4674b02936107de580e2099607864e4b7a726ce4d03aa051c8a3839f074a03748ce960526c20fbc2098327256d3e667bf84eb124a011caff808b2a1a4134a858415061e4ffc46c90ef1c9a4adc0ea83d3028d52260239041297e0ddc9444def878e0f14492804702ca4674aff8def01124ce4a448f989bab4b846ea8f98a2f30fbc19392b8abef57dc306957d21de26d449584eb124a3dfc02395ff011645e4a71939d2b2241328bcc4eb124a011c306917906ee0dfcb0290572bf945e62758925008e57dc306957d21de57e49fb892b297e53ac826910d220657f4726ce4d074a4f42726d6051c9a45e29e3c41723664f1c1fe91c6abef1834abe95f909ce13c447688a9221a3cbc7a3950cabf324ac30689b509e2139c49d890d2bf257dc49c55f9925624ec48689b50c1a57e4a7286110c02215cb03913720325804b015607abf224ec42b86010c225394495890d0c1a581aaffd5ff21c5581e49584eb124a26d402396012c060ddc1bf90190bbe581680495fb01ba451ab01c92b23664ab4494901b0d06546c28a91b0ac0313ac49280471efe0b3416a950d222657fe4bb9298abf324ac49d890d0c1a26d427884e72afa22a47978f472bf24e74a8655f9927624ac486860d09d62494afc94eb036a24ac48689290d06443482655fd9efe4e6cadd90caabf74024798839f028d57e68208835008e03a40a155f790ae552690295492af957d604290e2abe7490c7ee95f117ae47a492990a72bca54a4af78f551f7f49a47ea93bd23ba47aaa8ad515124952fe820883507e64674976c04702854f460778142a2d352041f9893106ee53e27ebc8b50f3a2362949c9310a5a3ba494950919eae329c8228cbb2ac232dcaf091e524c257b46ab8fc71aa6477a9fbc1f127ed477e8ef90912a654fde9fb8fd722d2083c49d51699fae20ac061860d27ee08348268929121247bc4da84f109ce480c8b4860127a254de79791512a6d3f5e9fb892b220618344da891d0bd23e6a7f9c6c3251d54de43c91b0aba724e44019572a7ef4fdc49c95d305fe54dc7f9904caa6f1834ae982ff136a568c826892b0bd23fe2ae9d3f71272574c877882b122e45a480986771256030c82651bba37654da822d1bb208956d6ada8fd6ab0f561c97652f1a376561c9785325ab0e4c929f3d3e72b6a46eca5f51e1a7ce56d48f0523fab6a48fa91ed5b52479476eada91da9fcb561c7f24fcbab6a3f2a7a8d1bb1ea149968dd93e72b6a49927a9d1bb1ea54976ac3925c9f874f9cada8fc29eaf46ec7ab52efab0e4bba922d5b527ce4912832d3e72b6a4192925d1bb249547ae9f391ea9fa33f449f38fbe9f834f9c7e88fc0abe34f9c5e355efa37631daaf6d58719e13dd67ba8b809ecf3d9c5a755eb9eea2e0aaf4d3e71791579e9f38bcaabcb46ec63c55e3a37631eaaf0d58719e5577eac38cf4abbb3d9c5a653f7a7ee24740df892aa7ef4e6c9fb8f7f05fe432c061903d0c1a388aaedc0c3125619d42f28ff6a7ef574c7bf93f727fe432c81e80c3125619dc71155d9994a3224ae2ccc12b89575e987861d0b6d5676168959ca7ef43bc41588db0c162382ae9d5d327ee24ac48b81bf1271564649d82fb2b223a3aaeac41306fa4ab29fbd5d31256030c9fb91a7226e26048268939100626d441588571f1e53ac29286070b694fdeae981bf125543964928def21c9574eae993f72b46574c9fb8f7f0c1a4e6c49c8921220e388a9fbc939124213c4273882b0cee215c7788f2f0eda200c7c755d3923a3dfc41595d301864e6c9fb90cb21c60becac955d3a73620acae98f7f2baa40f486590e305f6564aaeac6771c45574e33b8e23207a4e6c9fbc67709e2139c7bf90cb21c6474417d93f6ab2724ec0459592ab23446cac853f791524fdc88954fba9f6432aae8ca9d1ed9573e1fc9112aaf319d485f4dff9bfa37fc0f455b1813238fcad88f98aa53561c6498c8f195632fc91d8f3f2a524c9467991fd2af15736a4d87791271572e88192d6ab93502c94c50638caa418aa49cfd11ece3dd48dd95b527ce2e0484e8bcb17be4bd47e68fd7169e2d8c5be90a117922f6c92b90a3247231ec5a48b5f16f23f745e38bd724b2426c8538c792b323efc8528f5125d624947b68fcb213e47748f5926d23ce3d5463b8c8f194a330479f9563194232247ab91b924d6524c8f055c7991257166509563ab0e558aae1c04d028d570610180e128493dc68cf8f70a2e724a449d94a90d1647e481d53919ece56d49f391bb2b0e2d345b18b7d21422f245ed925f1f923f347eb8b4916be2de47ee8bc717ae47a492990a718f2303c79591e71eda3d547e58c77213e323c8ee8ca523d633047ea8f3f24d63d5c6509563997a558aa76c1710116079a887d1611d1e443a8b0c30f22c150fe465904e9ee74614a5389289ef73dec4944f699ed23db47de8acd159637bc7b989269fa33dd49de8fd09eeb3d9c7ba8b4d287e24a4a76939116ad50fe7b38f7522fa2d328ddd1bb126250fc8b989329fa32e047e855bda2364cfa75dceb51d764462942c939122e214c94250fb925619c487d549f8756))) (q (q (ReplayFast.packedGroup 6 0x24947c08fc50022004c49e4fc19eae329c8228cc11f814dce49493731e5d3f0679f9562aa6f54dc4944def9bde24ac7e0893b121a19dcafc93f709d624944da8f7f05fe42d4023820b07524134aff939d2242078494484651cc653948b44def92563f0449d890d0cee57e49fb84eb124a26d47bf82ff1bde57f402383a9209a441caff80c1017a4e74886951b2242050c8cb83f307da440c4948de51c1a075c0f080ef12620a54b0284651c0253fc49e95cf085601d497055fd925657e417f8fc112762434afe8def840e57e285ad17b236a24e47c6891b2b7651929e8c04727a242d286ec15f21b93f06afc8fc1032e0bfc22583a908c9378620983332559581e8f295ec9f8307d4afc5353916a4d4aa3cd47923354e6e1d59286ab23497c92c8be917ae45f4af8909f24863f72ae3d0a72bc94ea65b893a916dd46e64988c992372571a8cec77b0e6e1f22a9dc5472a75500e7ee8f552be2500aafcc1f12bf1416648c9058a22f177c77855139256247c83055c7994a571a778c92b1236553c7fa52f1a5e23d5c8fe8ca72b8955de3d09576a2cb2dc45b7811d22c93e3e7ee95f0a6b73d5465095ef191158367b68fcaabef2434455957cabf318344da84f109ce57e406195f71272215c0b09549127658349ad820f234d583627384f1136a1834afb893910ae552449d84eb2bf205840618925209a5834a75820f2b495836820928aaa9324e44839548a6b71834afb893910ae20d448d94eb2bf957de0df95f98c1a13ac49289b509e2139c49595f92bee24e448d88572afa43bc9ad960d22f63e3c7ca85230f021db480d88e925ba24c4797910307023bc4a8991c72082445a9add0ef1272215c495891b09d624944da8f7f226e538c9ce8ff51f36148c476905b20364d6c023904d20060c3caff919d1d1e53e48728930ac1b57dc49c88570c1a24ac48d95f909ce13c44da93f709d62494a5f8ef129d63cbc3b68f8f20b63bac826903d017e3fe42d7852cabef1854afb5279878e49e2a44cf55191a57bc9784e4d88264ab2afbd5f909ce13c44da93f70c1a24ac2758f7f2bee247c486891b1c9a522489b960d106a46d47eb8f2f2b2240f499392db2b0a19ec9cd8f472bfe3f04aff80bd018225dc0ad89870266581c6f083dd078a37bc49e90011f3e56c41a2559189e2139c306960d125657e4afb890d123e13ac7bf939b2b21543654e850b153d5836a4491371c9a24acafb891b121a247cafc89b527ee183427589251efe011c0af816502b6261caff960d207a02f499392db2b0a19ec4948fc12a1a45ec1bf838707b64064498900325be03b490084bf1cfe0c4c6f285b726c241b449e93351c063752a86c987124a011cb03919d2a1a451a7e0ce3f1c8638a2b03d60707e9543649280472bfe379405e897702b605941ee83c51bde378c49e9001068a0c3cad8560da91224acafb890d123e5834afc54899c9a24acafb891b121a247cafc84e709e226d49fb860d09d63dfca4488351fae3cbca86939b2bfe40f449591b5124a177c96d9585220619ec7e0919d1f820f1c4948f99017a03047a38de1127a06e4b004de1811e02246f08f2d20024e8496856018ace02fc4bb903d1e8e20d47eb8f9f2b623ff4877960111b224c487f84bf2a2e405c363852d0fea3ba482892b10e26173aad8c325255a389c88d95b11bae4ce26fac0871be9543627884e70c1a3934a4488351fae3cbc7a3950cac07471c2098f309f83581c1f750b5a22e42d2b00d03705ba5824a41549f9eaa57ba726d39b136a1834726892b293e4fdcafb96012bf2139c278890d123613ac7bf8fc12bfd4e8671392aca2f30f7423783449f8302440459001011a24ac81e9327017a030405f91b5106a261c09981231f8243bc46c879d1e5e3d1c889917907ea0a7c193893121fe4e827e0c18503d1527e49595f71c9a57e4486891f2c19580689b93f72bf236dc27384f1136a18344958fed121a466c48d8dad23b2547448f8d51188e2b9427589251efe011cb00815f02ca056c4c395ff16ae583481e949f264e4b6c6638fc106ee0dfc80c900924013f0605f903d008e2e1c7e0845103c2451c8ce80dd01de0fd4b018f309f832ad460793bd1eea4274af38fc11e564bd47e695b51ece2d8c5be90a12bd22f84852924b010a02348499593278e24a45f3918522fa1a0433f90971eda2d248518fcb16be48e484f8b792bc647747ee91eb2be22f745ec925f23d2426c8f390a71eaa5794af78c93249e54a46598cb126a24cbc37e921522a214b487f8931053e091c1fa8ec71bb24312b06cf7f09d6249402395ff01165434a858415061e0f7496f960b93224ada726d3f72bf2139c27889b50c1a24acafb890d1236247c2758f7f29124e6c7265165823624f2726c92b236a57fc7269590a2f30f141e38467127a397e9568e271f3d37fe6ff90851cbe398494e4e4d817e25dc81e80910116400441a89251c9a45e487781e111b21e747979165029a582481b83ef12620c9c87f93a19256177c96d84bf274214b420b9506ac1311bc1e98344a2cb04f48b25179818225dc048808b2002021404691792b2546d62ef91b4a2f324948bc83c5078e0ef48ce893d1f3e09547139009255a3e740a64e4d9256440c2ef92da9f330f1414a83eeab2357fc048808b200202140468835124a432ca85927727fe) (ReplayFast.packedGroup 6 0x1e748e45453904e207ca1b5591981e4ef47ba909d2bce2f7c7e48fcd2b6a3d9c7958f6d1f963f4c5b28b7d214257a45ed9257214648e4af18ead2b22426c85395e5192632a47e890a524964bac07580db272a514a8bfc92b0ce245faae8d2f51f9a56d45a48fd3167e3f2c0d195d0a80757bc5bc9402a6b7532ca9450c9a26e080c0238f7101d243248208f3d12665394abb53799d5206c479e86230b7e4de4a728ec127d23bac9835007a47e2f3c7e88f75213a579c5ef90a52496425c85192392bc64bd47e695b51ece2d245b28b7d214257a45ed925f2136429caf28c93249e24947bf8527097e12f425a9007156a24c464d8933198e3db40198ca927263f2c94b909f04922d847988b7926de3f7464695f1194a2f5cac391e926b5535ea6b92cca05b214c81651179256195433c9116a3fb539479e53a18a8e4e848304fc39eea4274af38bdf1fa2425c92a924b2bba4bd47e695b516922d945be90a12bd22f6c92f909b214e5794649924f16be2de47ee95f117ae47a48f38f552bde323ca948cab1f8249ac7ea91eb23ba427c7e58f6d153a2a7c286850f2725521ea438f7aa98720844188f32a5b34b644e192dcabef19c4afb52479256177c33c8f9aa7674a749d951bb9eda3f2c84f91dd23d6331c4958657188e3f549358f57194e4114660952b197a5584aef91bb2bc24cac92394c3283e57b47e191e523fa4992995cf33204a4caab0bd3fb20a558560f8808d022a07aa9add1e726b5584e04c81eaa48b47748f58b791fba57c45ec926d24a6429caf28c93195232fc91d95df2be64912a90d529248b3d846c68f611b164d1c422941f1f0a491483292691eaa57bc6478f57194a3284a905453a87a514a89cc9391e5e54b489c52a1a54625649505611836624a2915c9250e221c54399922b254d583e0779312a87f2374a1f88da9bb340246ec8f30a05b1ff4418902cabeb02ecafa4dd988a207a2976c0e925d94f1e06d95faa673547c8994dd783de03a40cc8ee9808e438c71fc1d7228d4c1e983868e9e2f0a6487a552ba4763faca198cba9ee3080c89b80e925d93f0eaef93e71f86328c65e95611ee25784af6952aa5774b3449889392576472c78b8fb49c7338e471f92a2a02f24ac81e8ff92743273c96b5601813207926eacf9b13724b6299acfcd2b69517649c87f128b951c649c864128e141b688181e6ab633284ac355cf92664724362879d25663bec46d5107809a397aafec499257d45a688e893a9cc7052c0eb80b2a243075c94c560dac1a427a6f7c92b0c9a3fd2ad1c92b0c9a3e6a6ffcfc91f9a56d45a48b5f16f2490c5b8909f0cd63f2c5668f6ca927524c7b054df92561a0c31b92dca8a74e447b0547190d651c29e1c6e50dc64a9a87bc93b22564b4c45488791e5d434683390d11e5d476e10f91daa9830bd4a6050b5808e42d28b2d5b515ca3f32933d2672bc157e67e5909ea47f48fc27589252bf224cc0248f7f03fa459291fd23f21ee57e42758933124a0bf4a7f93c3126143de495923f123624e291fd23f09d62494afc893300923dfc8b290f7131e48fe91f945321ee24ac88189b50cee17a47cd55c5ab8a3d8291fd453123a24aaa29d0f71256440c27589252bf224cc02489b51efe19dc0f88e5f264e4b6c2ef9452a1ef43dc27589252bf224cc0248f7f03e248fc8b28917124a012449586771c46397e81e8e5ea47f07c487b84eb124a57e44998049136a3dfc91f9165818653f291fc925126601244958677123648fc8b294df1ff2177c6ff516592662494024892b0cee246c91f911728a548fe495939d1cbf0bf48654dff92660124a295117a22e24aaad0c79b2b41582645788e0ab4322a447050f7a1ee57e4ad08932a1a322a446e50bfa17e24aaaedc0fb25c152c62a394b0a17f151c85f50f7925613ac49295f9126601244da8f7f0cee43dcaed913705fa434433d92db207a3c92a89ca9d234a2a7a868c1b512513e6688d8344aa7754ec495517fa2fe24aaaedd5f912660bf449584eb136a576c7cc891d0cee24942f48ff92abd3e664998925009207c4a2955dba1ee24ac33b84eb124a57e44998049136a3dfcaed891d0bca3fe483d82fd21963e64ac68931027e43427ccc1b91251576eafc8933136a576a8bfc90d2105576e49591b507564a1a87bc92b0cee13ac49295f9126601244da8f7f05fa3c9481e90f7121a4e74add81f11c46514a87bc4eb124a57e449980491efe0bf4792892b0cee26d449d81ef21ee024404590012bb64e7448f829b068a45fc88d55db924a0bf449d80491e4a40f449586772bb6514c48e8e22abb7249417e90f70122022c800808d00923c9405e80c1125619dcaed91b505364a1c1f78f99078e24f42ef9513068a58247ce911b1bfe397aaedc91d2bb5476e8ed9226a9632454a5851db82f23cb2a90ccbd196e499c8f295e12bda49847e39520ab3757745b195eb1f923f34ada8b4916be2dfc7f195e717be425cacd95e917b6497c92892392bc6476c91f8fdf2be22f5c8f49253214e57946498ca923ce3d54af78c8f194a330491d95df1fa2495492592eb24b647ac7ea926b25e23d5c8228cbd24ce57849308d5724e2354c7e395ed1ee23d4c9f38c8118fe09ac8b255f9abf2568c6f7504da26e3fd285ac0dd0222451a86ec04721b94fce05f93f2a7ef0f1414a83f49f8b)) (q (ReplayFast.packedGroup 6 0x53e488895731e1a416c498917b2b563bac14c823902b6059483383f5202e4b5c88b910302d6585474988f511ce1f2447082fd066e02f438b929f21ea38449818e7b1cc237dc49e80db1e6204049705303925205ac0cc91471cba39f2749cea91dd624a449d93071f6a0f1474988831bee4c0c28851e392721df481e86571252478ca729635124a12dc74c92410186405a920c9390cae080ca728f3d21b6221c8bd80db01d6215481e81af1ff24b5c4609103248240ec19c926f1efa57b6842913ca4df0fd409883eea48305ac49d90851bb20cac21292dea3c724e432b94f919361df482d8f0d2ae6444449987a1156a40f46d5820317d224a45ab8bcf1fa206bc4c48c47202e4b5c88b8ae5181e440c5c38f2b277a4264b0a8f7525ea57449258bdf266a3d9c5af909716fa2de485190a11f1e58b45ed8bd725d6497c8f4909b23ce571ca4f8ebf23c603b40748925096e54fc29685bf1d523bac76091c924574c1c3d495a10f9248aca614ebf8132028c0f5936b02564d7a8f1ccc71936324c6548c8f194a330491d925b126224cc3d0903d1b2a36dc7f69147021e478c9f888f111ea23e44738d8d0f92377c47080c1017a476438691711ec232cc6448cbb1942499c65b92612c0e3afc97751e3a2060cacaff81e11ff93f967f291e29fb73f947ed5381821e4e02977d2ef2481497692e926e9fcf3f9caf655ebabd63f8a7bacf75213957beaf5909c9ecf3d9c5b24fd39ece2d8aaeed5dd16c53f2e7e58fd2a4c7498caf74feb9fd6577a7f4cfe92bc13d6e7ad95e29eb33d64af24fe39fc6579a84ed09d2bcd3f867f095e8a1434284af44fcf9f9e56d273ece7d26f9551e4479546ac4b191cb12522b8e8248aa774cee9124d3b5676a8938a437195c90d518ba036462a853d0a7124d4cae9958938a59308149644e6f9cd639ba8e5d1cb127138867108926a2c7458c49d4df98b4637e29c5c5ad271553f6a7e8926aa6b2454a9a55f5abea249ab0fd03d2c3d46d632591b4a6a719cc9a94ed79dae3b42aead5d5127149f63ba927ca2bf457c4955443920e510a9d2d03d27494b6696c892aa0ab13b482a5629860658a2b07c3a52c1d4a8695089269bab375449555ffabfe249a6f4cde921c94ac69588930aa8b440caa24fb3a9ca3eca814c93b12521a0c49c865727ba40a496b50d18ede4342814c86b0cae55a487490290b3e4f028f6d5a111c247b4a965325809a0eaca1d4f558f464a0aaecc931193650a4aec50a79d1e4dd2922c67b248950464549410ac932a74b248a9ea47324e4a23943d23763d827e6ccc7188e3f447ba909d2bce2f7c852924b25ea3f34ada8f6716c62df485095e917b6495c85192392bc64bac92c909b214e57946a891e923ce3d54af79325081a544cb22952aa64b323c6638c471fa23dd484e95e717be429492592f51f9a56d47b38b6316fa4284af48bdb24ae428c91c95e325d6324c654925b1272511ca1e8f6123764c9454e964989f24d62a01cf2d285256ce7ba909d2bce2f7c84b90a32472578c6488ca92bba2d8c5be90a12bd22f6c92f909b214e57946468ca519823f44852924b25d6496c6a895132c8a56ccab195b519422d24a018c88ac8f1fe42ba85b4aa43026c0f1509f8cfa49163388dd49d5b3d9c5b18b7d214257a45ed925f1eda3f2c7e98ead248a427c91e8f852862229c41094111e5d4cc69979330aa57324c6548c8f194a3304a9595df2a413c5e499804d07563c5ab22cd3f2a9a3502b21c58320c559062bf9062ac4724ecaa68e312c46414aaf8c3b91e6150463ce88e0a0ab1ddc82a55d39272196cae953c5ac5614ac3b89150a8e7080ca39922d10564f14076893323e650427efcfdf2be13e0e7c1893aac7f58ac30e85bea96319c4a58563d8c3e4f2aa7ec04d29f95296b1a94a4ac231a0cb08563b8ce23c8ab1cd1d11cc53c8649d886b1e4253428c9c173223a464ab1bc0ed01c216e2b1ac20301d2019c79e5633a082050a6ebc0671bad409e49d84f722a240ec813563182e606a47bd53ed90ce4fb29add3471e664d6c7b0562f82e6066291dd23b2bbd58b691c95e2a73302940a156259152229cb125331a6624e62a18d431124958ae29789bb0a6954d62a3863f2a6958a603693a6ac4f191c33c954f2a6958968a8931d1e655836795960ca29b45349135623a1de489aa86ca9d153e543427c8f2eab37507cacd55358d061afaa19c65b21bd3cfe248893ea65b2a7454f84ff2659500e5af9402a4b7496c79f9433197d3e463c08f90a15724e43c090aaa3cb3e149c8506fa0de24aaab0cf57208a329c65e8cb72ac24794af095ed2a6955e649585470c9655e2837c63d20dd5886495863720dd587e7bb9154ac3b200c9f0561b83ea440c796844f244d4cc62819330a503531ca0854af92721db4a5754bba7fe52ea7b7d0410272474486555498bce177449c865522061a2434a81e92a9243bc4298f6f104248ac81292811e65586610195ff228e444c20690089fbb2f3c5c393bd1eea4274af38bdf212e428c91c95e315ca3cac97a8fcd2b6a3d9c0d88b5716c62df485095e917b6497c84d90a72bca324c6548fd1214a492c9278203124a03a402381b32bfe451c55a90e5010a043cae88b5f16f23f74af88bd723d2479c7aa95ef191e32946608f3f2ac63284644942922e23a3c0609154a4cb) (q (ReplayFast.packedGroup 6 0x55cca7291cd27e206f403e92d71f6e445c3419223124a4f4c1d2935f2c7a4b329e9c93b12721df410194bd27a624cc22890a9053e48aa9f8d059040618f42a390c92ae6539449c877d21be549449993f1074a4d7c9669535046e3afc35f9223124a548e25b952327953afea6b95b9096e24c4b078924aa6b24e496b911729ae4bb490b552592723a4c8f9952529394fc610190590c7a24e43be854721be4324ab994e5239a4fc4a9a8f8b118245ec40393ad1d7e0fba9f8c7a1277a2d5c82c917d1e564bd48c28ab51eda3f3c5a48b5f16f2080c31e89390efa151c86f90c92ae653948e68855181e24ec9f893d3046e413c877845111b6488c49290a9053e48aa8e6c0db239948ae842922b1e614f4e49c90212792406c966917b100e513c75fc29f12614fc649d8dab1b6e3fb48cd91d92a3a37645f38bcf16ae41648be95dd16fa57ac5ef909721463f845ed925f21363d6c49c877d0a8e3f4484c8f510c7a311c96b91172b8e2b9433f8681170e52f464995f91f1e331c92791dd17ae47ac8f48fd523ce498c9358c8f1eae32ac65390452b0e32cc6589351265e1bf48a892150a5955ce49c863d28a255cc8888e9312661e849af9041074a23848779020a193440c11792d69bb3376433890590c7a06bc80a4dd9a0b2376489b89390c7a151c3be90c89bb341646ec893303de01341d593f10bbe5094a2a814701d60a6ca0c53f1927218f42a3877d21913a4e40395ab126137666ec81ef02d624e482c863d0a8e1df486f8e9328a23e24a7288550b5e201c9af96351e7a06cc0d08931074a036c74c829f27e13a4e49d821f20b218f42a389390efa437c74981ef034e3afc79e80eb01b60cac82e4dd99272416431e85470efa43260d781b325ae188c312852d20b612dca7296351249416649481b520b1512e39b9462a0b341644e1893928963dfc0328067242e4c22a25d0591252512c8648dd8abe34f3c49e83c12be143262ef867121922494101940d1272270c89b85470efa4f4c79e80eb01b652f4499942f115650fc87d542f927650bc95f54bd853655226ecd44b20b224a4749c5df035e05ac101940d1272270c89b85470efa3a4cb1a8f3d0366249407580db096e4c2474c84ed1bb240eca7e87c912660a9481690a9297a4fc49779103043e4dfc8cc92d89bb3036c075816b1276087c6ec9085084a4b7c194830f064245648d68e209d2724e43be89c3226e53947ec95cd2ae6444449885af0b561ff4ad5893326be41041cf83a511c243bc74992052b42229c9958f4328ee0a7c798955f07de39b41978ec69d2724ec10f9020a8974164a2585df125219c48648925207a080c4e1913727a63cf474980c321f53a4e06d80eb12721df4aa2820312524afc49983392a914afe49d908521524afca4090ef073e400c2128f30a57f42a48239087a08252029e9c9390efa270c89b94e51fb257349e9829f1261512e494816b207a24e482c85df0406270c89b81b30efa3afcb1a8f3d124a03ac06d84b726123a64276944b20760ce4a5e9549126642a49f892ef2a8a440c10f8f7d233323048955549809a0eacadb53f1a07603b449289390efa177c89b87a121521f249f892ef1efa55240939198aa9340ec49284b712721df4aa481e921de44aa977c3ef22b20de4afd54bdaae644e48bd94bca7e342146ec922b86f20fbaa25c0db01d624a40b5893b043e3764212832b20b93afe49c81b30efa40f42ef8203138644dca72818f1fb25734ab9911120b6509481f85af12664c2429687a11dd63afca258047124a472419c94bd9f465682a25c203126248cc8a394550286043c82083a52b423cc48e48337018202f419c944b12493afe0b582031276087c75f9455028641041d294bd11c1416649490591efe019403389250caa12dc98481b5127157b68049146a0b324a40da9058a6f3049487151e3a206471a82cd0591266080c8f194fca0b3416449494e52c6a24941018f3d01b603ac49c88550cae06cc0d785470efa436c25b8fb7215245ec4438e9911824de481d829f24de3df4af653799276421414f926ea0b3478c82c820329f9416649481b31272478c101940d1266416432b877d20b63c342a3892926f203b40748925096e54fc29685bf1dd606bc8e492d722063aa4760922aa0b319c4a00906120b242e29bcc20312523cf455a89390cae55cc8bd877d20b6151c66389332b9a326c49891e3281a36ac5f48b571b2a36dc7f68bcf1fa2303c0b58f2b277a426497a81af188e4b5c88b924b15ca440c5c392332ba24cd47ba8f6716be2f7c5be8b79212e42847c790a317b62f5cb16925f23d24bac84d91e72b8e527c6498c8f1952329492d8cc124764de49f888f911e223d44738ddf1b1a1f2447091d9269e1c347d18f611966056c0b28cbb24ce49849778d591f8e581c65b8ca1191245c49b79429010a421cb0c53799252080c0d78939222e195c2a392d722061df482d8f0d2ae64444a069379228e3c9487181e106423ff29bcc203035e4b5c49989391eee011c49284b720aa54fc74c852d26f23bac2af849b1e5e4094a6186ff257d478e49481b3207a24e432b820312521df48f183ab23e63a642968e9329ca215479e80ed01d6436c06d911522f6221c498944905324e941fa88c1210a3df4991893a9d270eac02689390efa40f432b82031252) (ReplayFast.packedGroup 6 0x323c7ab9045192632ac652958b1e620e7c72a558ba86a583c4998cc7124a561c25b932f23924f1272ac387210a0a7c1fa52e7a62255cc49c81ef226e262c8e6877b12620e1c956829f289d52068429480a6234c44973548183de3cc480495fb1e9e0e7c8c3814922b252041f98925054a24c48bd84bb245e3954b1b55738efa4164ab986832b1618f433c85df0a8e1afaac5d0592ae61a0ca21886b1bb218f40f7854721be562c89b81bf087a06d40e292dd210e56c449280e91ee250940cc904112664fec8c987a111c2215481355b1896e14ac29684ed204d562e82c863d0a8e55cc3418dd9037e4b5aab9cdd920b218f40f7893b2ae644dc2ef854721be562c49987a1210e06fc21e843725ba47348689565126256c48ce831920b9421e89b85df2b1624cc0f7843d0886473486895b12152421449283ef0672488aac5c1ef009a0eaca2d958b284955ce2a395730cf2376482c863d03de437c8439325114a406c0e2952321b624940239147219206fc21e92d7033218840ec930f204224c41d29312a64b41646ec9573210e18f486f8679127645ec3f988071262432421e81c5086e43444c3932501d64c4c9d58925126612dcb2087a10a5a4094a6190552c124542843c63d21be19e40f794e51122071486d8199037e4b5ca638925008e451c0eb95fea98f12dca6393caaae737642a381bf1bb937666ec893920b255cc84395cd22721df445591370ce219ec49c863d27da3e24749938b126617e4a619046ab9b151c49c877d2ae619c482c863d2ab624e4ae6885329ca24ec84385df226e437c7918931100e4b3480d8e472b63177c89b82032b61391e82c863d21be24ec101820f239a391a791c2031e464ffc3d089331e2e509414c8e612a913c8e49c829f291e41041cf83a51e4648ac7a195831e65523e1f6948b0702506406d948ea1a3080c8e693d2ab9b4164ab99087226e19c431e89390efa24e4ae690e10f423a4c49950878ce2416433d863d0a8e1afaab9c5471bb24164ab989390c7a421c341913929ca43443be893910aa214c43593ed1f12167cb1293eaa1a324e42ef91370c7a1df410189391f12437c40391cd27a624c289cc683127221ac89b863d2ad243a43b787650b3e1ff49e0913921a2419c81d95a10d4e40a488f55cd9272235c870904126bd421eab99059210e5732723c6a71276421482e91c721de391c82083ab208e24ca723d13706520fc2843c9390efa539449d85df226e080c49c863d21be47349e98931100e4b3484390852b6303ac1d294251ee224cc8548924a10f406c89b85df1276080ca72863d21be47349e98931210e41041d589330f4242a439b87c9124a48bc18c80e92bfe4b7c0e88198a10f177c89b8f7107e22494854829b12654f4e9e9839f074a0a7c91553d384065204a2b8381053e0fb2a2bc3bd28ae402aae6cc0f1bb22f9c5e795730bbe2e1c9de8b5720b245f479592f515ca4cd45a48b5f16f23e3c5eb91e923ce24e43be8c0f1bb22f9c5e78b5720b245f4aee93bd16fa57ac5ef9097214655cc2ef8b8721422f6c92f909b1eb63d6464995cd193632a4498863d27ea3f4484c8f51249e24ec6d58db71fda466c8ec951d226e080c49c90e10ffa3a4c4998cc70f424d7c14f93d320820e7c1d2922b078e235c8438f4301b6515435382251e6648cc0228c4722e2532ca4f8c8d19123294ad85573a0b218f4ab981611c8e1a0c2a392d69c8f151c72353f1840603a4023942da85a451a723c93b1b5636dc7f6919b23b2547482c89392ae605846ec8ddd0cf2391c429885511a223343be94e5170e18f40b092d722061a0433f8ae5188e261c5f3893922fa4fc41ed83b520fa39240759309259a188430f904b2796249405f8dd6a613080c07594e5211639246078be7179e2d5c8be95dd277a2df4af58bdf212e428cb168f2b25ea2b9499a8b4916be2de47f08bdb24be426cae38c93170e3e3c5eb91e923ce527c7e890991ea2493c40387f31262326cb0793ab048a24944998cc70da24c24032819902e2323c6528c931956590403e8f332996561c6508c892852429a984c9330d0219fc31e917d2096590425b91510c3a3ccc98485bf0dfe57f29f8c20312724fc4966861f29ba16f49e580ed124a011c033914703b206629f8d17b100e4fc41fa507d840642141de80db02de04448e695ed013607aa723c9390efa573449890590c7a4fd4ab981611272377433c92d722061a0433f893b1b5636dc7f6919b23b25474623898702ca056c6ec8be720b6438480d88730c4245ec3fe93251c8e4ffc3d08933047e3c5a723d17d0c7a2b9449d8679170e391c72480eb20960194101923312620a7c1fa83c520fa24946ed804d047e57d49e682df2189376e499863d2c8212dca618f330a6e238445791c8a0fb24c40238031049257d483e8ddb0041412e54f93bd1e56303c2968531096e412c8035325a2f624ec1019059204243bc99287a11266013414c83f5275a0ef406d95eca64b45ec10188e1053e0fd475c93ad077a208406d9325126540a6341893910d618f49fa902923da0f24462914aa23f410488f5087927624e431e95cd27ea438482d89311d26406c49990212c7a43bc842908711c154d61cf922aac7b3d0c9e494c32aa54f4e8bd880707de4fc614f8930aae7416431e89390efa151c86f82032192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c6a940c1ef239a504cb1f8f4f1e6203ac0cc817107c6375ca03d08b124a0914a0391c89bcf45ec82c8803100a24c449c898b1fce17a432e854722ea4b5c341893b2b3a07140f78de723e747cc02696292502444c0769299281606626f3cc0f20b219747f39175188e17a4a8e8b870a8e4b5c33f8681100624e40e28683127606d45f38db71b5a3fb48cd91d922f62014498898b2b3a53bc6f3947d19362f3c5ab917d2bba1fe43f793bd16fa57ac5ef9097214658b48508bdb24be426cae38c9319523cac97a8ae5266a2d245af9185156a3db4afc92431f1e2f5c8ee91eb24da479c7ea9263191e3294660926b1eae411465e8feb1fa2426492592eb219207bc4998cc70e7e528c93387c9212602f41958cb72b0e4984b038fc71ab2477c6aa8fdb1c323d4c9f38c8118fe3b2c77182611dca23847c093bf0a5a3b742808fb31f624c044324f81896e48547c08e8d1d2244ba772d0ef1dee4ae47728e091f8953be2a3947d100a326c5e78b5722fa57749de8b7d2bd62f7c84b90a32c5a42845ed925f2136571c6498ca91e564bd4572933516922d7c8c28ab51eda57e49218f8f17ae47748f5926d23ce3f549318c8f194a33049358f57208a32f47f58fd12132492c97585e903de50744998cc70e7e528c93387c9212632dcac392612c0e3f1c6ac91df1aaa3f6c70c93e729de590477291330dfe50aaa77c92529de3a3caaf559dab3a24e27f3c92b20b206fc49c877d22ea518449d820f03de3f9c06191a69fcf058449552df86324b7a83ad42b20e955c649c865b2ae1572e10695caa5cf1054798900922264b9aa05c1712815416682c8fe7036224a27f3cfe720b2559449c86470efa06ec495854721bd55960e190589fcf41647f381b11251559eab38f9a9fcf41640f78fe71272559432e81b1037625f40e0892b0a8e1df482e95c112661e84813893b2ae6539489d91d721a224c439b919d06324f4c842960b245e406c19c8ec525994f4e1c193d2a45f24ec842960b20364b348bd83ef07e60cc4820922f1cc555ce49d9059127207043be81bb125625f432e91111e1a4b2c8bd93d32ae54f464c881e2a7a7570449987a10efa151c0f78e49074a4f4c1f693d1028624c415289251eee467482a86c509724b0c2968ef522a155ce0f7905912fa45ec81f95731276473c194960aaae74164ae089330f4206ec49585470cba07bcb1e85b32191409eae089330f4224e43be854703de55a4341886b29ca21548eb94e723261ea4813919d21a224c282ed1171271582e49d90852c164172ab2c15f20b13f9e0e19058aa3b547449552e788a2079282cd05912564b9c0d78928a5cf4b9c49c90590efa3f9c49581ef037a06bcab281610186469ab15d30f097e189ca9754cf81264b02ab2c9390efa196c107956512765184435945110aa409ca67852c9fcf4164495903d25ce07bc32e81bd035e4f740b091a6a8bf24e43f9945ea4bb3fa492e8d572492384eb038e131fcd4ed649c87fd10a64b2a9eec9291272083cab2893b27ba518443593ed288621548139625259e481c2d2903b276a58aa973d059037e24aa772c4b71dc9416682c863d25ce55cc2a390deaa3b19e42ef9060aae755cc49c81bf20b207142a3898b25ce18f40f7947d239a547489b85dd0bbe179cae18eab255a0cd41f683ef1de60e94499908512760b7419b94d49d5707bc8e695c30c7a151ca3e944f054a0a7c3e4893105360ce4198930f097e24cc283850109ee14ac755951b1276104ca4080eb074a06640a481d725413aae49992231e4a24947bb84ed23921b1496187011d55570e1bf95c2aa3b55cc49c81bf188e303c0da8be7179e2d5c82c917d2bba3cac97a81c5156a46147b68fcf16922d7c5bf95eb17be425c851962d1fa2426492593bd16f23f845ed925f2136571c649924f0c7a4b9c2a3898b1b5a07bc6db8fed25ae4184864867f0d061a0433c893b23362b945c391d92bf23e3ca8e91dd17ae47ac8f48fd523ce498c9358c8f1eae41146558ca7211210fc19a95c91266332402683ab2b0e0fd4658907d01d6422c0cc814505064482ae4c1ef059a5724a5183ab198e561a844cf57194e411449d81ef239a42249ef83ab1266331ca519586a7bf07bc8e689392b9224cc664804d23e6561c29693df281218749b085bf255a03b42098199287605c4834824d1e59422649d89391c2e387420a911b211157260f794a32b0e331c02691f30a5a18742df80ed033205140b881d72b91528e6598cb126a24cbc37e92150a563a64a518f4509da444c49280472bfd570e1c395c2a9ab24c48ce832f29a951f63cd87a10f3e24cc8a891f30a59535649884bf1e4a557c7bb892529aa16aca3e55c3926207bc8bd837726c240241cf95c3230e24cca258924a5cf55cc82c92e7262224e431e8f7f00ce01b40328063124a12dc2a395890ee24f1429a89311e920e1c796958b1cab262c956558ba036105449d8683204d4b9e6078bcf1fa22d5c82c917d2bba4ef45be95eb17be429498895731b5a24e431e8f2b25ea07bc6db8fed25ce06fc0da81c51316311c5f38ab5239a492c84b854720c246143bd876721464b5c33c8f6d1262326cb16868315ca2e1c7e795f91f960e1c975893b233642845b0924323ba4ab420991d917b63e3c8f5951d24be2f5c9368fd52136479c931926b2b8e) (ReplayFast.packedGroup 6 0x151c49581bf0a8e24ac81e865b0efa41641038161234e53240d793dca59306bc495557b925650e40d7957aaae324ec9189059040e112c17f8464a7434e844955523a1b63cf40de81bf1252548c9665231a0b20ea43be865b20b24894918913726bd48c682c83a92462030c82c83fb29ca55c43be865b244a101c96494512462405c103892b207a4b5c881911d1fb244444018339017a0cdc06083f508ba4f3a7cbce6f1e614f3e9e481e9279e39f2964d05907521df432d9059244a4b2489b935ea59348c40619231207a196ca72905907f64444203892b25ae405c88192c8a46348c4495905907f65394ab889310efa196c7cb9224a46341641fd94e52ae224c43be865b244a200c7ec9231226e0ea48cb5231a0b21df49188fe71252196c912904f0a8e52c4ae5816b08ba3762882c1352195376682c83a90cb61df486f820703d24d7c09090caa96348c432d94b0a463196c3be9059244a48c489b83a926bd48c682c854707f65394ab889310cb644443be9225080e3e5c96b93a122064b22827c2ff20b1519e49494671e6550560dd892b0a8e5054827864720b2081c1d482ff08ca112c8fd893b25ba21ac46a81c3246150560dd9059040e413c3239415080e1df491294e507f64444a28893b1bb2441422584091256533496e89c925ad533649d91031c5253b488d510592760384964815f07524414107900b25ae213ca664dd98a8e06ec4955415a82a413c33d867103763762827c1b11251384e6a98e131f8d55c640395709fcf53941fd9568a0b341640dd8fe7209e19c482c865d036240544944f058bbe3772822cf57208937662a3865925b9574e31f955aa78b151c31f93c4a09f41640dd892aa0b341648278fe70ce2574c6ec85e920c1574e0fc90591272413c32b8fe70ce2151c3be90df1bb2574c2f4880329ca1afc86d867b1e09413e49580c31256413c0d78928a09f413c9ff892b03f21e844999143124a1e7c3cd9059127219140de877d22a212dc0268f5ea09f24ac82781af125151e6a3c893aa09f416449c892b209e06bc0fc8161234e5004435820f127550067f3892b20b224e4a008855041e45ca82cd059036a24a2a53d2f51f922b345658095294d416682c863d1fce19c40df9014a0b306fc4954fe78cba3f9c82c81b1125141667f390590efa070c49c5059a0b24b7c2f48fe7037624aa96fd2df29ca52448fe8fe703de06ec0e1897d038224aca9d92d70cf252b44928067008e38fc8eb54ada59a1884a5694d6a5bf47f47f381c3259551869bb8924a3e7076480154919fce151ca0a51fd9fce416440181c312713f9e82c81ef0cba3f9c49481b5035e24e449588030efa151c2f4957121be436c8fe4de7875608fc07583812115555e876955711c13f9e82c8fe70bd219742a390c91bce52448f989390efa5184966901b25be24cca4e861f25ae06f411a9524a5bf24ec3be85470bd21cfc3d088510f920f2496f51f38a8e17a432e81bf038a262ca8e92d723e63dfc0339217242547ce341893b0bd2436ca48854703de47340cc91f326221df43bd876712625754a77804d20d650d479854ef92661cfc3d092c5124a12dca779212a58b011cb0795eca9df16dc2c58933261a53bc90851f38bd2436c2a381ef298e24940238e3f9c7e57fa6f3cfe720b217a432e8547219207bc8bd917510062014a9d951d25ae24e44988683036a07144c5893b2b3a45348e68de723e64c44aea92c5009a50d4a2d8f30a58b07bc8bd880326224ab480d92c50d0624ec40289312baa1d9c3b89473239a56742f489330f42502ca0980ed0b3606640b881732aba3d247968977253a091473b900b1e62402404c8e7503c9504e499873f282658fc7a78f312c1e53bc492540b92661e8439f81ef22f6200c98892ad20364b143b39473100a24c4341893b2b3a17a4911940b124a504cb1f94efa3921bfc89951f39fce41642f4865d0a8e43248ba92d70d0624ec8bd8803100a24c449c898b2b3a45340e281ef23e6303c82c865d1fce45d462385e92a3a2e1c2a392d70cfe1a044018939038a1a0c49d81b517ce36dc6d68fed233647648bd88051262262cace90c9229a379ca3994ef28fa326c5e78b5722fa57743fc87ef277a2df4af58bdf212e428cb1690a117b6497c84d95c7192632a479592f515ca4cd45a48b5f230a2ad47b695f924863e3c5eb91dd23d649b48f38fd524c6323c6528cc124d63d5c8228cbd1fd63f4484c924b25d607bc4998cc70e7e528c93387c921260cac65b958724c2581c7e38d5923be35547ed8e191ea64f9c6408ecb1dc63e0429685011f621b6c97f92fd0f761ee47698ef71f6623828a6c1ef00da018c0c0914c9bcf4164425905922ea54740f788031272262c8e681b51fce19742f481c5100a151c96b8683127624c48bd90c91bce4c4495695d5250250d4b1492e6a50307bc8bd880326224ab480d92c50d0624ec40289312baa1d9c3b891cd2b3a17a4940940701da166c0cc817102e655747a48f2d12ee4a741238245124a3cc4b208f4f2855501e8e694132c7e3d3c79880eb03320f8cb078171280d4a06499873f03de45ec4019311255a406c9628805126257543b3959d28164a02962c4b70b4a147c49292c501d258baa05c9330ece4c440f780ed0b3606640b88173258a13dc7478e212abe4ecc7bb89250da2)) (q (ReplayFast.packedGroup 6 0xa7c498878128e25174a72885310aa58948eb905302e6464c88c91511dea442449290dd008e488c8209638a21324cc8a8879d12621b1488492c320824f52aaac15f2aaa554c9ec892521ba0e941cf90b5239d4f66aa9865d123625f40e181b11252057ca1289332aaa42049ec905523065394a4789310f023e2c8bd913b07da0fbc1d29084a3074164a3892052822460c4985553aaaa4f644be81b11252070c48d865d20b2554c85589251262011c887951527a237cca728198aaab06c449493d910d61a0c4be815f284a24cc0e181bb12361974152829f12621e04a3890ab28ba3e2ca72885310aa45ec8eb962502e6464c88c91510f3a555446d9223124a442649991510f3a24c425c86c5252a44cc94191091d9213344828ec3226955568208821297e2334a6181431e12546c75a8f772aa94f660af93d9236e249486e83a5073e3fc485a91ce9fe346dc49280470cba246c4be81c327b24f44a728dd6a7a34164866893121c637a488751b7a7b225f40af942512664154aa991b727a1523e8eb815f20b20e34887948f207e05d47f853d192fa057c89d810d207e0fb47f8c3a5239d4dce82a8929123619c433d90cf26e546de32e891b038606c449494e5236e060c4be815f284a24cc84090591fe20e3488790fd232e0fbc1d283bd27a146de3b691b6a7a346b4045900927a13fc6a7281c312361974a7c8930aaa725f40af94251266415432e891b038606c4494908120b24c64aa9910f03323d04a728ff121fa3cbc8d6879d011650b44c888e103c63bec09591452746213423d90e125d20cf2840c15f208220ac7d1908123020e341c18e731e6224c47a1878128ba530a9ecc97d02be070c48d865d053e24c43c093d9124a4374023904107a60e947c994e523ae488c73b80472abe438c17a82fb063e47446f890ef2c223cb27c9d05b20363e4c86553d992fa057ca128f8912654dce8a8937309ca46aaa22cbcf170e3f2499a8fd32bde2f7c7e8909724aa492c64c893120b2424c6a88c0f1e564ef48518f6d16fa58b47e590a125d62d7c5ed8b7924be3e3c84d8bd72b8e47a4acc91e72722527ca2293d8a0c3443c4985553a0b253f44998171221e4c628d5c781235546b68d694ed27fe554a819c85320654e863ce94da9f6b24c43c08f8aa527436c89b84b72c6e03ac06d936712765164a5e948b24de24c41cf93610f021b147989369259a14b4949946328de399c3138e870e624aec980cfaf260222029b3c127023e5062741cf7f124a12dc8f880650cb224c43c08f91100e445485e852f0a861514a3185dd09963a0c9b34e2b896e24cc82a806500c63dfc32c891b20b224ec8ab910f2a160cfc19e89311d1e4ba47158f91100e3d1c297854528c64b34a3793690e623a247d7930511063ed431391350bba4f2aa5ed535291d3a4e45494e6a63f416498f55239e32530a81dc29b2a91582e88d960a9dbb440c9694f89854a0a7c9a794630f0224c27b2d11d1ec95146061903d25ae44740b88e80a69703b407080e926962492914c3792bd951d648d86712bee4ee449d947520493d8e7d28feea9933a6c98d4f93a7fe0c7c47090ef256d43f682c86712bee55f449d88b52307460c8874fa59cba3e9487e8f92a15343a490f943710ce42a2964d059263d42a6a6188a711c1570ea0894e6a50f4a640eb81449de324ac32c86791de1413e5be95eaa82b2d247b353e38ffe16d2a22d4cb288949768cf925c9dff24a477f93e2a0b3416448c891f127206fc4955059a0b2081ca0a8939037e24ac82791370bbe0ea4943837f06ee0e1c805893101b61decae15287a82a24e40e281bf1256413c2ef90591dda0ea47b88925096e44dc0da892907f6081c1f6928708ca43bc8fd844b12760cd4956901b20a61ea43d590a8a50f0bfc82c50a9a3924f12827d059040e505449c81bf1256197482781b512524b5c8fd83fb07520bfc2325231897e2014a0d53dd8cde46246ea504fa82a413c49c5415a82a4f7491885df287148c69ee943920b2081ca0a913707524bb449293dd0efa17a49188933290642a2918d05907524f74a0a91370efa196c103904f21be48c48e695c30bd24a1a9eed3dd2592505489b865b0efa416410385df125653247b18929245251447c485af0a563a6476e903b0186230c90391a6a453505489b85df20b224ac103893b041e030c8d353dd8cb61df496490df282a44dc9189059040e0ea48e692ed124a4f7449d9229126642a49af829f1f1624a479e8f6301d617a4a915229a7ba24eca0a913720b2081c9148e9301d624ac2f494bca7bb416410383a92462112c17f8464a593505489b865b0efa4164103903d0a8e469c49592c929924f72827c5472871548e89282ff08c93a4ea0a91370cb61df47498f89035e24a27f3c83310463ccaa0ad05907525052ab8d1711911584621192b6a82b5054b08816126bd50563be94150cb648c4ab896111fce52cc4929635125206fc7c44fe7ac22505432d877d1fce437c9189059040e0584976892526be548ab08d4150cb61df47f390df2ae248c482c820712564b5c8819611223a1a0c0cc892901da06d488a8931209e436c8e680e901d645ec40187fd124a505c25b852d0b7e4fe49d096151252418446a80c1232e44440ad8df725c1413e32d877d21be436c8bd880305fe465c0978f249fcf) (ReplayFast.packedGroup 6 0x3caca7281b3156a26240da84b7198e24cc5ab865d20b2354482d852f2a7e2b9480d8ea109f257445af8b791f1e2f5c8f491e7293e3f349f8955f25c20beca7596450d4a590c9ad4fcda9ca12dc4998fcd23e2532c2af932a9e87200c6ca87f322f624a40d78c4717d22f3c7e8909924962e1c9de8f7517be425c851962d25d63cac0d98ab5131206d482c8f89205a41545ab891b0cba2084a618fa31f0a44dcaee964316fa2b9485095d117b62d7c92f8b7921363e3cae38bd723d2479ca4f8f4325d2222c818833d05f63a3c8d4954d2206538c46290529e872b942af8f43277a3caca729205156a2fa481684b720aa2e1c82c8d51179e416c80d8ed926b23cbc7a4932f2a523d849ca840d1ee63cb4a9582cb27e23fec9704ed99db21394a3b852f27e213e497053b9abee41649dc910ea2c33fb4aaa94fd12664b444948f3d29ca57dc9de8c0f036a197448d92052446326c49881af188e36ac0d98ab517d241647c4902d096e41545ab8b871b6e2f3c8b0904921d2377c974886723b20cec9ff82f505f642a489b85e91b2a5064a0888e11e5e229c4728f851b1a3d847a09402a8334104a618fa302923d0c1c09418a5a3416449d92d127522494074804728ba24c440391491316542c0b88198a8bb249402380e920b2443c6f495fea29324ec48d865d0f0253e4966914729ca406c0cc817103ae073c0ec80b322923ff29d4d3a925a224eca7e89330cba12dc816945d269603ac06d908524de45648bd963720563d3c7988e6521c6432c17d808b2c155176968893b20b251744c5950b02e20662a2ed2d112764164a2e88071262443c77394e502e20662773c93b25a24164a2e88071262443c7738be72be605c40cc55f39fda5554a7e893320aa24ec9689059100e24c48878f411e564bd46d58db7100651e464d87f322f62f3c5c38b57275245f4aee95ef17be3f4484b9255230a424c663891b1aa2060caf9876d206243f479793ff181e4cbc9de808b21462df49728f5121422ad45ed8f6d24be3f3c84d8b491eb62d7c9758b791f1e2f5c8f491e71eb254a4a4f8c47046a08bc9af83ef2c7a46b61d29084abe73fb40c1955529fa24cc82a893b25a241644038931221e3d0479592f51b5636dc401947919362f3c5c38b57275245f4aee95ef17be3f4484b9255230a424c663891b0cba354482d887321fa3cbc607932f277a022c8518b7d1ea242845ed925f21363d6c97592e5156a3db45728fcf1f9657e45af95f3188e08bc85c91aca5cb386c03d808100fe4b94a7880171f495176aaa94fd12664ea4968893b1236197482c945d1262443c7a092cb29ca05c40cc52cba05a12dc82a93f5259648443b688211e5e1e74b04545d9b563b9caaa94fd126640b425b93a925a224ec6638b571236197482c878129f25174a72921103324aec0b8910ea5773fb40b988210f02466c6db91d917ce40b48c2893b0cba4c649bb947925762ad49b994f515ca311ca2252bba0b205c4ab54ee7a9fa24cc82a92d11276246c32e9059036a488c79e893129ca443c8b0917b10063b9c32e891b29fa24cc49d92d1036a41548b0880322f6416488793a920b64ee443990fca7534b4449d891b20b224a49d4892501d2011c9118931221e37a487153a9925206d4968893b29fa24cc48d865d096e4ea49a5818f01d6036c842926f22b245ec86d9637226e52f4adb8931073e1e043628f3126ee4da4a3792bb2396399c3988e8b26014ea6a7e893320aa24a40da92d11276246c32e905924463cf449894e5221e45848bd880327523b9e3b690fd27714ea67f68929036a36ac6db95550cba246ca7e893312764b4482a922312623cf4a729161100651e48bd81af188e2f3c5c38b5703662ad482c910f1c36529c70f8f731e563db47e78fd32bde2f7c7e88be9212e49549258c9b205a424c663905b15ca3f2c5af8b7f21422f6c92f92512c5a4bac9dc93a9008e022caff53b9843e022c8a991ad21c604847d153a98fe6246c82c8d51179e19c487e93a927723b9c5bc8f85204a32047c7941f19222f5c83291e1195247a4934925b24a63d64a445161a0b2443c70f8e1b1e82458487490e11dc24ba487e8f2f067a476c3ce821f011643bc237915311c2410441590e302420fc2968d55529fa24cc48d82a5269e0a8c14f8f89126224943c084bf01d2011c94791470d8e4b4494b8f9f1c0a01fc01b92f9039a4c2c4c58437033255bc97683d3039e47ca985d223228e1974a7c92cd2616539480d822f251a06640ec91c6a44719740da8f3d29ca53e29f0c86b0d06246c87488552a9a3c84a6893e11efa44dc2f492eeac2f539442a81992a9a585a884d13329764ad2a5ed1370bd252f277ac2fd009a02caa38c9290cf658eca33556f87ba075c0ec81cf2ade02caaaac91b0cba25f40d881c31252555449d815f284a24cca3890811dea2494023910929ca21548eb92231d2647448655109aaaa24ec0d88929038655a43bb91089deb197448d897d038606c4494815f284a24ccaaa9471210224ec435868320b2415488494e523ae05cc8c98e93223213dc8a890d720a64cdc3ce8ef51d863b3c0b8833f067a44cc74782cb12621cec89a51098cba246c4be81c3036224a40af942512665554a389081127621ac341941121d245442d392cea8e3057ca128929127621ac341891b054a))) (q (q (ReplayFast.packedGroup 6 0x470e023955f074a24cc41a90572a1253941ee8199029a075caff50ad9236416417e829b2ad60cec0b890ad23854b4648d905929fa24cc9689161269603a407580db124a3e2482a9555036a110c22291c5125249bc19e82fb0d0651647be954d29a15556aaa94fd126645840748925205a41549a58f8901b603ac968865d27f224a434193e122f61fcc937962527594f860748925096e4d2c06d80eb1236416486d96371f1644dc9f053f99fda36ac8b080eb2aaa53f449980e9124a40b49de80db269641647c4936720aa4e546ca817f25a22d5c5c38db7179e06cc0d7943d156a311c9fc917b100e49bc4988c9b28b23df46ef91d91ec257dc60796492a962fa4ad9936f28523cc48899426aa970684aa593acac93416417d82d3067559165e78f7517be3f44aee8b7d21422f6c92b92552496303c851962d25d641646a895132c8a4e428ddcc8f24b6311c7ba8bdf2bba2df48508bdb24ae428cb168933124a40b425b9055198e48148dd964926d957deafb8887218d4fe6aaa94fd126645840748925205a12dc82c934b1f12036c07592d11236197486d9637226e4fe47c593e1a0561e0497490311e9e24c419e82fb24564f829fccfed2aaa53f4499916101d2249481680eb096e1974b1b93f921b644dc0d78c4703662ad4a1e8dab277a036c9a590591f124d9c82a93951b2a063c9688cc716ae2e1c48d8db7179e2fa4ac89377297a377c8ec8f612882326c89592e9111240c419e82f505f655349c68c0f25de500c7be8edd22a54e36455867d20a544ae0d78c47179e2e1c07580e9124a40b49de8f7517be50f4aee8b7d21422f6c92b925f24a258b47e892552496510464d92eb2696365406d93951ec241647c4818f0cba436ca5e85dd0bce44dc25b9637123652bc0d98ab520aa03b46a893ed15ca44ac6078f2b21365744ae38b5f16f23e3c5eb91e923ce527c9b68d4126b2591474b8f4109ca0bec169938d1c4144ae06d934b01d603a44928f8926ce40b425b80ed123619c4455867d21f63dbc2a1814707e2448c7bb8f7d1e9e44ac79994770b023ac475a94d90f5e3be479b5441a696365406d80eb272a3d8482c80e9124a3e240c7865d21b652f40d78c47179e2e1c81693bd1eea2f7ca1e95dd16fa42845ed925724be4944b169137123652bc7e89255249606cc55a84b720aa03b46a8878128824fb46488ae5249e42cc6078f2b21365744ae38b5f16f23e3c5eb91e923ce527c9b68d4126b23a5c7a084e526ae38829b6d52926b64cbca3b50b381b603ac9b380e9124a03b482c8671115619f47b790b3028e4db42729356a6ef458432e90db0bba179c89b80e9124a12dcb1b891b25a252bc06d934b01d653f44998f8926ce40b407689310f024fb49bb946f0e623a2c9068139073e438c8658f3105f64f0c2ca8597260a3ebc1369112a78704e486593ff21c63a2c3988781124a03b4a3b8eb511524f0c265870f127e1ec4a67520d828e448c7bb8f4f241a4f0aac8cfed22c2197486d81af188e06cc55a955501d653f449980e9124a40b46d5905520b24d2c7c480db1b2a063c9688b57170e246c6db8d51179e57dca7c90491262326c81894bd05ea0bec6ef8f732c8a47645729590a2c3458449292291316375aae1c91b0eee224cae15229a2c2249402392d11236197491489290d06451c7da945d22f6201c40187f30ffa24c4a8a8e052c46539442a960f2c4a4eb41fa898707dd588e49486832ad21ddcb129622a8bb416448d8fb510d61a0c7c590e90f024ba4818885312620cf417d945d2c2d3ed69a7829f1f6948a68b08925008e246c9118931053e48a48bd90e31bd224c482c90e31c4244fca5a833ca453246c9118931053e4b4479e94e522c22494023865d209248a46f495fea4534164974833d067624c40238e8f1c623b1c7299228a2c34b44a7e89331236197482c9055205a3e248b0868310d658ec4c581b5088a066419d833d02e63a4c9ff82fb2a9a3bfc7bd905310421204239911b28e253b2b1dd2d122c221ac341905929fa24cc7c4902d20aa1974b1d917b100e200c3f9893127725894b1194e5033205cc7bd8171221e435c42291c12071588e435868312364164ab492e920620cf49ff82fb2a9a48dc4709053079241041fa53b9ac76200c403893122f64b448b0886b0d064164a7e89331f12415448d819b03423cf4a7295692bee4ee49749031067a0becb118f62ac774b448b0886b0d064164a7e89331f1240b448d865d1f1643a497494e506760cf40cc8f3d27fe0becb0b81731ef6446c2408473104258eca7651619fda4164aaa94fd12663e24816905525a2331c5ab8b87123619746db8d51179e3f444948be9036606d40d792231e7a2ad46d58c471262326ca7292052bee303c79593bd21324bd47ba924b17be425c851962d25d645848bd88031b2a4ee46ef91d91e863d0470d8e1f01164d647978f73265e3db457295ff1f9e011c7564f439fda24a40da8dab1b6e377c8ec88031b2a1fcc8bd893329ca57dc79592f5277a303c32e891b240a326c49881af188e06cc55a8be920b23e248169055198e2d5c5c38bcf1e865044a8691c91e5e3db47e78fd316fa42845ed925f2136571c7e692e920620cf417d8e8f1c623d8e7638f629f9b24a40d78c4717d22f3c7e8909924962e1c9de8f7517be425c851962d25d6) (ReplayFast.packedGroup 6 0x575e3c084bf2bad529ea7290e8ab73197491195b912514a5e49280472bfe4a5c89f92d52b5f050c0a58e592b5d589e492921fa0aa45448e48534a3ab214c460937f23a9515e1eb9456a2bf0e7c805518d861e0c241c683a5231a4e8c087847b08de24f4a76802f1e5a091486254c5a98a019c8af8924a98b4b4482c934f064e0a9406080bd12ee457c49280e9008e0a6c14f829522da451c4998931021e12fca628de2aba719c4ae952d19236197482c92d100c6019c492921f2a9e3bc47c889291262457c887893b0bbe589a90fd2d100ce24944b580631efe246c32e9059243e529c25b900f0d0621ac98f893320aa40b49c6852f09ee454445493631e924b348fa88071262443c74b9052a6c74164222950b26c60cf29c6c86b0d060604031891b0cba41643c092e9206224c419e809d1d1e443c1888f21271a414c81590ef1152079c8a881a1259d403e9688067124a529c0c680630cba416449d950b22ae443c807833f126224cc0528807263238ac0af810d02860fbc1d283bd2bd9529e968806722be249290fcfed170e4b44033892512d62ad40c0806300da36dc82c8bcf12522fa40d881b5035e2d5c6d58c4722be4c7c4998cc720aa40b490f917b100e200c3f9893119363654887893b1bbe4764a5391370b3e4d7c1f78b41074a4dfca2393bd2bee3d8460794032b660bd4048936f2682526680481e2a94f019c492896b036212dc0d78c4716ae01b455a94a7170e416403193db1efe19746a88bcf1fa245fc6078ae51e564ef484c93352ba23dd49258fd316be2f7c5be8b79212e42847c790a317b62f5cb16925f23d24bac84d91e72b8e527c9ad855f2932418a90fcfed25a201b4494896b00ce249432e891b035e06c482c915f263e24cc82a9513205a331c62381b51b562d5c55a94a717d22e1c03193db031a3dfc6db8d51179e3f4471594af243e44dc2f48d951c5a377c8ec94772a7e1e0481889311936029404e8e8f15ca050c5659429266a0e947b695d11fa6511c9de943d16be57bc7b08b7d2bf22de45ef90a123ba3e3c84b8bdb23d62f5c92a925f24da3f54925925124a649a47dc962d2b8e527c6488c8d1952496caec553f9fda06d46d58db71bbe47640d885e91b2a17742f3891b0cba52bc492902d20aa41648af84b7035e311c5ab8ab5294e2e1c6a88bcf1fa254fc29793ed0d4a1a645729331266a3f4caf78bdf212e495492590cf181e3cac9de90a32ba22df4b168b5f21422de45ed8f8f24be2f5c84d91e92b8e479c649949f249e54a49ad8f611e06157c6c685b9241e47c2867d0591156433c8e888db1e5e0cfc74f8ea31d42553433691f11d5e3c42a3bc067124a12dc82c9041028602948188f8727da47d4a618f490abe51da716d13700c641648ab910f067e0cf449880a525d23e440a192cd0d4a410447491d0a43f3fb448d92d112d6019c4928929036219740d7905922be4c7c49981b51c5601b482a9513205a331c25b8c471b562d5c55a94a717d22e1c03193db03023dfc6db8d51179e3f448bf921f181e2b949a38f2b277a4264ae893351eea492c7b38b5f17be2df45bc909721423e3c8518bdb17ae58b492f91e92136479cae3949f1926323c9278cab24b638b46ef91d92c8a4cec78492e920620cf49ff809d1d1e553485495d911123d846ca90c3227a4b4c877906c9e133dd45ef9097214658b46498c8f195624947e890992496493c99d8c9b194a330491d8ab51eda12dc90f9347279649345ab90e12a7e14bc9f68f090a861514743935b29963654a9490c325e62144ab0873524d63f548f591dd2bf248f459f8f5d1f7a161c79f533b896e487c3c093ed26b63654861933aac8b4d1c4158821298636547c293ed1ec21e0464d96449c5b24a40d7865d12d606c40da8e2b22fe019c49284b7243e4f2c926891b20b2457c98f8933030206340318f7f22ae443c10f833f067a24c48a680a525d238b47c894f9235638bc8a392cd26d251bc2a185451e123a24970811911e6530c2c395969c574164033892522be12dc031891b1276455c887900f067a24cc71592e91d0640b441093692809457e7c491bf853624ca968c91b0cba4164968954f237e457c7788929222e177c4039495046a08bcb13893126be24ec887812d22a53bc60d79116a2bf4d3c8dfd2d10cba46fc2ef90daa37f46fc968915f2a9e19e448d865d20b23bc488b85df035e06fc11786bf12521a0c33d95b9127624c4887817129da0664a72937b27ea4f949cf4ef1a5a206ec2ef8ef0a37f4b448af954f1236197414f89310f024d9449291bf222e488c0dd81bf125258ac966515fa5a219e448d865d20b207140de81b3038224a42ef915f1e0a41ec8379103127642b47f3934f2ad604a48a94fe781da24ec88185df0cf2246c82c85bd273e15fc2c5861f10a63f9c79992cd25d25424ab5833b20fe53b2a84c0ed127619e448d829b22b624cc2e794592a1244a2856c91b037a4b4433c81b31252177c837893b20b242b49a788072ad624c40b895410332539482b50ad923606f49688679036624a42ef906f1276197483d915f220641648568933106a474cab5817129da4dec0cc51d3a5a2197448d81bd036624a42ef867920de24ec856915f22060a7c498865d0382474c4928933106a06f40d9892920de470caaf893b20ae5424a7291cd2109)) (q (ReplayFast.packedGroup 6 0x50946638c9b188e303c5e78b87277a3dd45ef8be9212e428cb16929716ae3cac97a8ae5266a3f4c5be90a117b62ad4ae88b5f16f23e3c5eb92592136571c6498ca923d2479ca4f8c8f194a330491d89330bba179c9198d95018202f46a88fdd1ec2393c6c68d8b079a0f2c47788e522e224f46448f35194232f493392611aae49c46a98fc72c0e32dc6589393266238ec79d8fa901264bec0f3845b1f59394ea729059043e394c1a2916d227e412494c81eb02564d7a729c47d08e60fbc1f893c91ca654d2996cfed1dc24a5c5ab8dab298a2e1c9688237188e416405f8ab5018202f481e891b1b6e35445e78fd1127651e48499293265a4614ae9917d1f92303caee8f2b277a48ccaf78b7d1eda2f7c8508fcf214a2f6c5a4924b24ae2d7c8518b792c5a3e3c5eb92592136571c649924f249a440c93c91eb23ba2b94afc5279979e49b48f3949f191e32ac7e0925b24d63f545f381a5244624c464d8ca51982558c6508c8922e2056c93c524d988e574c6078bcf170e45f4aee95ef17be4ef45be90a117b6495c851962d1fa2429492591851f923cac7b68fcf16922d7c5bc8f8f17ae496484d95c71926493c9199059212619746a892d7226e179c2ee8ae5284a57e44998cc723ba3f0c8f58be724da06940d0922323ce24c464d949f1952323c92d8ca51982558c6508c8922e249e60879278a52724ec32e80ed031e516407480eb24de24948bd9293249a24cc89b9548a65b3fb4494893b212636ac7708db728f24a5c5ab92d1046e311c05f8ab5207a246c9118fdd22064cb4aeccc9b17d22f3c7e88c0f2132492c5c393bd1eea2f7c84b90a32c5a4bac79592f512522624b0a89311e7a416405f8ab5018202f46a88ae52ba24cd45af8fd316f22df47c790a117ae2f6c8f4925f23ce426ca4f95c7191e324c6558ca524b63304aec9563194232249b791712c32043cb09532d9fda4b4481e8237017e2ad494b8b571b563b846db94791276424c7ee891b12523cf4a72865d0ce24e74a1289330cd255f27eec91b1252488c64d893117d22e1c623865d20b235445e78fd125ba4b5c33891370bce17746078ae5284a3cac9de9233213257444998cc725ea3dd47ee924b16be4cd45ef902d16f23f4c84b8f8f16fa428c5eb90a12c5a47a45ed92eb23ce497ca4f909b2b8e324ca948ca9196632c49a894cb0dfa4cb48f24ee19fda4a5c5ab8dab170e4b4411b8c4720b202fc55a80c1017a40f448d865d1b6e35445e78fd12696200c2f4901725ae303cadc8ae51e564ef4919893119364bd47ba933517be3f4c8528b7d249642845ed9257214658b49758ee10d064d2488e892917d20664ae8925f29ca2d7c84d90e921c22de4ae388e711e223e447a87771f1e324c6ef8d4117ae32a48ec91e923ce527c6478ca5198243b4a12922d1266331c4708851282248ec385950d19663db465d952924ce4bcc93095611aae49aca998fd51aa647ac7e391dd2c0e57e465b8b41167e328407f9570a1db416496889771006246c32e80bf269608dc81e85e925ae3b8488e819929ca43848b692e921d223c447386832b7224c480b923321924a5ca6280c1017a0fa40ad936b0132451c08c90ed124a3b1c71891912c3143b648d94e521da24a42f48803096e4fbcb2394532656238442892bd0e1624cc78b823f1c4e486c9c24ee19fda246c968903d20b202fc9a58803046e19742f492d72b72326c6239017181e2f3c7e88b87277a3dd45ef90a524964a5c5ab8ae51e564bd499a8fd316fa42845ed9257214658b49758931219236ac55a8db71aa224ec8cd909323b23b848c2917d0cfe1a047b68b492bf22d7c92191dd1f1e47ac5eb926d24b2494c8f395c7293e324c6478ca9194a496c6609415284a24cc663923b294e2f9c7ea939124d642446598cb126a2532c37e92150b6e187c942902aa94f3cf431294a6a82b416449d90932466303c06080bd12ee35445e7815b22e232246509563197a3faca0a8be71faa49ac7a9919f1fd249846ab8e1323bd50560cd81a728293b8649d880320b225dc05f903d0cba24a44c48f3d29ca43a487090ed22da0c3c18c9415284a24cc7708925008e461caff961903c23e82770d0e121d23b8425b93cb2c8e3c647609437260e3aa475385352a324722a0ac3df26d6400c04c81e1228d4a5ea6292d1046e40f448d897d0362043408489292ba64a5c1f783ed207e0e94a0a91030d0624ec1de91cf2bda40240b79612a82b5314084810d252e0fb41d2897d207e0fbc9688237188e246c81e9059017e06c449495d3181e2f9c5e78b87277a3dd45ef9097214658b47e890992496041c59f8ab5230a3f247958f6d1f9e50545be90a117b6497c84d95c71926493c5a48dab12ee197496e92d70b6616842d88ae52aa257e45b08b791f1e2f5c8f491e7293e4cbc4358f8b21d245b423e91d4a65f3fb44be9425198e24cc0d8892920b202fc81e865d1b6e354449d94792126473ca9490b5265e589a94bc91b25a240f411b80bf0212042c086897d298a030405e865d100617a496b95b912624a5c0d8892925a208dc48d865d207a17a496b86831276416405f897d100656e449890c92ba648cca628109284a24cc840810b021a030405e8977096e52b43b692e922da487c86292d5271e46343ce95af28ae555c9d194e5073e04ac8e68e711e61) (q (ReplayFast.packedGroup 6 0x416405f81b51252574c8e694c512ee11141a284430cba06640b8911b2bae46b489b898721924a1c1fa8099024245e40f251ad87de46b41f655d7888a262c94e891b036a24a4ae984370386197440185e925ae4324aeb8931274e091412389332042249481684b7298e5874909876d112649948024ee1a98a4b4411b903d12361974770932d21f64a5c341951b25ae44dc9118931240a05fc07480eb01b624949b3954925de24cc9d6954b20aa40b446093f52c49481648d905925a202fc9969297244624c411b865d207a1a0c96b91372a3621ac77094c512ee5094499920529ca214c42a88c10332473479e817329ce3d949c58f4f259a45b491b87b3108a40e479083f11ca248aa902c91b244624c489b886b0d064fd4ab4920521d250643bb859f0b5e50448a88f2f0a6a3a7431a52238f02201c7c5529792364b4481e865d046e4cb487d8ee1252e531406080bd017e24a44c4922301d203ac06d892526ce5294881961503d207ac8778099222a44dc34a9549224a57ec499904111b61e74998880721e252bc8e4511581b603ac07680c1017a436c88a917b126249bc89f95f11cf23e5aa52cfed2446036c075939501d2249482c8929031e52949688237188e246c81e865d265a43ec6078bcf170e4ef47ba8bdf17d2425c851962d1fa242949258f2b25ea3b846ca929716ae36aca6280bf156a36dc6a892d7226e2b94aa495d1266a24cc6638b5f1fa641548168b7916fa50f47c790a117ae2f6c92c91e92136479cae3949f1926323c9278cab24b63a1c0cf821f153a377c7b691d92bf23d848ee91eb1faa49ac8228f571f82329c9ac8cc1197a3a64a18923b0f024f9c64d925c9d0f4b4411b8c47123640f432e932d21f6303c5e78b87277a3dd45ef8be9212e428cb168fd1214a492c94b8b571e564bd496e8ae5266a3f4c5be90a117b6416405f8ab5125257445af8b791f1e2f5c92c909b2b8e324c92791e923ce527ca62922301d63b8496b91372a92331c49985dd0bce036c9ca9367031e52944c48d95018202f46a8961503d207ac87791250132024c1cf95fb1d0e4cc649892ef227e39bcaf84e879fda03a4492905501d624a46d58db70f02201c87894f90a5a3a64b1b94af259a47244688e8726624d646fd901b2a524b847b084ff23b253646ef88f72581488e7f68dab1b6e24a479e891b20b24b4405f922312624984a62929716ae3b849969381284a24cc7298ddf23b2440c11b8c47207a197487d8c0f179e2e1c9de8f7517be2fa484b90a32c5a3f44852924b19364baca7292051e564bd46ca8ab512ee354457292672ba24cd487493e916be3f4c8bd87fd26be1ddc974916d16f22df41f78fa3074a3e3c8509411288e2f5c5ed8f2f2a1a3d8492c91e91e82576484d91e71a824f6cae3949f0622389c6498c8f1fde32a4736925b1e7648e2729c98912364b4481e865d046e4cb487d8ee1298a25dc72953819fda440c49889291e7a539481e865d046e43ec91989891b2a36ac6239059018202f44bb8db702b6261c9b58099227e022c8a383452702377c8ec926721d245ec1fa8e15127a39bcb0c95ed04c639747f7526791e223d46c68d412bb23d829c0d11b08f210349c052619fda4b4411b8c47123640f432e932d21f6303c5e78b87277a3dd45ef8be9212e428cb168fd1214a492c82c80bf1252488c64d92eb12623cf491989891e564bd47708d95252e2d5c6d594c5156a030405e89771b6e354496b91370bce177457294252ba24cd44998cc716be3f4c5bc8b7d1f1e42845eb8bdb24b247a484d91e72b8e527c6498c8f1952329492d8cc12476394c6ef91d924c2067c0ce821d153a2cfc8b88f6d191257e465091dd197a47ac9338fd524d63d4c8cf925d2c0e3d849248d8d1b16355c1e59271127a354c79a8fc71fca34fc6a08e190f6e4e4a930cfed1b5636dc32e92d112ee5314770932d123640f411b90fb1252262479e80bf244624c496b91371ca6377c8ec9425198e326c6238c0f179e2e1c9de8f7517be2fa484b90a32c5a4a5c5ab8f2b25ea2b9499a8fd316fa42845ed8ab52ba22d7c5bc8f8f17ae496484d95c7192632a48f491e7293e323c6528cc124763f44852924b25d6496c49994e5240a365406080bd24c245ec3f987fd0b3e16ac9af83ef1f462d041d29411288e3d847ee8d3f1a820c9470a831123761ddc797950d26dd46ee64d8c47179e2e1c9de8f7517be2fa484b90a32c5a324c6548fd1214a492c9758f2b20b235448dd93e9230e406c73e52619fda36ac6db865d20b24b444bb94c51dc24cb448d903d046e43ec49489891e7a02fc911893125ae44dc7298ddf23b250946638c9b188e303c5e78b87277a3dd45ef8be9212e428cb16929716ae3cac97a8ae5266a3f4c5be90a117b62ad4ae88b5f16f23e3c5eb92592136571c6498ca923d2479ca4f8c8f194a330491d8fd1214a492c975925b1266539490292331b2a030405e90e921c2219c3bb916d28325044797950d24c235044778311062a36347b0936f16822cfc07f8fa9820624f29b7cf2b1eda2b949de8b8720b235445e795f923ba47ac7ea926b208a32f492e8f5327ce4dbca188f3b808e5862930cfed20b24b444bb89291e7a539448d865d21c245b405f877721d236ac6db94c51dc24cb481e823721f62624911893125ae44dc7298ddf23b2) (ReplayFast.packedGroup 6 0x24a47c5893b02c2083c8d3528ba30e46fc49583a90536058494589331f122492869d059237e24ac061918705fe081c23090d3067e4b3448b890712764eec0b093b6a59b19749128fd928db45d485b50d3a37e24ac0c79187269e4d948698924a37f461c17f8207123646fc32b946d259a40f406190df29f24dac8bd880307524d7c2328e6307ea44dc09790ef02fe03ac06d93ad202e432494c961522294dae8df92cd29f2195c81e90df0186461c17f8207075253d648d846529ea398e2328f3d033224a48fd92d7226e398aa7cc657207a437c06080bd0186246c8c382ff040e5394230898b0306101c22e92251fb253e482d935f100624c480d9137273a0fd480b90c9118e4f249b581e9282e4eb489f8e7ca59b46fc32b9059230e0bfc1038f87259a5924adc934b221e437c93983a908c94d2e1d4935f08ca4d04712812f231d443e82c9187040e0bfc8df833b1f0e4b34b2495b9088a195c48d910f269603ac06d946b21b5443e82c82ff040e3cf44948f8b1276463c88755b983264dd2966c6571236461c17f82071262201c91292cd21be49cc1d48464a59b461c48d91bf20b20bfc19d84451262526c46a8657100e489410392cd29fa24cc1d4846524e656e4a7ad34b01d6036c86d9137224956e649882072b724b64a7a90d328c14b368c3891b237e51b482c82ff0676111432b8807259a489410381b3125221ac49d956b231e03b407480eb01b6249425d91010b6a4d9c89b83a9291551ae89b946aa8db195c8df891b230e51b40e1810d203e17a44018ff711aa4382a36c0e10cae46fc48d9059230e0bfc10381c3036204340848929203e51b44018933244a3e2c8c7893b221e4c62731c46503b205228dfc91b230e0bfc10382a50cae4d3c14f9225126246fc492806701d2011cb1a81991252398c81e80bf017a0304878930f0a2e0a6c94789330d8e3e7c1d482952466451c49e8e070285398e05981d7075205128dfc29f269e0a94a3191bea63324c4070918705fe081c98c8801124a489403380471cc6475a7f6d27308c9461e1019186a8f351e47f64e4f9c9e3fb28cdd19b1fd9377e6ef8feca30f461c82c92d11256030c9da878112624ba4a428933106a1db43bb81bf035e24a432e934d1276241c435829f06764ffc83087fd111a50444708f2f114e40aca3d932aa0c3416449d892b018624c4b24833d2a9a24a4435890721d2214c83091ef240e3c84abf50619256030c0b091a6a69b4b44495820f25a224ac06193baa76b461c968892b035e24a40de81bb037e4164061865d276a3dfc031806703260604492934d096e14bc896934f100e4184498893b120e21ac82d885522a23d2445491f51d2e414c6fc86192a8e16fa896d12d13be4aaa830d059269e201c83053b5a5a224ac0df81af1252030c32e93b51276241c911886b1f164fb4a21893120b645ec9a7880329ca215481691a726be0fbc8f796251d7a4dfc81c8e5b2c620662816d2d102c224aa9dad2d11256030c10793baa30f4b4449580c3230e241c49d820f2775461e968892b035e24a40df9059018619748c3806d00ce24949da87810eee1db49748931290a24cc816945f127621ac0b08fb5234e0cf48f7954d1e42414cabfd02b115255faa2fd18700ce2494968892b20b2030c9da878112624ba4a42893300c63e2488753b5a5a224ac0de918700ce249425b8f7f035e24a40df9059018619749da852f09ee517c49d922310d63e2c498905b22f64d3c401885522a205849af8f49234e0fbc1d291f523de4dfc74b90f6a8bf4b4449580c3041e4eea8c3d2d1125606bc49481bf20b2030c32e918702c2469c8f7945f0eee1db49749031067a0beca62893b10d655348298f2111523cbc8a893c1263a40ac812885321d15316968892b0186058410791a6a8bf4b4449580c302c2469c8f79187035e24a40df865d276a517ca62886b1f16416c8bd880326be21541f783a52c4a11fca5c54c5a5a224ac0618161234e083c49d5187a5a224ac06181af125206fc152934f02c2469c1518fb505360a7c14a893b126624c410c82171f121e0425f8925251e03a402391870d8e378a968d2d1123656ec7f692d1046e311c82c80bf156a030405e8977207a246c32e8db71aa22f3c5c394c51dc23dfc036806300ce028404b8193031a3e449ed892515962b944988c9b286643ec60790df096e1ddc9748535068a455caa68ddf234a36548a39233021e04448b8938712523ee40da9078a70f246c341886b270d3ee67e893bd1eea2f7c852924b1f724bd499a892917d206c4ae89513212e2d5c5af8f6721462de45bf962d1f1e42846488bd717b632a492c91e924b6426c8f395c7293e32346448ca519423304ab18f611b1a362c9ca8f01108a0f2c7a58de71f0a3ccc663959aa34b197486f877700ce24940c0806300da200c2f492d721921a0cb0a81e703d624a471e9333021e06c48d291f527964b841868fa8a8674b4481e90591dc253144bb893b22ae0d1497494329dc3531482c92d1017e25dc11b903d12361974770898b036a110c2228929068a4734aeb868325ae44dc2f483ef07da3e8c77991ad074a24cc9d68f7d1152229ca6887b51eca06640748925096e487a7b2cf652b86510aaebcee10386531496880bf207a246caeb934b2525575e49d8ee11316246c968903d046e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d447988e332036106c2098e6b218e52a449d83f311d64dd482091d09c67461c49c92ad059a38cc19693749c673e8c8d6893b115647449ba51b9a26e406ca2791b1223214742cf93b0a6a30e94075814903b60662b06d187131624e26ffd1f5206e407c7a490ff1261453e804914f2bf5503e8c3893906660b349b3940eaa4357b48049520a2cb32645e795dd2bde2f7c7e8909724aa492c7e4916516922d7c5bf90a117b6497c928962d25d641646a88dff1f1e2f5c8f492532b8e5664a4f960d1f7d5666498959924b632646479529194a4d4466091b89c6f354471b8e3318fe0cf4644829f07d6329c64c8d952b894c36986902aa2bf0f6495b4e4b9c96457aa74c063230e24e474780a5083657b284fd2e926c9434e8c38939036a24a4036818121a5375633891871272375484f918929d2556280fc4f709ca14d2740ce811c51434e8c3893922061a0cac981e6a30f41648c382ff21a64ba480f89d912624e5c81a892aa72f434c80f89d912620a7c8bd918707524e5c89b884f07d94e5e8c383a9272e423c82c901f21a6225c44a89d912624ba417f9035053e0cec81e961b23f624a4877844d2206030405e916d111645ec1039017089605ac49d96150ffa200c90583f502b6385449e8e6f2c6a4dfc798913d1f224732b1ad1870752434c80f89d91262416414f917b211e225c44a92e905fe40d419d903d2c3647ec49493970362200c1fa87fd089624ec0b59635124a43bc22791030eee45b4445820701d64e2479e954d23ea44f48d4964321814e5e8c3845d211f461c17f8207211e0ea4232508fa0b2461c80f90d3112e22544ec893125d20bfc81a829f067640f4b0d916d040e1024740908eac3745ec96b9137109e0ea48cb4e81a5161a0c740508fa30e1024203905921a64ba417f901f13b224c414f833b018202f481e903522da225444b917b040e0ea484783ed07ea44dc96b901728a2440c9138e33279d423e401901fa03e423c2ef961b211e434c82c918705fe45b480f9137040e0ea49cb903d01860c9c4de94f5014217a4a465397a30e5194869561ba30e1174847918705fe081cb0d83a908c9423e869918705fe24ac0619030ac37461c1fd840729ca434c82c82ff22da407c89b82072c3624ec489908f207a030c1938781137a24c4874886b1252177c2f483a9272e56dc87d809902d65262847d18728ca434ab0dd1870812101c869905905fe45b480f9137040e0c5c184911b0626586c81e80c301820c9c3c089310bbe17a41d48deb212a423ca4583c728b211d448d94ed02ea3804ae99496ac37434ca329186a1f305bc088914f28a9407e8699059230e0bfc103901f207a030c05e80c1125626f487c806d00c6019c04b892522da455c49d891325ae405ca2891030d06586c0f591a912520c34705818d036252cc9e592331f5143e680f80c31256246c8c3820705fe407c81e80c321a626f43c08931053e43e46f6892b0cf23fda6f6c92b075253d287cd18708ba43e2a4bc92925c2525c6f6893d02264b8a87cd18705fe081c87c83a908c943e68c383fb0812101ca7290d320b2407c3c08931053e0bfc8b689bd018624ac81e92e9040e246c96b901721d2514488190f9203607a48108e3520121a0c9708e691251407e8699465230d434e82c90d31256030c80f91bf230e0bfc6ee95a51efe018c0328067124a196c2b484b70a5e50e40d79341125224c4403912cab4b434c8c395a5226e37741d4935f089624ec483957aab4b461c8698ddd2b4a489449486451256030c10383a902c2469c9af90db03a60662912c1af125556968c3845d1bbb461c17f82071bba0ea42324ddd9bba434c4959187040e0584ad28907041e24ea6eed1871bba24a432290d3125648947ec8803269e42da6eed0d3035e24aa869d1bf0cf2246c8698ddd1251434e8698eeb127646fc2ef8657230e081c34192730d7d377686991bf0bbe461c1039273035e3772869d0d3230e0bfc10383a908c93bae775844b230d3bae869918705fe081c1d48464a1a746fc33c90d30cae46fc2ef891b1fed434e48d918721a60feca7291bf0cae0bfc1038eeb1fb2526c49883a9220a465a80fc0e1203d389688181e8a03f407c0dd892aa03f46fc32c85df1236407c81e80c31c49407e8df85df203e3e1cade893b0cf241c2712c6791fe93e46185831123e956f6031806d0cb241648c382ff040e56f44988f9124e60ea42324f87a03e461c1038f3d1252070c0cc8659237e416417f8f871c4a24ecab4886b223a464c461905309ee215499b4e25a30e081c17f91bf203e112c865814108c93e1e49481730386196419f933f12623e1cab4911d232613dc28084fb053624cc8948e250bb6178c41a88d310aa459ca6c95369c4b23548384f879276112c951846503a20f4c95c501fa03e06ec495528ba2064a2a775cf7f00ca019c49284b70a5e46fc2b4918707f6539482c82ff040e489482d949b269e3bac498833f1f0e38948fa8f771e9238ec9b892a91d423cbc3668933074e4a6a80fc65d1236461c7ec9225269e200c80f50838cde420a945c67b29d9434e32b8921100648926f2c0430296379494c51bfa0b2461c17f8207237e24ac06190d325160cfc7c5890712760ea49dd847108c93e2e8df892b230e4a2c7c5917b28d93e2e8df892b0186461c0df8207035e) (ReplayFast.packedGroup 6 0x45ec86d930da30e24e40e181b52bda24a40238925261a4f2aa93d187127258340e18b57218e47345c3905926a22ad40da81bf12522f9c623917d2a4e44dc77685dd0bce365497591b902fe03ac81d8933198e4d9c9568dd7268645547d381251c49375e57280eb277a0bd417d8dd71c3a022c9bc915c9f4f461c8e6893301d224e482c892512621b149b392ad01d64d0c1a093b322aa4a8c7d38125027237d412d81e907e63dac23b8e0f0451375e6078bcf1eea2f7c84b90a32c5a3cac8c38dad127241646a882fb05fe3a3c9ed8db7082a106c7e18e4f1e614d9e075918712720b3416a911326ea078c1969366a373461cb0693511272070ca939137218e473477692eb0bce17740df8c47181e06d45f38bcf170e4ef45ab892922fa3cac97a8ab5230a3db47e78b4916be2de47c78bd723d2479ca4f8f7517be425c851962d1fa2429492595dd16fa42845ed925f2136571c649924f0caa0664a12903f02e605c44998cc71e1e4ab4acc91b91bae2492accd60d230e36b449c90591aa2440c34086831276424c20a96032b323a3c1d2955b28f146e649989310d8a44dca2782a5203612fc4949119237246c42cf85990b1215fc80f84fb0a0e4d947b4931b21fe52eca6d4f0f82e2461c8838938aa4f461c49c960d218e06fc6238c0f179e4ef45c38f7517be06d45f39097214658b47e890a52496070c5ab892922fa57745be90a117b6497c84d95c71926493c79592f526a22ad48c28f6d1f9e2d245af8b791f1e2f5c8f491e7293e323c655925b0caa47346eb94fd124a24cc25b96412a4e03b40bf80eb21b616fc78794c31baa3a54956933925ae4324341928b03d2458c0928e20a67312dc49990590a861514884833b289e4ffcb23884d2671442649982a5053e24c436287ff2a3e442274ac0eb01da461c49c82cd05aa0b749ba911312620cb40f1923126cd37568e680eb272a461c6d6893920b2047c09781e32196024404582fb05fe3a3c80093db1b6e4ab471b841523b2377aa93d1871272583486381bf188e303c5e793bd170e3dd45ef81b517ce425c851962d03862d5c494917d2bba2df48508bdb24be426cae38c931e564bd482c9351156a46147b68fcf16922d7c5bc8f8f17ae47a48f3949f191e32ac57295f923ba47ac7ea926b1eae329c66090451bae2494b2094fd1fa24294925924f24b647346d68d51033205c488392ad203648d48ca91030d0624ec20a95271d1e4a8c0eb8149074a0e7cb0155279276424c8cd898707d60f7495c9527063e4764aadc4651b6d465614f8931054a06640b98933124a24a432a92d7232a44648d885430a8a162c28e94c327621ffc2cd951f217a52ec8995235a0b248d419d5107859a0b5485350c7a30e24e4863910700ce24940328ab51efe19c4b069187127241645c3865d036a070c0df818d263e24a45f38b57188e556c6ea8933198e19ec8c2917d096e3a542a18ae5226e3bb42ee8ec9070e10fc4988ed71d0a0cec052963322c93a16492893312621b148bd9137096e0a941f093b12522050c3ba8f7726ae40742cc8e85275e53643ce92c29d9344dc031918712723b2416e829f1f053b2689b8e9500ce249425b89331252018c8c389311d924ab480d91f91f060a94752851d21fe4b3c3ce85990b1215fca6c8f6922653a9649480671efe3a949584f83a0b20cec9ff8f82a563249449886c51d2a0a949d892b10b561fd43ff90bd28ce132c41088b12216456c49f8ecd25793b260338925126624c4362913700ca12dc0318f7f230e24e497490010a5e3a947a491510f463e0c15293b1256216ac85e93570996050c49f90411d924aca7c1d187127241647d183ed2a160ea47c15107a30e24e488390c78cba06d40df89290cf6491a9a8c1c51271441e338960d230e24e482c8b870cba06d40e281c3037e24a45f38ab516ae311caad9245230a45f474a8543220e44dc77685dd15ca24cc6639351218e45ec1c3843f126212fc719819901da03a4b1b89250afe1b147b4916521960ceca9e8f7727623b7ca645165a30e36b417f91d11b6e22ac49d947921264592719d187127210fc89b905902fe38cc9b081751c06052482083e10676542c93d4e33a26e392a863d60d0cba461c49c81b5038a070c494867b037e19c4aad9107248a44dc7769351126617742a18c47156a2e1c863819901d2036c49292eb12621b147198e1705f60b5494e90cb255a3e9c09c825b07e64bdc8428e6b1f5538ce8c3913701b64bac49289331d2a2f9c4948e330bf217ec92852eb92720b7414f944f2559494649284b701b603b4663893322fa46145ab918712621b1492892ad289e0a947b492eb219604e49ab83f308ca13b429195cf210a3df487b8ee325614bae17f831f23a236dc69f88ab25d53da641088312a054bae06d8ae5230e36b449d9479210a45947b783f2a4a32f3caee95ef17be425c5728fc9266a2d245af8b7f21422f6c92f92512c5a3f4492a924b19324bac498892501b636548c38dad127241646a892e9059a3da4afc92431f1e2f5c8f492531f7e571ca4f94a9219604e41f983ed08ca421419193b11b6e24ec6ef8d3f0fea1ffc9ad91d8a9530cb47d191ad24f749ec8e84e33a26e38cca27829f2371431e86382fb03be4a8a863d60d239a461c49c81bf036a24a49228eed226e05fc81f960d0ce2)) (q (ReplayFast.packedGroup 6 0xc748c790009d03431c4868e80a1a7461c49c915f06fe4ab47878198ac1b3d3c07680e124de03a41cf829f124a0fcc49884b7226e506ca80d64124fd457e8c3898b1271446e49d91871272416488d915f2a15431e8c38939218e540405095bb2c1a0dfc1bb818d2bd9583682c90c7207a540405f865521be4ba4add8b87012e2b2c97a8ae5266a018c03693db0142030c6238ab52c1a461c6d689391aa22f3caa191b3255a06345ab892917ce451c7e9917d2ba657bc60790d317be4ef408b811125ae425c89b85e90bba179c851942502863654b168933198e0e947e193951e623d847355501a18e030cb06918712721954add9501239a503c49293a122f60dfc1bb93611e9e0e7caca817f21b644dc8a75595ab2a4c32a07d0c72b7658344bb804701d2451c0cc81d725314e8682c90c70186311c8c389392c1a02fcadd9501181e2f3c5c393bd1eea2f7c0da8be7212e428cb1681c316ae24a48be95dd16fa42845ed925f2136571c6498f2b25ea2ad48c28f6d1f9e2d245af8b791f1e2f5c8f491e7293e323c6558fd1214a492c92791cd0caa40f46d68d51274203ac0bf9395281e4ab4ac791370bd2513c6ca83271a7e453c9758e6b19323d8457293909cd7104c7358ddf07e647641d48db6ab1f4b5c864868303d2563c49d540f82fe431c075960d230e24e40619501239a195481e82cd05aa489ca0785e921914e868c38939036a24a4863903d20b202fc32a84b7203e030c623960d2b7654046078be7179e2e1c9de81c316ae45f479592f5156a46147b68fcf16922d7c5bc8f8f17ae47a48f3949f1eea2f7c84b90a32c5a3f44852924b2bba2df48508bdb24be426cae38c93249e473406080bd12ee36b46a88199246605cc0b893bf255a406c9438933198e4e8449894510132011c57295272bf247748f59279226e17a42ee85e70b3240fcacc92c6a4f33ddc4988933181e195462392d721921a0c0f2893b02560484849927908ca53846db94791056201498d5451a18e25dcadd960d0332451c0eb9298a743461cb0692ad239a0a7c9d09059218e25dc14f83452c1a06648c38939036a24a406195bb2a02195481e92d721925144341929d127609142099601a0125804af65527a30e583449c90c7207a02fc32a84b7036a24a4061819902e24efc95691cd0386549c14f91f7274344dc2f4944ea3ef4b5c2df91f70c3a1bac2965527a18e030c4bb80bf0caa56ec8c389392c1a54040cc9287198e24cc81e84b7036a24a40b893bf255a406c0b9901f188e303c5f38bcf170e4ef40e18b5722fa3cac97a8ab5230a3db47e78b4916be2de47c78bd723d2479ca4f8f7517be425c851962d1fa2429492595dd16fa42845ed925f2136571c649924f239a549c89b85e90bba179c81f944f2b320a948d8911909f614042cf857f26ca3da49d090feaa4f24cc3628cc7218e02fc25b80c3188e461c49c960d2b76540460781b517ce2f3c5c393bd03862d5c494917d1e564bd455a91851eda3f3c5a48b5f16f23e3c5eb91e923ce527c7ba8bdf212e428cb168fd1214a492caee8b7d21422f6c92f909b2b8e324c92791cd0caa40f496b96410b7e47dc918867f0c3a3da493f852d1e9e1dac3749599099a5322943c3ab009a4a1a9dfd2e9277e4002a80d03d2ba606d449453bfa77e3d24a8050c7a30e24e486395270caa4c7c0df90d3248d4c7ea9390c7230e24e498f837f06ee06340c09520a63f431c6078bcf1fa24ef45c38f7517be4294a9380652c1a19540338925263e24cc25b8ab500c63cac97a9187127241640da81c3037e434c0c6818112522f9c5ab8c4722fa461484b95dd24963db48518b7d1f9e58b48508b4917b62d7c92f8b7921363e3cae38bd7192647a492791e7293e323c655925b23e2157c2ba961f255a406c91a82a5053e24c43628e370682455c7c8893b20a64b4c453927f24223c4c9484e3780c6416403693db230e36b449c82ff014a53a47478db7074a10540a1893b1bbe4d1c71b91d8ac3f24cc033892500ca12dc031806d1efe461c49c92e9059a0b7480090df0a5e3a3c88989311e924544710961f03c61b143d1812b02425384a319283104249fa8f8c9291266019c49284b700c63dfc8c3893920b247c4afd92ad203648d475d82a5053e24c49ab8f691c424d0c20a93ff29d244cc7a58f272a0557ee03380631efe461c49c92e9059a0b7486f8e8f1262587c85e5527ac1a461c49c95272bf619542ef910722f60e1c4989127124a48241bf85df0cf206d40df84331252491c83791e2a20f549cb0690c70caa461c49c9107037e05fc9239103025207a2883d059230e57ec2ef86550cf224e40cc81b5037e05cc0b88929248e3fd48378681220e151449d92ad24ee530420a950b203624cc7968e8f27660a9414f883522523d1449884bf0d8e4a0c95a879d2aba547c2b593e2abf7461c0e18938aa4f431cb069187127241648e681c30caa549c8bd837f070e0ddc9b0893120123d3c1cf93cb226e17a47b8903b2bf6392c49289331eee03b425d86c51d364a9c2dc8eb51efa078c0da843f013e24a4a9e8f6926353df649889330d8a12ec8c3893920b205ac0b889292a063da4957885b26360a941f8950b1efa24ec34190f7266e0cfc19e82cd1d1d4c6e49889330d8a12eca318edf26354f2e8c38939239a4d847a7837706fe) (ReplayFast.packedGroup 6 0x105491a91692329457e82090c721aa066477a8933106a2084418918721aa3cf4494902b033205cc32a915f21a624ec88e92c720364ab486a8f0f0331434e86a90c7230e24e40cc905921a64d1416a817108a64c52869d18705ea434ca0d515fa30e24e432a917b06fe0ddcaca541b92724ab40b89000a1a7461c49c841502e23a3a86ad187131624e277ad1871272416417e829b1de937c640292189deb3bd46f89354abab03b4918893101d603a486d91cd124a45ec3fc9641096e4ab483a8f4f1e62575486a50c7a30e24e482c90c7121a24ec8698f7f00ca019c8ab89250caa12dca0d915f207a25dc295853525d20d1414f89310eea06d449491511e9247d420a92b707b24ab28afd0d300c601b4863890d1276461c49c905922be446c21884152981457e863890d21a6018ca0d915f1252461c49c893b20b2542c033892522ae01947bf81c3031a4ec420a843529814ec614f8931053624cc36282a5096e19544868939256e4ab41e983dd25d24efc80093b10a5e1ab47a487f522a259043d194c325063ddc2678142a2bf461c0da8938a837461c4c58938a98353048fa50d3a1a603b48c389390caa506c2ef9019230e431c48e890d22be434c8a2892901d63c7aa0dd0c7123a457c8699145125203ac32a80ed121a24ec8c38939038603a406d9459124a3c7c8bd838706ee4d844988f4f073e12eca0d9637226e15fc815903b07e21b2449982a51dbe4a3c7b494c91eee4a2278fc93b28b2036c49c926f2c1a3cc42098f1f255945168c381b51271434e8af90c7121a24ec48e89d3230e24e40cc8f3d0cba07140e181bf16ae434c80d84330826451481e92550bbe4b6c881816f2516421479892b9064e0e7c1fa528ba30e24e48af81bf188e071486389d321a6451481e890d1276066479e865d03862d5c80d84350866104c92a85df2b0a303c5f38bcf12522ad479592db25161a0433f905912ee05cc48e8dad1e9624ec6a893bd074a422c2328f991b6e51e4af5952fa1e60d12af5d17d16ae57748c28fc91eda3f3c5a48b5f16fe57ac5ef9097214658b47e8909924962de47f08bdb24be426cae38c93249e24cc41a8cc7207a24ec84982a5053e24c4363952f2056532ca94949f23ce47a45eb8fdf23ba2b94afc552f897e24cca9785bf2a721fd42e6850120223ce488592b4a4ab24a40b992551c92440c33d96009c9340f4863891d13a64b6c89b903f02de3cc292acc47179e24a48be95dd170e57bc5ef8fd117ce425c92a924b20b225dc81e8ab5230a3f24863890d1276424c48e91871b5a35441d284651b6e51e4724867b181e3cac9de90a31eda2df4b168fcf21422d245ed8b5f24be2de484d8f8f2b8e2f5c64991e9249e479ca4f8c8f19563f049358fd523d6477457295f89f330a6c1268f989c93431c48e83a51c923d2c494890d1276274c8d8911925b63dec28391370b3216742cf8f71232e50940a191ad124a24c44998f77054a1b149d88821299145168c38939218e243449d90d3082610548af843520363cf4494819902e6197482c9277298224cc8a28835214e3fcc945950b1d1e3cb40b782a5053e44a47a2929d1e6224c47a786c7250623243ce955d0afe162c815927f20224aba7f9d0a7218e247482c91871272457c869843524ee24cc8a285df121a24ec209843320363cf449481bf033205cc32e89d3236244647f992daa14f431c82c91871272457c869843524ee24cc8a288350bbe243449d94c1082a406c79e8929038619740cc89d3214e1a7c340928b2a163a3c79682a5053e44a494e82551262249425f856929663ce488485bea14f3d2c49988350bbe461c49c892902e606fc32e90592362446496d8f7b09f614042c28545221605c4853950b1d1e4a741228255054a24c48d78924a28b461c49c90c7121a24ec869841322be10cc21a901b1e7a24a40e1865d123a274c82c91451cee1a6c881867b25164f24a8595ed1e620a7c0238f4f073e24c449295012b2939de82c92771266461c49c8f3d125206640b981bf0cba46c488c8ff325b644dc2cc859f1daa40fc73b89311e623ddc0238175217a2494a85851927613fce28d851d02de15fc8428f311e9e0e7c81583f5054a0a7c498927f1fe545168c3893922be06fc6238f3d1252070c5ab8be7218e247482c90d3086a49dc6638933121a24ec20a81c5230a2ad48cd8dad1e960e948a2867b2516542c747829f08ca36dca3c91d915ca51128a2d1871272457c8698433218e24741d2908b1e96416421a92771266406c79e8929033205cc0df865d121a24ec4e991b122323dec27d8821228a547c2f3854525b5451682c9277126645141fa82a5053e24c436392b529764aca8a2d05908ea0cf41a082a507ba4ffc8a28142a1a7457c79e8929230e24e40e281bf0cba06648698e8106fe0ddc81e90c7121a274c8e392db220619ec81051c7a18e243448e913702de471a84acdb728f1471e49d90851e62471c95b839f21293a0681e90c7121a24ec48e89d3230e24e495682d51dfa0c941998e81256e3ff496d83bd264e177c1f683a5235a39dc0ba8047277e2492869d15f033205bc8c3893922be3cf449481c30cba0664863890d1276434c84291c7256e440c8c7917b070e0ddc9b089311e9e12fca0785df2a6240642b59630a81f3d3c32e839f2b29463e1848939255a))) (q (q (ReplayFast.packedGroup 6 0x18c8639187127206d40df89291f36491483791031276114cacf914c9be3461c4c589389dbf3b7c6f88e5701da45ec86391871272070c07480db124a195425b90db2c6e486489b85df20760e1c9b08933126239fc73a86c5224a051c152929126c937c676f918712720ddc1bf8df10cba45ec8638f3d0cf247349b08f4f1cea565279ecedf230e24e46f881c31e7a2f9c494915f218e4b64486893b239a435296cd5bb25b13b7e6f8905922be030c62380bf156a25dc81e90c7230e36b449c8d51179e3f4476f8b570caa57bc33c867113a606d45c38ae5181e24a45f38f2b239a4ef484c918522fa4bd47b68f752496577499a8fcb2bf22f7c5be8b5f2486477484b90a11f1e47ac8518bdb17ae49b47ea962d24be494c8f3926b2b8e527c6498c8f249e32acaea9093250e1a0c07492d7124a44dc25b9395255a0ccc9df83ed02723eea9cac0eb272a36547bc944f2c1a0c9c7988d3f1cd63f047b05287a0b235448c38dad218e57bc3388c0f22be030c6238df1127206d45f38bcf0cf22e1c9de80bf1dbe2d5c572892922fa461455a8f2b1eda57e48ee91eb1faa49ac97a93351f962d7c9218f8f17ae49b48f3949f2bba2df48508bdb24be494cae38c8f1eea2f7c84b90a32c5a3f4484c924b1926493c65595d5212647344e9865521de25dc81e819902e605c40ee9287253224cc7bb8047124a12dc80f93bf255a406c236911d22624b5c96391370b3e3c542bf92eb289e530c152931aa12724ec849844b1f824252aead05922be030c62395ef0ce2303c6f89187127206d45f38bcf0cf22e1c9de8f7517be425c851962d218e02fc76f8b57125245f4aee8b7d21422f6c92f8ae51e564bd499a9185156a3db47e58b5f2bf2490c7c78bd723ba47ac93692532b8e324c8f3949f191e32ac7ea926b1eae329c6609045197a3fac7e890992496493c4e9865521de25dc81e8dad1aa217a4aea92d7033244748fd81dd1276466c6db92992126476402680471f8224cc6638925212212dcb2094cb2c8e41d2af7d15f230e431c0618df1127256fc0da89292bde03ac32a893901b64f2c486893b28b249bcb068de0a79740f49ce951b127611447e155efa30e24e48af90c71be256fc4bb81992bde56ec486893b02de05c40ee845108a6400495693cb0826119c7968f31253a39641f981352bfd57be6f88199230e24e40da8be71252457c8638edf2b7e2d5c96c890d127657bc89b903f28f205bc7e1c939235a37866f08f30a8f306641d281d9029157be82c893b21262f3c8be95dd170e57bc5ef9097017e19540618c47156a25dc81e90c7230e36b449c8d5125b647ec33d867f1b6e303ca3c8f2b277a05c40ec84532146451c800962d1eee013402392ad15ca24cc663892508d23f0c25b8345054a3ce296ccbcf16ae45f4aee8b872bde2f7c84b90592b7e02fc32a80c3188e2ad481e90c7230e36b46a8939d1fee4b64a8d95d3284a17742f391fb1276303c4998cc71b6e424c79593bd214651e4b168ae51f853b7e0e18938a5233ddc9488edf254e3c6c7e494c8a1ab11449b04df1a30e262c49c55bf8caa56fa7b9c90d20dd457e8639187127241640e1865522be03b407580e901b624947b99177126212ec6f890d522f64d84b1b85b51cfe39d489b85df2076051c89289331eee0a9436292a71d364a4475a931b1e36530a86ad187127243540e1865522be03b482c8f7322ee24c40748925097637c406d80eb218e4d0c8659375027204bc16a8ef507e53dce8af80e9124a036c07580ed230e24e40e18655218e4ffc17e89331ee645ec1c39361126239fc73a84bb0d8a58dc2da9219226e177c8928147054a3ddc9489283254e3c6c7e4ceb529853dce82c82ff1b6e0bf466382fb05ea43548af80eb01b64e5486390ef230e24e40e1865516ae36b46a88bcf1fa24d4455a8f731f9206d40df892917ce311c8be917f2bba303c79593bd21323db48278b7d24963f3c5ef8b49212e2d7c8518b792c5a3f845ed925f2136571c649924f2baa3654726893b1bbe243434191d9248e3d845c38f8f17ae47a48f3949f191e32ac92d8ae52bf247748f58fd524d64bc469f831f063a3bd493755d581da24e40e1891d0bd2575491891bca2ff461c49c90d5218e070c8af81b5125206fc0748925096e0bf449980db01d603b487786550ce24a8c726893b121a45fc8e88f6f226e40aca548ef59ef24ab2726d4591c994a8e17e8933123a20ac8e84e4d81b603ac49c960d24de3cc41968e4ca05720ac410883107e640ac89b85bea2bf457c86a8199218e0774951515fa18e43bc8af90d503323bd48e8890d12760bd48c3893902e24734747900127953bd68c3893921aa070c86381991dea457c7748d9520b20bfc6db82fb05ea2d5c79e892922fa57740e29185156a3f240df8c4717ce05cc32a8dad1aa22f3c7e886790ce22e1c5728c0f2bde4cd47958171239a4ef484c8bdf16923db49ed8e8f20022df4925909716be57e485090a316f247745ed962d1f1e47ac92f8bd71faa49b484d926b23ce571ca4f8c93191e493c6558fc128f244749e58ddf1c9e47649b08f61255a36346c59395203621147a58f7aa79724e4228841526c24ab2774c2ff05ea4ffc86390ef230e24e486a8f3d125206fc0cc8655123a17a446d86791dd205c49e589251d1e4004b2092ad2036) (ReplayFast.packedGroup 6 0x249498b8f472aea4064a7b4f47a30e17940e3958d1262159c35090191e8e461c42b885f29ca19dc8d992ad2686567480d92a3127622a48174f29a30e071c794942b1d6245d42de5317808e4a969529316a3a3461c33b85e5123a42347fa54f7a3665674a7b52a585ea02449525317808e4c5ca7d50e3a30e179448e86771fee45be16e89310f0a080c41682e3059a0b548b7911321c53ca679491d1267950aea1590e6a1c7438c95293ff27fa0bf417a93d7262e2492873d4e510ba215c8738929070e46ca817d02f125145be4989187247e3ddc026804712662494415873909721b148b7852f2506407494a8eef0f46468a811c531136214d2910d187032a488293ec7a324f948868c38939244224ac0fe81612046469a910d221230e24e448d8f0d1f6e53fc4989187123619dc42b8203281a4cfc14f833b1c7245aa7dbcf0d230e24e432690411f6e44dc818935f1f193ede49c891b230e53fc4988f0d230e246c33b90b91f6e4a8414f913f06753c3649c891b230e19dc42b94eb244224e448d91871e1a53fc49888570cee3c1c820923f0c9a080c85c9581295624cc4189437226e3dc4806935f124a185c87484b72a4550de49c8ff50a5250dc812855d0c2e3acc2df5581ab02080c49c891b230e53fc498923f0c9a19dc42b8f8d20b6379c812901b12664d7c2ae913729c6185c2fb8eb320c60bfc492957d2c1e43bcab390209e1b410478689312652560649c891b230e19dc42b92029e1b461c49c864d01c2246c101815f1e1a560277dcefb22653c1e9ff88211e0e3c726f3d3ff1272379c14c83072b563c7446e91371d72559c49d540da81a235c47183a921de1192a91c5b91d66548a910c197230d3c3610191871272215c820882125da050c7bb89251272461c91f8781217a3c34910532982be4ca28c3d187127241640df892aa7af24cc26793d6a0b3080c82c53dda7ba5614486893aa0b341649ed80ed1be23b7c03389251efe431c8c38939226e177c06d84b7070e4d844988e7f1cea4d5c0a353dba0b203b46f8917b1dbe019c492918712720e2486cc65521b141666f88edf00ce24940328f7f20b24f6c486893b22ae195425b94b3226e177c356909f0a5625dc05092e91f3552ce0338925230e24e41c4837706fe24ec8bd94b3213e0284af6509fa2f6019c4928063230e24e482c950b213e4e629edcdf11dbe431c8c3893927b644dc2ef905f26c237fc05094549bff37fc6f8918712724f6c2ef91371dbe0ddc1bf8063218e41649aa83e1201537fe9ed9187127237c486385df226e417c9b08edf014a51529edcedf00ce249403293db096e19546f8917b1efe461c49c8dff207a030c96b9213036a24a26ffd1871272431c76f8df127b6019c492917b0caa52cc6ff806320b2437c9aa4dff86fe0ddc1f283e12015437e9ed8edf00ce24946f8917b0caa52cc8c38939014a0dfc1bb95eca7b7461c0e189389f370d141f08142a73341648ab8063230e24e4a85834107ca0f849cc4df19dbe063476f8067124a01948639187127237c432a84b71f3644dc2f493db121a1ab449d90df25d246cc9568929082a119c6ff53db9f3617a46ca85df170e179c2ee91371dbe019c4928065096e19546f88ab500da416403193db1efe431c8c38dad127235445e7900123ea40f406180a1012e437c29a8c470296050c5658ae525d2550c1d291b3255a2d5c4949333230a45f4ae984fb068a303c14f83d3277a40244988c991b16524c73550019f36177c89b8df11dbe018c8c3893905ea02948008143255a0e94a7451f59dbe019c49284b700c63dfc8639187127241649a1935522ee47d44988e3d1c860d049749365254a16ac9ab4f9b9dbe19546f8918712723e6c4e9890d1276590481e80c321be4b6c9749103255a1054ac2914cac833e6c486893b1dbe019c4928065096e19546f880631efe431c8c3893920b2542c152829b053e24cc49886c5036a070c4949641268a4ba4800832d0a5e4d947a48e43254a1fd48a88f7729863d529a2d187127241649a292ad082a3a3a7cdcedf0caa37c48c389391f3619c47ab903d0186437c96b92e9220646cc956904512513d5e7ab8d951be23e6c3388c0f179e3f4433c8b87277a3dd45ef90a515ca3cac97a93351dbe019432a8067124a2ad4036905900c64f6c86391871b5a24e46a892c9036a070c0df892917ce2d5cb208c47230a45f484b8fd324963db45a490a316fa57e45af962d2142490c8ee8bdb1f1e47ac92f8bd724da3f5484d91e724d6498cae38c8f192632ac92790931f821a0c96b91f124e615d46db93471ec247646ef845308da40049564f579be23e6c3388edf00ce249403284b70caa018c8c38939036a06fc4948f57207a4efc86492d7255a4116341893b082a45327abd18712723b7c6f880650caa19e433881bf188e303c5e78b87277a3dd45ef81b517ce425c851962d15ca3cac97a933503862d5c7e98b7d21422f6c92f909b2b8e324c494917d16922d7c55a91851eda57e49218f8f17ae47748f5926d23ce3f549318c8f195649ac7ab8ca71982411465e8feb00da416403193db1aa23f44852924b249e3f0492d8067124a12dcb2396412176431c6d68e37268647d4a0e8e41089e114c6638cb11b6e377cab092f323b138de76f8063230e24e417a90011c6e4ab27cdcedf0caa)) (q (ReplayFast.packedGroup 6 0x3048cb8fa307de51241a283a511ae237c4998e1521de1e8c87c9085127619f4749961528e942167fc8931053e246c8c3864b0cee4e7488688571f46237c87790f912520fbc70a9197074a030405e89771fee080c842915728b205b46f29474a1f3080c33d868321f246b449d5475a30e215c33b891b1ff2192c9ce8fa311be43bc498944912660fbcaa2903d040648fca3a90f9289e4f3aa3ac9290c9619f433294751276185c8759085078e16a449e853500ee576a974d4df1272246c8c388570c964ba482d8f8d247e19dc84692212a9e177c29886bf0c423bc4494508da30e48fc81e8ff70b5e14aaa6fd4df211a3bf49cd891b29be42347b98efd2736243449d91870ace48fc33b864b0c2e05cc2ef8ff91caa444c494952f240624cc0e18ed712620a7c76a813721e60fd44bb847506893b5e41a85670c2e17cc25f8ed724fa545ca1195051e5d4e6e10191870ace192c91f86772b764e6c82b893322ee44a4498955f2179444e72a8203230e19dc8d98417083a107c20083ff12764024889890d28d13dce8c394df0ace48fc33b864b211a185c2f781b51251423610185df230e159c325923f1ff219dca728857211a543c72a91b3038606fc0c289291ee64b6c9ee893b22065084498829f1daa04dc09190f307ea45e40f45421a842187481154dfa9be56fc710890d1276246c8c38ff91dfa395420b8415082624a490181c3032a06fc0c881852a0e261ca7d8ff91276261c9fb815b02ca44dc10192331dfa461c325923f0cee40f405e92db264e24f4a5086171f3a18644988535258a485aa50c98702b6059449d8203230e48fc2b79201124a048408b8111201252846f195931262095422981e120463cb4284956ca9f73fe41019187247e43cc14f8931097e5444a7d50f3a1e60cf2901c413082a080c8c3818908020ffc889900903c611ac0f555079caa54bc49984130406461c91f81911316541c76a92031eee011c498903f21793886486893b1236080c8c3864b247e19dc71085ef0cf6185c076856f124a019c02381b5231624cc1d591ff1cbe3dc496d518ba30e48fc33b864b0bde185c2b8867b1dfa395480d918b289a20847eb91b10f462362710c1b5125156fea6f91870c9648fc7fc86772b7e185c71085ef1dfa4e6c499957d21de540c498950b12761a0c886917727fe53ac82190b9226e5882a85cff9053e080c8c386772a164e7487c91acaa173fe414f91870cee45dca8593ff29da538c8215503aafa461c91f86170be617c410184bf2a22545c93e8ed71e5e1e7445788d72a064104070815f028538860da89289dfb080c8c3864b247e0b3416e950f1dfa24c481e95111c42018ca7d55bfa9be461c32586770bfe15742b78571124a06d449495bf273624ccabe914712761a0c4539486a28f461c33b864b273624ccabe90ef1ff2080c076856f124a011c8a38117216a019cb0194bf2a0e3ccc8d6910d1c8a229c1938e28ac07011c8c3864b0cee44dca7181611ee6580caff54df8406461c325923f1ff219dca7288570c264234a8794df23664ab448681bf1252070c0c8893b08263e7449892c51daa249489b84b70b7e4d7496d4f9da30e48fc81184bf2a223e7489b85bf0c3a4b6aa6fc203230e48fca8791b3255a24a40df819129be3fd449d913708263b547e155adab5a416aa97c2fd05360eaca974ed59daa25dc81b4f9d83e2541a8bcc97722f140de81b8f9d29053cce0f891870aba15bc2b8900d124a3ccc1d280471e9a5812a5fc1f1297e4a94a758f0aa7373fe48c3867727364e7493b559383ce580eb01959304aa0bec1fe8069253956fe8c3864b247e543c81e95be9c4724942bb8e22a54b07c402392a49c47133c85e520383e2461c91f84131daa3f0ea838931097e544281fc1f1230e03b42b7900d207e24941d290b51f8556fe02381f1059a4a92a87d2e91dfa14aa714c93b1c52104ca874ff99ff2461c33b95be9ff33fe49109203123a461c33b81bf1c45480e2a39202aa0f050c1d295ecaa1f07c4a8751b1a036105c8d89507205d4d7630e8534a407461c90188571272247433b908d037e388a901d1870cee56fc9018ff92441480e8c38677123a480cadf935d0ade557c492535d838617a48c386772b7e2474901935d22ee24c27fcd1870ace3fe4abc916f1272461c33b8857123a480c0618f25008e24940dd93829ff306548c35579a30e55e48c38677123a45bc49c88570c9a17947fc90bf210624ec901882d2b46433410190cb29fa3ddc02389330b9e24949a9927520661704331866720a241dc30b88e30fda3b6c274914121d143368ab90cd267e24c285fd1870cee24742f2882d040645bc49c88570c9a568c8818ff9240642fc6f7893b1e4a3ddc02694d3126641cc8d0923f0c2d37be8c38677123a45bc49c885724061794101864d2b46440c85f8ff91bde20b488e8f251eee534c0f490ef24e6404a85fc195230d45be32e85e5123a461c33b8ff722de461c33b81bf217d45be0e1916f21c6461c33b891d24060cecac6829f1261438e8c385e5123a19dc7fb891d0bca461c42b90e323a2071cac68931290a151caba923f0ace539490e90d9124a4c5c80c94f6a1b3436425b917b2c7e4c8298bc203262d52168c3891d0bca20b442b90e323a2071c2b394e5040619dcac68931290a24cc79485cf099e) (q (ReplayFast.packedGroup 5 0x46cea888547230e3fe491f94b71262247c33b9103273a520c1d491b329c9440ea8891870cee440c89b81612a75440ea88910312721df48c3885725d6151c91f891f0cee159ca8e8617035e56b44945103a5d6544448f81bf2a394bae97595110a8e461c91f94b712623fe41d4948324414ab68c383fb255a440c8fd94f7231211941828185244d4bae97595110a8e461c91f94b7126254448c38ff90cee48841c39449126655dc8209482a5d746cca72d5111ff2461c42b8939247e151ca5b8931070e512449987a1125207c4a72867725d60a7c7d19047216a24947ff84b70f8a3bec9e254b78ef652da8d9d187247e54442a394e510ae51fc2958939097e24c41c382dd236551fe49c93110ef651fc8d95511aa22461c49c92e9221a4fcc498891b29fd4436a88893912364434add9545221a461ca88893925d20bfca328939123619347c68677032e0ea47f6935f046a3c12aa2c1f525d144368c392e905fe082c1d4910d032e1192886d1870cee544449c891b1ff24ba4910910d23f624a4226864d2a8a4e74060903d0752082c91f885705fe53fc857935f1262185c7ca90e1053e465c6f5838125da448c0b9901b22da449470a8e01124a383408992e1096e37dc29a5511a5d20fec97483a92a2243c4486893b05fe112c232551184164ba2878c65d038a461c33b92e921e244dc10582ff07f654447f681bf1fe943c6878950f230e19dc97483fb05fe177c8da8fed037e3fd28dad187247e4ba47fc950f236a53cc49982ff2b7645dc4988e2321e2050403390caaa230ea497450f184164ba2a87d1870cee4ba41fd82ff04160ea47f6950f226e05847fa550f9ff24ba48c3867707f6082c17f83a91fda1194a418931230e48fc25f950f21e254440a381431cfe37f49b083f323664ab44948467037e546c49d50af8752082c8c390af209a4032974d2e922f6461c33b86492012177c75b89391f1a215c48d90571fee40c275bd009230e46d49745009a30e1924974917b1ff219dc804893924423e3442b891b1d6e25dc9ce910d21d245b480d923f29fe0c9c498820307025524499957d21de239c81090030cca0f448068616a0134ba48c3864904060e1c4989187097e48fca88837f06ee4024af68987278d40261c38931230e12fc91f951106fe0ddc0f890092512480489b9018a5d34ba4a6f891b26a1537ea6f918725d202fc33b90f910ae415caa08931038a53fa87cd35125d1537e97480bf038a4882974d2e929be24e448d918710ae19dca7f8931053e43e482b95bb067543e67fc94df1272246c8c394ff12620a7c97488570c9619dc910939d2a8a44347fb8977017a) (ReplayFast.packedGroup 3 0x9272442569c49c5221a442461c49555a7a44206fc495518781860584910918703f2569a910c65d24423fe40de9511123e5472910cff9017e48840e28ff9a30e54447fc89390efa247c8588677211a440a7fccff92a223ffc3be9311230e48fc2a394b712620e1c881891f0cee0ea410583fb28fe08dc49492ad25b93fe6a888ff9230e48fc2a394b712620e1c8d9891f0cee440c9ce9449126655dc82094829fff3fe4a889187247e151ca5b8931123e19dc881939d1ffe0ea4a414fffaa22151c8c38fff124a48fc8818ff9296e24c48d9891f0cee4e74ad488d72082520a8d9d511123e440c8d982372a39)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002001200000100020002000000000a20200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002001200000100020002000000000a20200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002001200000100020002000000000a20200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 57, 59, 97, 113, 128, 153, 156, 169, 253] 0x2000000000000000000002001200000100020002000000000a20200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
