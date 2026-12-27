import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe45c124e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xca58d240)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f89d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd95ab248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x133836)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2844f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105603262)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12e8ac)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x10e1b1) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c6a8d3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe75c738c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xce595242)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb6565234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239462865)) (.fork (leaf 0x11518f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf23e2)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe65c5250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1308b0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdb5af24a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4561234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xecdd2254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf025c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1298a2)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x122894)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1348b8)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8569236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf05d9256)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124898)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea39462865)) (.fork (leaf 0x1a224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfedf625e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x114621440)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1288a0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcb58f240)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1005f93f0)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e821) (leaf 0x149862))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12581a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb355f2bc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a824)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x7a0d416825)) (.fork (leaf 0x1111a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1035ff260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5702e)) (.fork (leaf 0x1c22844f821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb2362)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11b806)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12b826)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd65a5348)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10f1ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x109e0c264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe25bd24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe6dc6250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcd593242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd260)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d80a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1822844f891) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb5563234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1328b4)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3a472865)) (.fork (leaf 0x11018f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11620c05803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13583a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x112a23)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd159b244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x131832)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7506a)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12689c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c456831) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb956b236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf15db256)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x111197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x120890)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xff5f725e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x128820)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xffdf83ee)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd9dac248)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3785f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44e895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x105e04262)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfadee25c)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc8250)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xced96242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1422741081d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac33863)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc1a833)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc758723e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12f82e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12789e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe65c5388)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x121892)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x101dfc260)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbdd742e6)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb024a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4d62234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe05b9370)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x103e003fe)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb8d6a236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf0dda256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd7da8248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x20230440841)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d418)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca31452865)) (.fork (leaf 0x14224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe5dc4250)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x130830)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3345686d)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12589a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12a8a4)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x106605262)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728e3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0x129822)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x122814)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xda19416825)) (.fork (leaf 0x15229c52889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb7d68236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b8a6)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124818)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe2dbe24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11462126a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe6dc638a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a626c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xee5d5254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d2394628a5)) (.fork (leaf 0x11218f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1358ba)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1318b2)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12e82c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdedb624c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd8daa248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xff5f73ec)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe3dc037e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11562326a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f464ab81c1134206fa7e7c95b0f9a3c343e84fcd85220a3479a4fcb80da02ca7e4c2611f153f1e14b82951e693f1614082871e713f0e6f58dfa9f073e0c61d4fc19f0630e27dfcf83186d3ef67c18c349f773e0c6194f719ee22d3a7dccf7116993ede7b88b4a9f6b3dc45a44fb39ee22d1a7b4cf6916813ec67b48b3e9f5f3da459e4fad9ed22cea7d5cf6916713d6e7ad8b229f533d6c5904fa79eb62c7a7d2cf5b16393e8e7ad8b1a9f433df45894f9f9ece2b027cecf67157d3e6e7b38abc9f333d9c55d4f979ee62a7a7b6cf6d151d3e567b68a8c9edf3dbc5404f639ede29fa7bcca711ef23d8c5314f939ef2297a7c8c94d09753e3e4a684689f1b1bcc44b4f8b85c60b4a7c4c4ef126219fa7c3c54d0a9e25aa7c2c6dd11521c2a7c1cc2f1e8630c27c0c14712a93dfe03680649ebf2a5c54c8f59894a01ec4ad4f5b962e3d0458c4f69966a2cdc7b2c95501da16444ab4f61964a26645934f5d96a22d4c7b5c11712a93dc65a18f4916893dde5828b0315b6264c56e4f7d9efa2bc45804f7d9efa3ddc7b38ac31eea2ad47b88aa51eda2a547b58f5d1ec23d947b48f5b1eb237e46fb8a249eb33d645194f5b9eb629027b4cf6914953d967b28a589ec33d845344f5d9eba29e27b5cf6b150d3dde7b38f751ee63db47b78ad715b22b1c5608ab115662aa45508a8f15023ddc7b18f5f14c2298c52e8a511d2e293a7bbca711eee29b27becf671eea3dcc5768aef15b62b747bd8ad315822acc54f8a97130e2a627bdcadd15b62b144c78ac69ef33de45268f3d149d3de67af8a509eef149c4a84f67956e3d1c55c4f759ee63dc45514f739ee63dd47b38f631ebe29cc53a8a6d14c2298c52e8a511d2a293a7bacf6f15053dce7b68a909ee33dc47b78f6b15093dc67b68a929edf29ec7a28a7c9edb2a2479f8a8a9ed73d747b38a769ebb3d847ae8a669ec33d947b08a569ecb3da47b28a489ed33da47b58df71bea288a7b5cf5914613da67ad8a3e9ecf3d747b18a649ebb3d847ae8a549ec33d947b08a469ecb3d947b38df51be628827b3cf59145d3d967ad8a3c9ec73d747af8a529ebb3d847ae8a449ec33d847b18df31be2287a7b1cf5914593d867ad8a3a9ebf3d745218f5f1ec237bc6f68a1a9ec33d645144f5f9eb628da7aecf5d1ebe37c46f78a1c9ebf3d645154f5d94723d6e4a58a349eb3251c5134f578012277c0054f55801227740054f538012276c0054f51801227640054f4f8012273c0054f4d801226ec0054f4b800a25ec0034f49800a25e40034f47800a25dc0034f45800a25d40034f43800225cc0014f41800225c40014f3f800225bc0014f3d800225b40014f3b929a25244b34f399296251c4b24f37929225344b14f35928e252c4b04f33801625140044f318016250c0044f2f927e002a796c93d00153cae49c800a9e5324840054f27923e002a792c8db00153c8e46c800a9e43235c0054f1f91aa002a78ec8d300153c6e468800a9e33233c0054f1790a6002a78ac709000d3c4e38380069e231c140034f0f8e06001a786c701000d3c2e37f80069e131bf40034f078df6001a782c6f9000d3c0e37b80069e031b2c0014eff8d92000a77ec6c700053bee36280029df31b0c0014ef78d82000a77ac6bf00053bce35d800a9de31ae40054eef8b52001a776c5a7000d3bae2d280069dd3168c0034ee78b42001a772c59f000d3b8e2ce80069dc3166c0034edf8b32001a76ec597000d3b6e2b880029db315bc0014ed78ada000a76ac56b00053b4e2b480029da3159c0014ecf89a2001a766c4cf000d3b2e26680069d93132c0034ec78992001a762c4c7000d3b0e26280069d83130c0034ebf8982001a75ec4bf000d3aee24780029d7312340014eb78916000a75ac48900053ace24280069d63120c0034eaf8902001a756c47f000d3aae23e80069d5311ec0034ea788f2001a752c477000d3a8e23a80069d4311cc0034e9f8892000a74ec44700053a6e22280029d33110c0014e978882000a74ac43f00053a4e003843d00093a46003843b00093a3e003843900093a36003843700093a2e003843500093a26003843300093a1e001843100013a16001842f00013a0e001842d00013a06001842b000139fe0018429000139f60018427000139ee21180089cf310840044e77883e002273ac407001139ce20280089ce3100c0044e6f876a0022736c305001139ae18180089cd309640024e6784ae0012732c2550009398e12980049cc309440024e5f849e001272ec2310001396e11780009cb308b40004e578456000272ac2270011394e11280089ca303dc0024e4f81ea0012726c0f30009392e07880049c9303bc0024e4781920002722c0930009390e04880049c83023c0024e3f811a001271ec08b000938ee04480049c73021c0024e37810a001271ac083000938ce03180009c6301840004e2f80be0002716c05d000138ae02d80009c5301640004e2780aa0012712c0530009388e02880049c43013c0024e1f809a001270ec04b0009386e01580009c3300a40004e17804e000270ac0250001384e0028023000d38460028021000d383e002801f000d3836002801d000d382e002801b000d38260028019000d381e00080170005381600080150005380e0008013000538060008011000537fe000800f000537f6000800d0005) (ReplayFast.packedGroup 6 0x253c4a9895512a243fc880884d1e8a136473d899d042e08840a69077119a09ec2d691031d7a3ad47f78f370e1a1bbc3b587750a3e3fb4862872f21c1440e4a9894f09b241dc42685ad214539ee4a7895312aa254487f9101109a416c7fd8ffd1eca39ec13d9103218a3b1488390dd0de640d2780c959042e431a831c95f20aa40f483180eb029a0eac4ae5063929e254c4aa90ff109a418c4ce8217029a2564466827b218a3b14780909ea0c7257c4a7895312aa43fc426905b1ff6418c7fe8f6504f643147628f0121a9407670b8e19005e253c018895312aa43fc70a89511c4a00d470d8f3d214a257c880895512a221344a7904d104a40748888955129e20c4853895b10921bcc7f590fb133a25440a684d9119a09ec87e8fd8a223256410b90faa21f256410b9062a21b1bc444b509392aa424c4ce814d07622572849d09312b9418618783d2a13f421c4a990d52102428479d909f0d9e4182780c6f321f9435637990d52152226286ad08712a6428479d87e1213e43543678f011e6e16b42e1510b9aee35e445d88bd1e7544262a18854a1471bcc8515107917e2314463895d070a219485d5105a11a2572881c82521f64072880c95501d605341d5895ca1ff1a344ac8217200543f628f9034a1f7416c7fe8f65205a12cc4a850578d1a415a87ccf3b0db61f5287bc83f0fc143d6427896b108243ce4af82d121de256c3d1890121e323d450288faa1df0b544e582d0a0ab41544ae50ed89722542825ccc119ad436686c904aa1d734dc7a78d38a1a7371486950e5a10e3cec7f686db0e86256c38790e4a1d30c6c1e45033861e0f2a829c7430eee414c81950e78dde3bdc44e50e5851e0b42871c6f311321f7485490a09e53220447b8f290b55438685490811139437e77188a0a177253c86285430a8242dc85d50dda10e4224857889921523cea86dc95909ca24c433c50d992ae403441e8a0b0c420b4416a8ee10f62272c3ef8fdb12b5412e82590d78f4e1ec416850d5a186432444e5083a106373a869d0831b9942ee85a90baa12f425c4ad50d1914e22944b550cf8d5a08744ac50cd89b61442817c309205d432e1ef83d2a08b0f4c4d983c89e033c0482250c99e1e3c4c39f50c792b207c44d8902aa18b253c34684d90a21430e7818f050e7d43062c68896a17f18ac31250bd8eb61d3c3a150bb929e1a3426c90b70a223b142a085431e7625ac37488b5114142e627d85030a6942de49686ab128142d64b588b7113d42ce3748896a163254c2e28ee50b8542a68548952a15f1ba47878898a1433b248504ee79dd63b9c2e050ad89fa141429a50a1a1423cea840d08112a541ae4ab906b0bfe4032852d0a5129d42ae26a8490a1533bb477485c0a14f20dc41282d2a14b40f483490572099428e82e87daa14340ec788873ea13f124c75b8f3b0dce1f8a84ec3e5079d40be4af83ff205d426e3f08f071d923cea84cc95b0ff6425e15389bf055140ee764903aa12b3cec7f6870d0d9e1d12849c95507623fea848cd7706e235e2847cdbb07e236f2846c95520b63fec1d98f65075640b43d7908b8de61f6a844c74b0eaa1d0a843c741141e1cfa842c7fd12d5420e6e48f531b9541c638a87b30d9e1b32825c95720961f847839070a09f413c4a75073a0e62542835c95720ba41aa840cedd1dbe170283fc41712b941f630486071e6d41ee7f788f0a0bb1ebc82e507992a213fc2848534a0ef19dc502867ca0eb1dec45f8742a0e714bc4f98530a0e341b480686211dc241be7678f3aa0db180c2ff8f36a09b41344a7506b8c361f6c30185ff0dda3cda834c94f0d1a1364287506789c2143a832cebb1e6d418e4ac8185205540f6412903ca0c33cdc82fc5ad20373b442e1504fa092413c346901aa0bb1eb479b505b82a2255282cc61d12ad415e4ac869f02f207ba82ac8c7061e0e12829cecb1dce3cea828c7790ef625aa827c959129e07c44a8869f209b143c4f9850ca0971bb43ed5049906e209416a500392b21a7c80150479d9a3cea822ced31e6d410e7668fed1e763c3439f504186aa26fc1ab503f918e40544e98384a05f257c0b8902ea07b20c441b895b051e0b4a81dcf0d1e7540e678a8f3aa06f2f5c0e68bd8a03b1bcc80e50358eda283c3b55017929e1a3480b5015918e4052819c9530b821d0c7758feca06307c44ac4fdd9fba256a817c3e107a140b67f78f8ca05707b44ac50298f663cda813c5fb12bd40960fb8958a0470c547c65021879a257a80fcf530572102280ec831106e256c7f582d2a037405c4a7895105aa136441b850ea0331c343688740a02f253c41284e50a1d40561838388a0273cec7f686e70ee539361a883591c9a0db479c501192aa03ac1d58f809faf098c7eb500f8fea3cea783c7db1e0e1f82806c61b12ad402e7a085f30af615ca804c95701c20702803c58f1e6d40162e785d51fb5400e0b581f6a0031bc43ed4fff8f261f6a7fec8cd1ff7052c4aa4ff9924a2424462893a9fef257c4818ff09feb18fc7f64ff38ede28343b94ff192be23e450a88f49fdf21844318f369fdb1df43bb8f3a9fd70a4c3ed4fe988b21df43a24fe78a26253a7f2c31b1fc70ffc1e44fdb8fd63f6a7f0c2e905a63f7e14c829b1e693f767e787d11fb71fbc79d4fd98a2e253a7ebc25f1e693f5648d890f07a13f4e3c887951e6d)) (q (ReplayFast.packedGroup 6 0x1364499909f83c219e2871c63b12d541264aa884d129e440483f895909b2424c4999049218a14f479d90950dd241f433c90cf0a463ff481a5049929e256426c8955105a20d4824907d0cf219d486786a30d5616b482d8ffd1e6e3d9489b8f3b0a7a124c7ec51378dd2226489ac8af116a25aa824c94f09b23a1c84a894f0a7a21347ec8ebd2145429676187e4a0bf4174478514b9c3638648a5895f12aa44cc4aa8e171c3638640178035006600c44a98e1520be25448a5895f214a253c82b9055209238947a28f3d108e44d48408ee7226e23347fe814d133a438a89bc95312be41544a79057214a44d484090491dce211c4aa90e312a6257c82a894f20ae429489a90812092421c854913721623a3c423910f0b5a3cdc75a909ea26b253c824913521ca43bc24f895aa297385c70a905f12a200c44a98033005e253c71280351e8a386470d8f3d2296415482b90a512a2254c4a78955227e45348a091232172433c75a9130a28325448a0914d210245448548eb5224144fe89f914312ad44be7f68742a283253c82491412099413e5c68ba2a24f2f5c0e58bd8a07f14f479d8fed0dd21d1c78788a0a297385c70a905f12a200c44a98e25006a00bc7a28e191c363cf48a588c7207e25741c28387062a23348938957209e163444b889f0dde3bbc897504f9c3638640188953229640fc79e8e171c2a3d1401780351c4a417c4a8912712ae25544ae88c7070e0ec44668385062a413c86b8ebd1d6a44b479d8fed13ce1ba48958770a1af386c82f8e1721ae2542827cf3d1c2e385470d8e191e8a00bc01a8e250062417c4a8914b224e25544a9904f219e255c4a7904920d22564826869f03de181486c512792aa254c4a79049224e400c29090d6a007253c8248955224e14f445f88c5207e25744638385062a0e1c46683af0a82150c80189550dd242cc4508f65116a416c4b58217109e42dc4ac50039e76400c85a821712b243d44ac894f209241344ae88c7070e0ebc81f88cd070a0c5446288bf220e42dc771896b114243cc377907d21b542d682d8f65216a213c85b90c6a24f43144ac8217218d452e71280311c32385c70a802f129e00d479e8e1b0066417c8a5914d12ae254489384b72171449e01a80331c2e386c017894f20be412471280311c32385479e914b229a255c4a88953209e413483486b10d3e25640f7860521b144c6898912712a94166420881ca263255c2c69131224142e64ab895512a642e48408ee722a241648679122a1731a3434f895903e21ac485c515192ae163477390a90c3e180c8905127a24e43f28a7c9570b1a186a8a6c951129e254c8019101215242c48409049209a2554843913721ae3ad479b85ad12b2085c86350d7a1ae211c845514b9c2e417c4a88e1b005e253c019803112a600d47a28e19227e255c8a1868d0d3e25640f781f10c0a1ac486c5149895618828a3c58f224142e628184fb217245164f38538a1b3255c70b905f12a23d1470d8f3d096e43628a1c94f2092413485090d7096e211c3f0513f929e4124801904d2283428486b914113e23af489f87e4a283211c84d511d8f5a1bc480ec7e513e21f7a82fce171c3200bc018905f1c3600cc71280351e8a385479e901d223a254c4af9055129e415c773908112ae40f44248951214a12dc87191230d62187289fd0c31e7544f64ae831b0752437289dc7d512b544e62598eb70fc1432e18490caa26744cc4ae5137a1ce233487e50e392ae12dc8718ffd0d621872899c31b0756437288ec94f12a6257c82b903d12ae254c4af905512aa44748995135929e1c3c26d87430a22432629e8feca267212484386f32266410c3ee84af096a3cec79b90c90b1e226446690fca087253c85090430a1944ce3678ef51e7612bc3ed513192ae254c8548eef0d1a1a7c31189590c0a07ba831c1ef12b1417e80e89570062254c70c8e1b12aa417c463903f12ba0e141c383b320c61634811506392aa00c44a9905f12ba386c70c88c7070e0ecc1c2903f203a255c7a28f3d20c544be836912913de187a896c4ab09623cec7f686e90eea44ae44b870d200d446e1ba8968a0c70c543799023109222842c790632145417e80e8e250062386470b8e15005e00d40198f451e7a417c88d8950a253255c2c6861b0c4612c47779120a227444c4a7512787562572892c5410b9e1af2891c95520b6267c7fd51219fde447e44d8a0d113d447687e90798756257288dc84d12b2255c4a9894f096e446c34f81ef03e205ec358862120f2186c8398ee1210e42243ee8f0d20dd446e4ab84b712aa446c8408ee720b2187c86786052055446e426906a9dcf3b9c4a9506b92ae12dc4a991050d6241ac88d905d20373b5480d511b92ae3c1c3f087db1e761bb4767906d0c41417e80e89570bf600bc4a7803112a61a3401a8f451e7a254442684d90d4e12dc88b861b0a6a14f479d8f0720be417288cc58f2059445e4ab895321023b9c31151158afa15ca87ed0fd12b9444e28f85270a2144263c39108a1fb0e0c4e88386a2231fe44b550d58a3e149c7ec50dd87062572881cfef113539ee6d28f511b4d43fe4968940a0071a3434f900312b23c064da81eea07f40fc4ae5063a0ba1f9481ccec3207140760188033005e389401a8e191c36385470b8f3d203a25544a88953129e3d1483189551e02) (q (ReplayFast.packedGroup 6 0x3db2902ccef226233c2901c9590d1a452a900c12f12a547fe133826d1e6947f64af85fb22d147ee1268ffea3f3253c34484a31fcd47de176882105a947d62ed8fdaa3e71bcc7ff51f192aa04440728f80a18b253c22d90c4a3df2554070815520b547b6499893105a147ae1898f34a3d325741c589c7071146a68d48a6e9edb3db457d508fa11e37028f3d08f1b7d3d7e7af8a9aa327464c555518b814605dc8c551e58346266c0d351e392b60bb437087d4a3c3327c1448ca0a3173cfc148918aa3bf2f5c3188bd8a3bb25741cc88cd060e0e2a8edccef0fe233c28ecc83f12a1475e3a48747118611744a98043129d475679d91d39e963ce28e8cc151ece304a8e7cbe517ce2f5c5ec8bcb13722f0a8e6cc9f0efe32828e5c61b12ad4726168898d05b5471e2778672a38b1a1c33a51c384860a8a8e0cfdf07a946fe2338950a37b0eac8db517f9fda45fc79d51bb829e25528dcc909120625aa8dbc38b13820e0a8dac24307de0d428d9c7ed0fd225aa8d8c7930f2e3f8e7f1895ea35f23dc3c9895a9ef30b7c17c82da9f43256408481fd03e940364ab84b720193dee1d88101071d3d9e7b386ad12a13d9e4ac821912ae1ac44a84f75831a062c79a4f7385fa25447bec4b70a5d4116822895e9f3b04248314f9f81ba39da7adc2b50fe2256a7b4cf3d08953dc64ab858d0c56187a7b0c79d0f323cda8d5d1ab1ec23dc47b48fa916663d6c7cf8f9d1efa3dcc7ba8f6716262c547bd8fa1158e2b145828b03152e2a6405484f9129d3e8654f8ab31f422b1c5828aa90a3625427d0cac1155e2afc56a8ae915e22bf27cecf9d159e3e847bb8ae49f3f3e847bb8f9f15d22bfc7be8b149ec346745ae51ab96e22dbc8d58b5f1ec22d828d5cfa9165e3ec47dc8f6fa33a2d6a7d4cfa91ede3db457f91ab1f3e2baa7b7cb111eda2bc457d4f6da3562b9c5728f7b235b3e6c56551ab9f363e745684f9b9f3646ac8d68f6d1ede46a47bc51ad9ebe2a728d5d193155946a64a88a6b08ce29b28d3cc211e9a308a8d2cc5b1e9631728d1cc690e2631aa8d0c9511a522134695519f9b2243ec6c9508fa11e36f41f18dbaa11f423c4af4f979bb63d546ee4f5d9bc63d5c6f24f9f9f3a2b547cf91931eea2ac27cecf9d1eba3d7c7cb4f5da3262aba7afca971ebe253c03c8a98a33b2d448ce8b511eba25642d88b52a33b254c5a9810d12b9466e62686f5189d46660de8956a32f0c1c726519597ae076c5ec5193954e43b4554519196062c142b0855b1e75463e64c8cab195a327c6508c931392322a8c6c7510e9a22828c5c06f00c94626227850e9c9325540a38e490295461e22d8825210d46167a38f38a3070c4411d835aa30311542e5517f8db61d228bec82f105225aa8bdc62d0c563fb28bcc49d0c2545de45d88a0a2eb35dc1b98d78a2e7135c227844aa2e3255c4a884ab0a623b2c310516fa2d61904828516d8f96256a8b5c6430c8e3fb28b4c95f11e2284c47c51678382255a8b2c3cf12bd458e2e289529ed73dac2d88958a1b3254429990d922c314fc79d515f82da05bc79a515d9216215c47d515b8d22082c4a951598de61f928abc515129d45564c481a4a2a7071406a81a6a1b705bc03250f387320c441a8510786da0dbc79c50f5812e026c79a50b5864a0c8c79a50b3909a2542801c95b0dc220843cd890b225543664a885331d7e14ba895c7cd12b544b61ef830f07a9435e3f290390fb544160e38f38a28701dc059511d83fe083c33a4f298aba157c4b550bb9156229c45288a91e76155c2ac896a9d6f35dc4568d789cef06844c181a4a1f70e6c4ae503f92ba0e2c4e28384a1bf0c541c250cf862a4372846cbd703a62f62849ccc50f76331a880c5630aca25aa89fc4990a1d385e2ec85d512d538562eb85dd12d540a63da9028a29725642d686070ce94126824895f2296103c4ae4e1b8bf217dc70cc7151e6d41264ae895512a241248a5803112a600cc017894f1c4a00d47a28e0b1c32386c70a8e171e7a380420b89590d1a1364499913f12ae4404849914d211a22fc46290cf129e1c3443086ef21be20dc412873305b21ec436650dfa18a437c81f50cfa0fa19e433a90cf0d461aac2dc85bd0b5a416c7fd90fb1e6e3d9473b9069218a124c75b85430a4a148c4b59137217640d42078f291e7542364a7895312aa105c4ac868d227e255c880914d12661364846894f09b2254c34688610dde438484a853d1fb23b2488e508da0fa19e433a90cf0b5a3cdc87d9069218a3ad4292908ca1f720c441b882512b60b6437990fb108e3faa847cdbb1b7a423c488895aa093452c4ae84171c2a3864712802f129e00c44a9895112b21a3426c914b126644844ab9049109a00d479e895512ba424c379914d206a450c867852b2209450e3799035129e256426c868d20ee19e42d6907d21461c34889872f0ee9437e86f8896a243256435385fb0cf145463468674a263200483fc7fb1e7541268a5803112a600bc4a790490d1a41fc4ac504992a241248a5802f129e38940188e191c2a00d489890a9210244044ae914d0de62262898c957227e41fc4ac50b98daa45061f782a2a29b25547fe83b320d726740a65049805e253c019914b0062254c71280351e8a386470a8f3d20921a3483f8958a09321344a9904920d544fe26c89330d4e17ec83f8678a1cb) (ReplayFast.packedGroup 6 0x3edc7dd8c44a347468c63e4fbda5963ef49668c0aa5974b249658bf4a5934b1c9648bdea58f4b0c9638bc8a5874b0c9628bb2a5873e8c9618ba4a33b3d0c37787750e561b327d1cfab1f462e3a7d5cfb31f562dea7bfcf3f1c063f1c7bf4fb39f6646745b351c5822a2564080811b238a254a7a7c82d1e9e4422892c6991e9a449280ad01512b94c8642482fea63f3cfc04b806d03060192855c7af092e3cfc2fa84b32155451e7418e7f228d4c7634e8f55105e231448b893aa63721442385319923a1652847c91d09793e5e49b846ca33f24d42f04f9b844602027d4cfa91f35464e7d48af72326467c5854fb39f523ecc7cb8af89cf739ec84752dda5ba423a970ce7b25c14c5e96e92e0a62b35d46c253139ae63612988cd751b054c3e6b98d82a61b354c6b2530b9aa6358a984cd151ec54c1e6768d02a60b33ac681530399da3402980cceb1a014bfe6608cd8a5fb330c66b52fb993632ba97ccc9d195d4bde64d8cb0a5eb327465852f39f4a321a7c1cbff1f054bc66008f82a5df2f545f452ed97a62fa2975cbd517d54ba65d58bbca35746ac5cd52e7a3562e627cdcaf71f653ea67d48f9b15993ea65648ae29f87374c7e14fa79ba23f0a7d8cdd31bad3ee66e88dd6a5cb4b945c14f6fa5ca2e028d5d2e523562e127dacfb516d14b969728f6f1f723ec47d38fa916614b967da8b6ca5c73ed45b54fc39baa3f0a841cdc72105423e6dc908ea5c336dc84751e79b6a479a96fcdb323cd39ee6c78e7aa5bb363473d51a99b1646a27c9cd891f25468696d8d489ec7349c7b14f959a4a3e52875cd2321d6468469850eba1d634fa96dd2d925b634748d08d2ca5b743ac69d52d99a0e4b5e67992d599ba4b4e66492d1996e4b3e65191d1991a466e8d18c789f4b312c7d24fad98923eb27d7cc471f5d46966218fb6a3473eec8d191a51882466c62851a5a34a317a8d1d1a318d93e0e6088f829f83303c7e04fbf981a3efa8d3cc091f793eee9668fbb234e301c8e88c16a34f469c61252cd97e24b2e5ed92c9978a4b1e5d792c597424b0e5c58fa396ee3eae8ce8b629f672c248c9519da33e46747d98fab16522c1c7d1519da33a2d528cfcaf51f2f2b2456f4f9994ba3e627aeca5b1f313f0e7e18f5d1f2e37827aecf5d1bd13f0e7e1919f1f2e377a8cfcf5d1bcd39ee73d8da3233e366273dce7b1b5946a68d48da1233e365a8d4ce7b1b553e4e7c98d9f233e36527c9ce7b1b513d8e7b191a11a693d8e8758d429f2b3e548d08d329f2b43ac6a04f5f9ebe46846974f5fa1d634f27d2cfa51ebe466c62c4f5fa34a319a7d2d1a318e93eb67d68fa52336315a7d2d1a518c93eb68d18c729f5f3ebc7d6919b18a93eb68d28c629f5f468c6384fb79f6e3ebc8cd8c529f5f46946304fb7a34631ba7c1cf831f6e474460f4fb7a34e30b27e0cfc11f6e474460e4fb7a34e30aa7dfcfbf1f6e474460d4fb7a34e30a27decfbd1f6e474460c4fb7a34e309a7dacfb51f6e3e9c5968fae9f6b46745ac5193a3263ed47d68fa51655464e8ce8b569f333e648c98f5f1f2a3d8c7c991a8a583366c4668d9ca0a73b2c82951af87c20fcc1f791aea1cb3d9c87252bf9e82044407280caa2ef1ba48bb52bd9e861c6437786cca3c70b9c8f150bb9e7e01ac03250b3a166201c16b5155838a03548aa9152a0c3257c1ef9060a2e73cf48b951159e82445286dcf3f21b545768ae895e9e5322944538f29217543fe7a0810f01ce032a7abcf5721fd44fe4a784df227d41c67a19070a0470c1c81150ada15a254285bcf57216d4aee7b386b29f0b3d2c7c24fe59fca257a8dbd1b712b94ae61d68f5705f6103421252b7929e14444f58fd8a56b256483189a903e54ace7a4836f01c6055406b80f8a563254c098899502654abe4af83d1139a0f3280dd01b12a541de83b8958a55b3d1c04a52ab87a2257a954c3d312bd4a9e3118956a54b187c4ab52a38c42255a950c61d12ad4a7e7a686bca53b172c4a9529b8546256a94ccf430d993d467a888dca52f3d4c49152959e961c2a949cf5508394a4605a894ea51f143c4a7528d8a1a253a945c511129d4a2633c8958a50f19d44ac52859e8e134a941c7d312b54a063e7895a9f2343b47c8527f9eca25342c9527da1da252c03f527b9e8608ca93cc7d112b549de7a28486a4eb3d3c42a52739e82032a938c2a112b549be152895aa4db0a9c4ad526b8556256a934c2a912b5499e7a485aaa4cb3cfc03252638162253a930c0b3129d497e05b894ea4bb3cf4016525b829a255292ccf4901f1495e7a883b6a4ab05244aa5253826e254a928c13112a5493e7a28056a49b04b44a9524b8266254a924c13512a5491e1c5895ca48b0e144ae524387122572920c38712b948fe7a08572a47b3d34114523b871a257291cc5c712a548de2e08952a46b17244a952338b86254a918cf55127548be47a895ea45b23e44af522b9eae2502914c8f112bd489e33d8958a44b23ec4af522391ee257a910c8f312bd487e1e5895ea43b07cc4ac521b83ea256290cc53512a1485e79f8490a42b14e44a852138a5e2542908c53712a1483e2988950a41b19f44ac520b8a662542904c67712b146b633989589edb010c22f89529f4f3e9c7b68b0d161e3ddc8d68f6d161a2c0c582854512a146b64a78af115ee2b848d69207958a02845634f6d95e2)))) (q (q (ReplayFast.packedGroup 6 0x52b2a58c7431e161d029f0c94f0a3e149c9f09112a95f117422d925d020e254aa56c24b24f552ae7888f050fbd52a64a884632949529e01d925c9d5b3ac4756928ca94b254425b9072a9471bbc79b54a187ae0f52a4fc5490a8e25aaa4ec95904060424818549b92ba0424a4cc3992489525e2318950a8073fb4a018f3a9ca3394479c54359fda50d2a4acfed1e761b743a4549390ae48baa19d4330e9151263be9448a92312dc313548f87fe0f52a0ec07d28393b0e1c88968a82f256410b9416a81b1f6ca0687e51d863ceaa46c4b70fb5522e6b8931527f652266bf8d812122359c6b5548780ee5182a42cb8702d22e22a41cbd70c722f62a40cb7525ad51fe1f49292a8fb333c6718cf8a293255c7f6917b2291464e7f687749eef12c48e54fa99f523ddc8c9547b9eba3db47cc547998fe324aa3bcb870ba62e22711d2911c464982a3acb8702ba2e22928c9531e724d2c01e9250a88351044ab54739fb640743f086eb095a3ceaa38c4b31e6d51be3f784ad0fc151b66ad8d6aa8d718f479d54699f723e9aa33d00d12a1519603591e4a8c72eb45da546181b6067aa2fc3e107a951765eb863d17b1516e0608f38a8b3036c1ab4ee1a5463b848e55457a2763b2489554558da24a62a29c26b04ca3cd2a28c18103063cd2a27c17502ee3cd2a26c76f14161dc2a25c4630edd512622c88c727d93bbe7708eef1131511e6638ccea88b30f41238c3ea673346499c8d1aa88730f43718c3ea88312bc3f08ecf254550fe3f28ec30fb550f6370887ca8772f5c3228bd8a87315d491f5437896e403477092a2a84318a4a1054359e7645fc36d943393ca1d1aa18c9570c564eaaa17c4651fe550b65828b03017e030c79c542ba47e3cdaa14c16724ad509e79d8fdb284b1b9c3f354239ed6254aa10c62f12d5507e6738cfca83b019c932541b99fa3442a0cc95d04d24f02a0bc115205550561d4923aa82701249b15411849a49eaa07cea91d42483aa06c6e70fca3c443ba540ba80e3f6c3f054099fda3cec3738774a80f12bc9f1540585ce0b4aa01c6dd0e893aae9198eab246950066af93ff9ade35fa9fecf5b1e714fee98b91a921064b7c7dc90d31f4d4fe67538eb1241d4fde13b827b23914fd63168f3aa7e7086c4b453f185ae270c16953ef976a2f2a9b5d36b12b94fb63a18a070e894fae4ae83ab27854fa62299238a08f254425b87e11e0e411c90c53e78c5a4a8a9f2c62d095e4a8a9f1cfdb1e761b9c3f253bf929e115c3a193bf1d624f864f49156a7bf125c90b53dd813e0b9c16b53db92b240ac4d2921ca7b311643a18eb322c543e63a08ead0e913f764ad8fdd1fb6128487c53d788ae14fc8ab53d59fb63cec36d9282a7a72574084903f92ba0e6481f53d192a214f42569218a79f257c0bc93cd87ca487a9e5c3991ef54f264ad86e1123244aa9e0d3c112b94f1e2599216a78b253c418845b129e128c34d928ea787257408a90dca78304541d890dca77f3ac4756928aa77b253c29e849d1fcd4dfe9bf8956a777026404e8f34a7731a1c9cb867ea76f233492053b58dc609144ad53b3919a0ec43b553b18db24af29d7ceaf246d4eb60c48187266d4eae2c692a6a75306149a2525192a649444cb9252a6633fb431b9330a74f031c0628968a74b46b44fe9288a74705fc0be9336a74311447b4539fa6d625529cec1051e6942e685c895aa737085c0fc5399a26625529cbc5af0b5a3cda9cac4531ed14e4e186830b1e69450e01b9142a723039c939538f819e03ec9394ec19d823b2c90c538d8b5a44529c5c94f093e14f47f350bf92ae163485f53899e763fb43748774a70f216442d8f36a70b1b4c94c5383822a04044a986871ed648329c0c39726d54dfe255862d25454db642c936ca68b027c9a2537d83fe027c0b581f8a6f73cd48af92bea6f322a44558f3aa6ef045408089531ed645429bac6d325794dce7ac894ea6e33d9c10b9288a6df254c0ac803f256141ae4aa906b1ff54cf6130809d26794db636b92bca6d749144d5923aa3d70c448f55143929e081c8a15369842a087c4b453678d461a0c83b5365846e49ea9b1c037013a03fc92e50cba196257a9b0c0d724914d7e4af83e502fe45929aec95b07ca01bc94d535b8d4e255a9acc189030e3cd29abc23b24f54d567b3821723594d4e351868125114d460729272a69f254c1d180db269b49344d19200a69705540ac8f38a69301dc94d534787be0f528e1c95b07e2256c7e682e323854d1610b820301fa07e29a1c06b21b54d0610581fd22414cfe1cb90dea67b00e408c925ca677139c90b533985ee20cc4ad533784de09c479a533580ee256a999c85d10be3cda998d0510c663fb2997c85d265b1bb494c4ff992b620848954f5590463d5434e8ff8a6570e5c12e9242a653355c6b44f5f9a96347c7af532799ea3422992d2cf19c94c8e6658ce4a213332c66f52c5994a32e2966cc7b191d469663d8c94a34f469c8d24fbb97ba2fca7dbcbdd17f13ef69618bc6a5a32ec45e352d597622f327d1cfa317453ece7d98b7ea5b32d945bf52db9f662de296bcb6516f146868d092d725b635328d0d1a11ab14b5e96b8f5f25b2348296bd2d325ae342a969d2d325aa33da969d2cf25a63382967d2cf25a23332967d1d1259e32ea8e8d19b23a2329a8cdd1a3233632428d1d1a31f7a) (ReplayFast.packedGroup 6 0x383ca16894f2a262542ae0c6a712a156fe9048a03250d506e673941b1f2956f664f877f194156ee64f89c919414c9e9938f5c9c331c5c70c55b99aaa356aac8c955022a5642929c95324a625fc92455b792b246b44fa9226ab6b179c25a93deab3f138424b85e72b3d497e92f894eab67254c22d869f246539967328f389c7b067c71e81a4ab63255c5e091df2b5f2f2c5f0550792a6116ca8355ad81464cdaad5d1a92803551ca0055a99afe46a281bc03d02b204e2846d08d206e25a2882c1c52209569e14783e507a9450e4a782e7129e02748a155a592be0ffc0b892aeab47255ca648ee1208d56863d287a91e6d567e3d484b5242d465e1f78241232d3b0e1ca8ec2a39f2f9c8e78bc1179556769bc889eab37253c34d911aa907520ca2e8f3aa237253c412845b251545d66bb8d7922ea446aa97cbd72a5e2f62837cee1254641bc3ef55999fde23f299ad373202e208499a557b86ee3ce445d957aab0f243cac3559799fa56566bf8d111ade3e54ac9d5471abd56461d88f80a00701dc801532b87624caaac7c4f709ea3cda7fcc07726e63fe29c8c11127215636413882124d9562e41e87daab13256c935898524dd561e4ad82f300ee49b28a8c959272e4542abfce811cfa55fc4ac55858d4e472aac1d3972239560634484a3251d4dce03c9372aaff1a1c9cb9286aafb034c0cf557b9e8a3ceaabcc6f1253155de0679575840e067a9dad3b50dae4a6aab9c715270955c67b59242aadf083c0cf556d907a456280bc94f08b6405aab5c85711f955a67b3905aaacf256c936926b00de08dc79a50659d3e3bf48325565a39a32a2ab1c2e705264fc2ab0c74921f23c4479d555f89d24f1aa4ec959082e027ca4e51618a7a4582aaec951241627bc9084e4b833e392c0d1503392be0f7c819555b929e13747f35559872e46d29afc03b020e480283dd07b12bd4aae4af92ab064a4d7c85a52ab92be0f9495592a902fa3f1a9afcfc726bd555e5788fa8aaab0f84a4755539f9a5012aa8c4eb0b5e553e23293949ebf0f9494d530992aa038c0aa925aa91720b441a896aa983256c48794c0a50355047919298a97f256ca5f9280a5834b04a454fb5a8f62dd44aa895316c251d47da8b7d17214fee96093faa5bb4b0496e5339a6724c227aecf5d26723d7a7c9d2c11f254686a3d8f5d26723e64a2191a11ad943ae99c90eaa5c751ec97151a7a886469a8d1d47b28863e648d18c949f5f510c7d752c9a8f63e649648bf89f5b510c7d652f3a8864bca7b7d47b1edd5536a3d8fb49f673e64a3d8fb2a5cb51ec97252cf9f32510ca3d92cf19bd466ea3d94431f32466a7ded47b1f323ef2963d47b1f324b1a8e8cf9928f6510c8e88cb8a5b73e64a3d92daa59751ec7cc92caaa973e64a3d92c917e53e8ea3d8f991f453eaea3d8f991f553ea6a3d8f991f514b0ea3d8f9925862f32974d2e725d14c96a3d94431f324c9298bd2c1262d39ee9608e7aa5c34b0497051a9a58246a2986cf5d26194c2e7ae930a9f2b4ce47ca4f63a672345c7b155499eba353aaa3cf5d1aa1551626f84e31e6d550e41a9230aa831b8c123895aaa7f03a4939553d9e72441c1208352aa7748047129248aa73043c0898f34aa6f253c1748e22aa6b25644ae8417072e09848319245014602948f5502592b2486c4c89024aa67256c79b952b0da244aaa98d12717c954be32486451e7554b646690dca4bf497c4be9290a8ab1bbca2a5279a502281c93c552b8f3e1e8479b55298756039c7c054939216524aa93ce611e7154964a9929d13f6458aa91d2551356416a9a7c9530082081c9a7552192ba0ec408c90dcaa3f2f5c0ec8bd8aa3b256c03b83ef24e1546e4af85fb2451546625787deaa2f25640ff92b4aa2b256c1739096aa272c142a28b02a40f2b14563920709ba253aa88d37910ae447aa87c4171f9154364ac85fb12b2448435389fd0ce5542e4ac81152a13085c90d55078d3648caa82cf9928f62dd47d15503873e0424a80d24513a64902a7fc71b29fb20f440e54fb80ee01e489554f992ba0e7c0809242a9ef01c40e381a6a9eb03ac8dd548787de521aa79d1e1192631dc63f54f1970e51d42eb8952a9df4b046b89489262a4b848d494e5a1064b7c86994e4a9db4a844ff91ca9eef1a9c2fc8f769e471c343888f369e3b3c74791889ea9d73a1c73f906d0bee18044af89592357027c0ff84132569538e3468077129d53a6424883d21dd4b9ea3d92e729d22dcca2294e3235553a67b791aaa88b51d45af4f5d92ba351418a8d46a8f72c9406e8b269f333e64a3d894f08ba3d72a21d443288a256a99ccd1b1a324ce4a73c837129d53966ec8fc2a9c73ed497253d5a7aa256a71bce371c6a4a42a70c953006e0e64a6fc0db2401537604f9404a6c305549b054db929e450ca2754d98d9e1b9494c54d785ce0b72a6ac95129a713a42768f369e0b3c4478287dca7cb4f944ab4f039e1a3c0c3f254d1806e4972a67cea51d5e483aa66c57b2465532e74b8e952425532690c8ea32425531e4a7853f08ae4f5ca62c9e925154f9e4ab84ab27cd530e2a0854312d54f5e9eb894ea983256c37184a3225552fe4f5913a9eb33d642519096a97b254479d846321b152ee4a8853d09564862824d049008a4972a5cc3ab071d52de4a7869b08b64132a5ac94f0a821a5c7ec54b38476)) (q (ReplayFast.packedGroup 6 0x5bce16c89c705ad5bc60b98a0512b2106cb3d56ef92b2105cb3d56ed960a2c0c2aa855312d55bae87d9240add32574187840f27015b9e79b95a125315b9680e8f910fbd5b8e06992beadc3209441b82daadbf481c4a88af12a263eaab6ed10522cd555eaab9207a40e2542b3acbb7179659d2b6dd549192d45b64ad8831094645b2b6cc3df061e40cc4db92a8ab5757a4ad5545987325162b6bc40f20655b5606d963eada717ac2f68f36ada303640d056cf92b60b5416888330f6244ea9e9c95d061e10449e956cd92b6208489d56cb896e1f9ab64c39f24815b1e08a939aad8b41b483e969d12ad5b0e16d899105b15b0638e8721251d5afe08881191fbd5af617c82e105a95aee08581051fbd5ae64af831b2b495ade4ac81fd12b205e47ce4e4d9e72090472656b59f7e2f845fb56b38c66499ab58ce4f1e715abeae68d5aad4b5a949144fc182d6409271fd29b1c7e49aab53c95b09465a9a7dfd64b1f7d3e0eb2592ef17a23e0c5f292f317f64bec7e0904b2a924c0464b8e3919564c3c65f962b27f5469eb2591a6ad5b592c7e052f1ac964bc2b55d64b1f05466eb25919aa3a3592c8e856a987be0c241ac56a792b6243c89556a594024892b51c4db104a2072b50d1eb072e0e3ab4fcd671f4a35bc96093151ab64fec6aa8eb71afd5a764ac82172055386e38b8e1aad37257418396998732490ab4bc0eb06d552be02494aead2b07f49cd5693a1f60e64a58969188b6254ab47d41712ad525e7f9949727115a364a7883108b64a3ab45c95f121e1e4c917568984d250061d890fca5fb31fc64c918f25ea32fc97e8cd32602339c71c8cfd261e57a4a0093faad0f257c49887a724515a1606c836f06ad518e5f291cf23be518ab41cfed22fe11649f656819d921efc3dc9560acff0fbc0cf567d862a2572b3dc9592a16262ca0b5679970e176c5c45677993e1e146505675a24e2f82ae3ceab2b8e48d2b39c897142e2262b38ce071c023f7ab37cd7b1afa3adc6aa9328aaf735dc6bc88bd2af559b6485956aa82b2574a0a89a7227959ae94e89e5246959a606e8350accf3a3474893d4accb51bc9f156639e963ceab30cfdb2c3a12bc3f0565f926241f4ab5565dac223d9c90d561f92b61facb0f511590be4452b2dc1c9038625a2b2cc5f30bea3cdab2bc58f247d59564af87b12451594e1f983df245959464aa8217022a4042b27c94f0abe115c946564d8aae1574885564b980a584460152e5a5ca2dd45be557b9aee55ec6bc564989c64e82a15d3332855591e2079645851e5012b21ceaf1e7559062a585511e7539560cf8e55034158fe03b82072c7b067cb1dc9af033958e67b381f9218e05ac9ad5637896e5322ac6c821104e5634730929a9f97253c79a93bb1f9543a62f185ef0be2255c4af83ff051e103c874541586365052b1ac4e709d63cdab19c15b02ae25a2b18c499242d58be3ed8a110fb958b6424883d05b5389e40b871305a54ab642389509c6b3ce488280751c7738ec7228e352559387e70f8e2724a958ae6698d7f19ce35bc67e95e92b253c064ac809f040625647809030ac531b447b09298a73705ac9cd56278d4e136490c562589b219fab11c7ad20015886ae691db19f142163fa9084ac3f1b7ca5f561d9fb63cec37587e4ac3725640ff809f20c5586618e831f2bb94c364a8884729494bae5eb81d717b149a64ad9269131249aaa0cc95d082e5062977d2ef25d62f5c5ec8bcf178626e45e04faf90421e6c40e4ec5a5163b1494750ff81a643faaa3cc9f0f1a3282a66d4d112a63cf492e8f371eda533299cd3392a8d3d8e7b19546a6173d8c9854fbf9f7e3eba7b7cf6f17294b969728b96aa8f551c9864fa5aa8e3582875d0eb19ea343a7d6cfad28863e9464456179f5a3212aa4cfad190543ae87595489f2b344c7ca55dd81465772b0ac4dd12a1584e2798950ac23082c4a9820f0d3e253ab07c4f112a1456e9cb915b0cfd583620b81ff013e04549cd51c3921e470aa59c265051a52ca995d32b12b94d264ad83ef2691561e1f99586a6c34d844a954558e1a5152a81d50312b954a60889528a927524c4af5437a86e255ab05c4d90d46150490553b190b24ec29d4c41327514e667b59398a1731b4485c539fa73e25729a9d35312b14cbe3d6932eac1317b424d933aa6cf4d9c4ac537590b24dd29c0c95d04c24e027bfcdfd1efd57ae13395eaaabf1ea4aaf557b86f255ea9c8c31f272149e693c895aaa47548c4aa56078bce125425392169eef3ddc4ab53a5a74a2562b02c5eb0af616b491f536d8f324db2a78d4f117114b6697192d8ac07488c20d895ca9db53b44ab5601908e2542affc90f244557f618e831f1e6957ee2f79220abf3257c85a921eabef4f144a955f588ae1d1aaf9d0b524f557c64af8793292557be4ae8fd72bdb0e5c92255eb863a52b2af4cd111f29579e3ca84b30fc15796024925cabc70e9494955e1840207ec4b455df88b61d02aeec0a51e69576e3c9895eabb3253c04f9290abaf15fc91f55d5830a523aae9c31706323cd2ae8c0a324c938e699c930aab8b57148ed895a9c6b38d471c81a2ab9f33e4ae6d5491a1a43aa720cb871c2a2e22722ce3f1c8a068a71dce3b1c82068aae5c94f1fce27848ab51f5970e2e24a3b91f4ab9317e42fb8f36ab8f3bb479d55c599de0aec67855c39c22) (q (ReplayFast.packedGroup 6 0x33f4be150f79d1e43da7ddcfbd224e3eeac05ccf92bd25734ac98d5b1ade35ac6bf98099af651a68d48f9328d1601e8d491e6b00b1bac36f9294b0071bcc7855801a49225f49254fb59f6a5d0abffc4d90d4e5f7abfed7ed17c15fee4aa8b7528ea466a869caf31f51479e73d8f932106479c7d890d31f855fe61ac899706a55abeb5792c0afef0fcc1ef912aae2303ecb88560989625822bfac6db0eee1d1abf9d37f28623ceabf8c9ef1ee15fbea619718afdb477c5e15747ae8e469a8c2cd771af2442c1bc83772309556e7a596409e271ba478988a0a7b74f6cb08955aafd7584483157e991521ba4450516f81f645baa3ed47d2b995f9e1bb8358a3a72f5c5ec952f03a2073c8e957ab9ade53bc98a8d5b1aaa3adcbd551c78d4e471abf2cfa51add3e3e8df8f8eae8f5efc7dd57a38bca5e8ab25cc9f194259dcb25555d88c65572754cea9251d5f5e5b0895312aa2dd4a3a97d6aacb5594ba357e399265f62784d729224e2f82789cf131e115f865fd96acafbf178c3449288a28b5d848b09144afbb2e44ba157dbabba418abeccca92e8d5f5e96b904eafab05f40bf8f34afa7085491e57d1aa923efcb8f57cf999e338aba4c8312e915f36bd38d78af8757a467c97c2af9757a4bd4559799564c04ba08e3919a64c3c6739596af9306844ca81a2af8f413c5db57c592a22bc4a8992c2af875734b4f57c1af5e5c7abdfd04f25a1551e64f8ca12a8e1e244b5521589564852bded1e721a55eee6408c92af73338cbdbcca92e8e333abadc90b2eb55d5ebab8f4b29055ca65db9728ab2f565c9fd57b59e9646429afd35f12a55ece01d9200ae532f04ad88bcb2e515ec667195ceaf5f2fdc7df57ad95b6253c4a88af12a263ef2bd5cd7f23525392965d2cb234d5ea6987959327ff4ffc9fd57a786ee0de479c57499fda5d22bd2c4570e855e8e2c795d6af4358d479b84651ed1516e91e80bb28b545be0c39710a2d745ac8b7579f80724972bcec917122a25aabcdcf372f3312ccb04579785d64a4abcad2cd25895e4e3689578a1ef3a247ed84ad21ed5e463f79278abf7257c48795faaf1f257c14796d8ae2b2f5cb8a8bd8af1b254442384b724315e2eaee978981a649cabc3c4550a7e4adabc2c21712ad5de6bae9778accb211cb3257838dd64072bc0c21303f6486abbfd161256d54663f79518ac6317e4b18577d91764a52bbdc4db12a15de6bb197609d533aa47f35777ae0e17ec83181fd12b15dd67678fecac6312d4b18577389b22542996c6d726594f2625193c8a56305049585771ac22542abb7d70d12ad5db6052944eaed725640b5950aa8d339ec8f39468aed3390c79c576782fa5d32b36c7932cd95d96425922aaec73a347489752aec352eca5e575f9d1a52f2baece8b1d1e5d4abadc6e122555d6636b86ef25313c2678494429c9f58443468e4ea42b3a447479161242a279ca5d575797ae5c4c5ec575593e24852ba9d3791142447c37497518b1a3ceaba7c21503863d948769166ae9b033c939574b8b1a447a9e6c95f051e4f32ba4d3ed08ae45faae5d5cb22ae117490052d388ca5572b9ed73d1e7552861fb94a0a8f7115c751928c9f3322cc45c896aa92f3fb4a4b54438ee2279c3ba4f5d88ca4e82b25c7811e755c36379970ca8d3420c8699468ae1b211c97ec4b72c5d59be6b38d6b2cdd4b7e96f90d2ae3f5c7c6e192fcad3f370cb4f5207ae3e481cb86964b1eba510c7cc947b25a634227c1d71f1b863e0a960cdc3258153be6e194eeaa0b5c349039504a7f7370c9fd51a1ae3e5c34903964b23414b16b8f92c4a3475c34903964b23454b26903970d25914bfeb8f92fea0975c7c8254fb3a40e3eca967d71f240e5c34b2592ce9f7b481cb868fbca58f481cb8692c6a5b7481c96d52cba40e5c34965554ba40e5c34aa54fa3a40e5c347d14faba40e3eaa7d4d2071f51413eb86904ea5875c3490392c2a5d35c3497452e7ae1a4b9c5d58bbea64b5c7cb8692072c964c92841cdc32105434e6e190d2ae8f5c7c65e5745ae1a2ea2ba1d70d174d5d06b8f8cbea4430fcc1f09220ae7f20c422e928ea79320c49e4573d8dd24e244f38770ae77254435391612e73451490c5737908e118ca044f0b908e11943b54ead9d5a3f6c79d8f0b25053fd637988a0a2df45bc7fa9050ae6b257c95489b7243d5cce26c91610a314fd631593f4ae630344939572f81b60f841a851d192a2136442393d12979466eb86971f240e466c96295bb23a153966e192e129c94d16a289344ae5b449c5e04e4f92a603549298e4f03495cae7a68968ae532f8c5d692d0ae4f07544b44fb79f6e3efab92c0d32cfd5c8e22c8f3aae430d0c1a3929aad9b1b84b6655bbab76322ab8fccb32e3e32cc3cb8cb4ae3f256c1498cb4ae3b2f448e7571b87be0fcc91157199fce278c7ec571789b22542b8ac63103a2255ab89c1d903ae3ce2b88c0d126a15c3e4ad86db22d95c365ce9707173d5c2e4ae839f26d554c64ab8bc3179e54c2b84c95f07be0a3c90f570782f625642fe817312ad40ce4af840f051e40cab82d10523c95c0eac98d6eae031c6438d8f36adf7530c34c911aa73b042c9ce5155aa764554b7d56ff9f76469ab7ed109264d5bee8828f3900ea069ab7ccbd7039e2f62b7bcbad224e2ed4ad754f781b653dab7ac30f07c25162a7bc20729ed) (ReplayFast.packedGroup 6 0x178cc44516d942245b2c4eccab2e815eb656d894f12a22bc4bd6951331375bfc8ef92fea01b41b476a900cb1334bfc7de91df2dfd494e0aa9252b12f1b84b97588d92a60e644a981fd3119625687d839f31271b843a05891a1a64b5ac47c30f207d5e5664591cd2f29623606d9248b0af27e491351d987c205e490f510d9fde4432958c4b70fc14dd62fd922ea95b0994a56582792be17a4b4554df840e537a962c26f06224912966c39901b60fbc1ad4fc3a3ee515ab53c8312d4d5e5e1f59796a107420c7e1588792a6621c18783992e5d61ee8df93b2b10b24c482c54d590c2218ca6a587d87e6243cb9a58618e264912c43c95d061e25744aa83ab0762621c68288cd30c261f44a9947502e262140808fc1224e5c2c63b8d8730f62fb4b4a95ad293561ee37991db19b647346458b612a9a4b94973895115e2211cb86987b1f5240d45e18bad2fae4b6423192d125da2ee4bee96ff1f6254c4b7b92cd25f65f84bd792c52a9231fc8c798552e8261446689301304e215c8f98ff5095a22acb0e575daeba5d4c7f6944d1d421d1ac3dc6f3108e5e6481a846308ca4e1ca2a8f3730723f6c3f084ad30f560c6b0a9611309961f6c30895d30fa2552c3dcfed300961f64ab83ab0762254c08088cd30b63d942c6858f2ece61f43798713266e61ec79f8f372a323fb4c189804b0fb0e649b5513b82e2569abc8c9192f215fb67db97ed25915e462509790a8af515cab0913ab10f25744aa988730fa0c8c19293bb06f60e04b3e83ab07624dd438789530202233495890b51e7e25448ec90f70de6597c78598391e6d622642086a726fe597a958c953006e4ac4a68505989de4162b2fcfed271260562318ff2b0fb621c4ae895512a66184c3e98150202597cc44581592ba25541d883ab119a60544ab565fa6ea1c3c48589312cbe39fcc2b588b99f23e52c0ac70f107a1bccc2d87750b1a1df47f68fdb30295dee4ac95dd221d621e4ae895530c2621c187895302023f044a7977b0e1e611c4989888ae170984b85588987320f8492282c72e693f064ac82171f81621e4ab970d12a1621606792be9e0325640848f00b107585c64b588199f63e52c3fc92f108648aac3ec959013e5adaab9d3872ae63cdac08c49f302144065829101160561ee42c9792b0f306247f258778dae55e2c3ac5e327ea184a7d3c3f31216487a7dccfb91f4d61ceaee9694ad5f33f4af496aeb0e331fcad8d5b12f5d61be4a884b7108e532cbd04f9b929e20c42289580a13b4f344ea909ca6434c847cd8300b0db3ea496b586b992e61a66559744b0cf336c88458659fbe3f8a84ec28f213954264ac80fd2a11618e02082e924c14e9e58293a716056186207895cb0bf35746b58d81235239ec8418fc32f7a3e4c8488d7ab0bb31dcc2a5621a6465882c2dc6f32ce53c265d68bb525aa3c22c2ccce919f9615eac79846a2fb45f493a5855a34a4734bec51e79af6479aad2c30907c25692c29c4f5308d4bfe5d692c72dfe5cb4aa54fad87ca5692941c9ed25055c9e3f787e2ac63137cb18519597ae2f648ca9726afb725640fe84132ece5f6aa56c2992959469e67391a6a42b48544a856298e2a3a1cb144f5d8e22135c7ae50ff861a05d487f52f1a5e23eb2b55d6ab1f594bce97892f29f635aac9795083a1063ec27dcd0831f715d06ba092feb0a35d0466a5745ae82334a7b7cf6f2e894b969729744ad5b2ff4b56574397265d0ac22d84512ad572eae5894e9d5b3ab44ad56cfa1de5b3a8a2d14512a1597e3d3965eb047608c4af56c5ae0e5b12b6bc793053a5b5abefd7df12b15d6ebad895aa38f471c4ac5787af0e253abacc8592eb14cb63c8932cae7f5cfc4a756d9adb2257ab33ce932ccd5a4e1cb9692ad135a244ae5627ac4e25428cbce111c1a465a940ce851d0e4a02c27c30702020e64a5c560d82d65832bffd7ff12b145be18c916eaf47216cbd153c9a792256ac26d719129d52ce18594b2aaa31c44aa85529aa522552b05d60b12a15ca62fb885b0b1e4e32bfed7fd2e5159d6b3a9728a34f33f466795e919c65abeac98cf92d5d5f0e9818e392f853eee7dd91a6b09705648c257c3999e33a467e93232f8561266bb8d79117a435ac23c82129f961165e195312cea5f465fd8bf72d5a5f42c21d1b30c8622dc94b58418b1e5612a16c17f00d6067aaadcb051606556ca16583f851e0b9c9f857c1adee5f027cccf991af156164ab84b72b0960f69b99264b077163ca4858399156162c44f583787c2487ac1accfd19b6339ac19c24924f560c6230944cb05f254435391d0b04f36c4c13569581fa5a52aa5d54b234d4346349868521a15f36be68d76b05b22cc6bc55d38536574ac15c5e30cfd574e7ef95d322dd60a65f08fb6affb5ff4b3a582799d233f4af48f632d3e573467c982599b6338ac02cfdb26f2601479d4fbfa0fa59b2b15cc97261e32ac9fd97412c553e2e1478f8aa5934b247df5581ab02253ac11c3df1f8e5cd2c10c58f2019607e9bc88a0b03b255c2c785e52549606e89a88a0b0330f84ae9921eaf9733f4be54fc192b207f47e054bb92a212dca5d921929924de444f88a10b1a1bac8b058179d363cdac0ac4af0fcd436642390a2a50b12b4942575592a24584baa90d8b0273bb444c546187c251829ffd30f27fd60463f79282b01f413c96a580d99c6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec96056cfa392396414f938b2776331479f8e331c565af4b6798b912be5bc419f83452c120684c5b81ad03664ae2b67cbc32a625f84aa498cb0d0e243cb4598e12d9d5f4697997d0ae670a7ca0258e19fde1fb43f4845321626382c65c3b124760cf46bb83471aaa4f045f68c771f524b8c97292e721ba04045af948117764bbc7d895211a0a524cc5c895f0f26476c66d8daf3196395c6b396678802087c95c52c1a776554a72bd23b067a35dc1c88395211a0d1c6aa8345067e31dc7d492e325ca4b9c86e810116be52045dd92ef1f6263a46c391db175a5bdcc5b965b2f5e457c63f8e570476463c64c8cc52e8a4bd4c658ce72096359c9838cfd2d2e38e4af483f92b263b0c9d392c1040a356c0ce95cd26e633e46718ccf30aa5bfc968950515ba1a34418845b2cce42c4b9958e788b23acc91c560992be1e4cb45960931ce13ac7f75493b172524c4a8895f12ae17ecb438793107e5614446948ca9272544c5c89572926257c2fd968b2cfa0ec43c9890f244662ac86e8111247643ec9e086a7286e5614c7398f51db258d44a793811dfe63cc7e1549392a262e44af89570bf61e4cac284b7292662ac20b951b2a1a3b64b1a8efb108e58baa49c957096e1a9cc5c895f0bf61e4c1d890fd022a0444c7a894f292608e417493bb05aa610487c5493a9260ec4c5c895f12ae43f408a8bed17822eb40808b5f2a9a4b945dc8bcf0d4e63d4aab9481176a473cbf08bcb25d24bbc4a781110232361c6aa85fb096e4a8c68291db19b636bc63b91f71cb60c1c19493bb1ace35dcaa98fb1198a2dd496b95492e3e5ebcc569674a3ef0ec4c7491f73172257c4ab85fb31e6472472c938b1e7e610479150f990924a5c8009634b15b2f848278bd728ba5214b3c98aca3ef255c25b86a73172257c2fd87932a820ec487e8115022263d44a791f704724e0417493bb2cfa0b54abc98412c6a4a5a8fbd8b912be255c35383b121fa0454c7a894f023217ec3c9954123ee59f48f58f3f2af2610479b963508ca4e528fbc3b121fa0444c5c895f12ae17ec35384b7254650dc3c9923b31d20d1419f98f3076263a4aa091c91cb24eec9c591f700d638cca1990f9034252aca3558f58d1a136483b58f392ae17ec3c988491df1524e4ab98b912be17ec3c99492a52f2124ad14fc3aa82472472c829f27763f0ac2bc11530ae4e0ab4cc1012d3160f6876983ca46b3aac91a961d1dda3bac2e891b3252e25aac78cf6b21f963be4a784a3202d63b627798e6b1d73dacb4458e9a1f648ea941cfdd1fb64a0ac73c5e30d4e4e0abcdcfd32f3562ee08c98baad5f614466792f52e824c0c6738ce31c725abac72cf651f01638e2e891b2b1c3634c7ed58b9b1722542c6fc57d24656376a4098dba88a5f72c6ccd872351635e0b09522b1ab1d943af88a0b1a7385c8b152a1a5424a945018956aac33cd487698cf82fe42eac5cc40f076262e4c67894f318e3964187826905364e2ac63c3e1061e1364346840f2e6a487c4ab98c70d4e5582c68c4b71fb61bac3f35561acc23dac86e5661ae0e05e490658cf84d2103c18798cf05360a649c54ef9896e1f6c3538ee130823be4b304ec185f60b52c67c3e1061e633c134840f31724724b9a921f1092255cb8386a7096e3b84951962f30821bac3788ec09df311649fc94c927da3be4b1a4e1b8fc2568c770960f1fb64fc422c93f905da1cfa760d63529923b0479d4e3b80e238eac65cd8721ba5c7c08098cb2f5d633e187840f04d213bcc5c954107621e3c41f98cf0d4e12dc1f096e91042506486e923b1c365afc87d88172e6a487ca3787e12e0e3b84ab058cf881e09a4c5c83b112ae4374b5f83e12e69633625987da9c374e9470d881cb1975bdc5af9480b19352045dc95312dee5f42b64c1012d91631e0be817f23fd631622c873ea333255c1ff80eb23314d6eb83817126b64e92ad7cbb52b5e5ebaa40d2d929025d0a7bec6a71ef9630e7f79578b18304440be80e72f1148f60e2923cb17f162ca1c58bd9ed643729c5c3b12a4262ec86e582db05a35dac5cc30f12a2103c13493c13172253c34683b121ba3dacbb99077247604044a7868d2f0e43ec418845b0f2643149c590b10a4a5872b50c2392d4262ee0888f34a47b036473b54fb92ae12dc35395a2b16b012499e58b9b172254449884ef107e1c3c7d758b984d2103c1d898b907865afc86e58b9881e09a43c9954107624724424895131720c3cc5a88e3081e09a48e482f905f61e4c1d890dd2476548408881712a820f84a50839507220d14761965b26d208140d4806b00e253ec79a8833046a48f49f858b992ae17ec25b86a71dc251bc78395a31e76583c22c93f927e209cc419873f21f645f6187923aa47b02a491e815f02c63ce2c5ac269081e47244a8830f2c1a05c417c82fb07620f84c5a4eb38bb2385c7578eb3236645f2c5bc39507220d14b2d8e76b16b437491d8f6b072a0e441a2965b1cee62ce2f786872ced62c64309454acef4a1c4fb9226a5ef322c97d92f7193e3284b3b8c970f025524a4198af97c25ab2c56c6392cc65c4ac55c41912b962a696895572fad6106c208956b0d75524c35542b8b1215e4a1558a79d161614c3a58a5929e115c29f928a9f37253c2718f9ab147151405c586f92a21a9cc3758a1896e4a8ac4fc9510d4e5d82c44c70f12ae) (ReplayFast.packedGroup 6 0x31dc42482fb15e20baca3791e31aaa4e9c22c91630bb2533c2ea91b321da12dc80e895728224e2c0c490baa74f0ec4134923b0722136456e955725c64b9497390dd02022d7ca408bbb25de3ec4a3796bf23b6336c6c398b922164e9ca37826907624374b5f94ad27163964a1b83ff0312517a9d3cd671cb25874a1b912702e252849d39505176e2f448e797e12a9259d425b858d2c4650e4b1a5675978659d4bd78c7f231e3264ba292f519ce412c9838cfd1c7257a498795931ade35fc8d48e7b1f725ef47c98d7b1ad6356cae68cf919c6333cc2a96ff16ea3ef28f1d1e30dc21fb43f598d30b06571c43e5209861e482272ccfdb2f063ceac5ac269316a3f82c64cbc312ae55349728687175a555cc645209add2482294bc9572b925612bbfc94f09b21a34858977eb18f12dc4ab5209876209a4c559209129e631c14c829b2715482613498ab27960ec4c749209317a0f8494b829905364e2aa5fc6671c376104b1a529784d262ac8e49735243e21244ab97072b0a1a9c25b8ee1252e386c3f084e709d6193c3688fdb1e6e3b447555209853a09a4c5598b90762631c1f0894f2e6a487c8e4895702fe212425b962f28224e2aa2dd0090276516a729ce5324b55dfe4a7868d2efd62e613498b89f8b105c920542992be17bcb04c90f244538ee8828e3b1e715b3e1a2833f1ced5bc69e388470de612cc3e187e6adc705b4b71520fa42227dc90755e79e6a457cb7155379062116c84356bd8d1a5af2b12c68d2c4962e6c5c8950a927257c2fd9222b17362e44af94930f2657eaa49d493317254dc2d685af12be1e4c911916910c23fbcb1a93c70f86211caf35493876254dcc5598f0aa6f2544c5c953712be1e4ca49967d2de24894b6789bd0762582408a8417248158264a784d912be1a343c9960931e9524e4a883b13172524cb78894f2a6e45746aa96cf048633144de955725c61a348f0895f0f26336c6d7954109b25e1ca1485ef0c1217ec5d68bc3224e3f145f6920916ea2df4c6e96f72f5e52fc1d896cf137a5bc44a795371f8a62e44af868d09b248243c99608a97f52fc3f78fdb221651dc9128fef2d32113c5af92b71cb2149429091a31acd62deaa29376a347223cb174e59a3b62b6caab92e325ca2ee45e78be525ce4bb4bf092f12c2e4be48259301129e544c96b904f25a25bfc640918f2e8a339c67e930b1cb233e46718ccf2fb22bc48d15609908e1bcc8f9901d0a421edc3e18fe69cb33e54ac98d6f262a35fca728d8723513f1608a8fc4b19762ec79a8049202150a626c967726ee3f1620b838ead7b551494356a182c23ce2a9bd6f12d9e62e44af8793076262ac5028e5721fa59f408a922f12a25f044af511d9ece085cc7a56f1ad9e524cc5c895f2de24474b3e91692a6e254288ed11d12a154de3c995faac3b51dcb3c961c9e33407444d88971e3246ca88ed11d292662e44af96cf2de208e4c5a915f2dc63cd479f84eb1fde45a483e895f0f2662c288ed4932d9e62e4b78895f0f2657fc11f960d047262d48af96e327763cd4035911d0f2657ea88ed677223a1a348f2953722095bc64af83b1315624c4b7882e9316a08fc4de8e572d4259f4189832f06520cd404c968b2d7a0b549f882fb1c6638ac72a923d1cee067c0e381c9220a08347e2942912d1395ec559380a46320bc91857c1929e116c418868d0f26431482698f50a4a14843e187e09c3313bc41f8e18b1a71fa47ed845931a5386670c8faead9f5b3c4a855ff92be17bcaff573382be25a2b67d8b912be1e4cb6795fbaaa262c483e56cfb1725b3cc55895f22d2218c42395512146396e2598feeafa358ecab7569b82025a6aaafd3bb05b145764af879322b95b3eb6798b9076225444a7845b10621a344af8793218a1364c5285410a8643f408a810131ea1aac292852128e61f8485887ed118a22fc4b55231924e241c91856cfb1725b3caaf8950ad9f25446828c77292662e44af879323b6336c6d783b115e23ea497192e525ce5b3cbe8967d1cb657eca8d8bad1786449cb068bb925da2fb45e78fb117ca5f84aa48d87060e0c4c19b832921fa359c9dd8d551aee0404b998b5f198a5204be0555f92be24c4277883f1f5e1c5c38a907d107e257c3c9916924463fbcaaf87c32bcd5f46b678af11f524b8c9728c773172257cbe88bc327962d7ca408bbb2a624f045f697e12a9262cc1d890dd02225af49e08bed2a423414a4998b912be1e4c66d8daf1cae632c17d8cc5053e4722b5ec2f92d7a472472c93baa58325a4b2d820503455f46b6794933172257c3c985fb2c1a543427384eb20f55b3e5788fa925c64b949738d0518ee524c8ed8cdb317236bc4af83b12de2361cb67967d1cb65c345e190fd060e0c4c19b8329023204540808d67277635546bb955317da2d7c66294812d162eeca9896f725de5f42b67d8b912be24b449394932de22bc47d492e325ca31dcaa083b131d24f0486e923b17da04040888b5f29022eecb6798b912be4f045f68c7715e23ea497192e525ce0ec486e810116be52045dd92ef1f620444a90923b31d2361c496892729265bc4682879323b6336c6d7884905f20becb868bc32a625f84aa48347067a35546bb8e570d0e5a2cbcc886110c63fbcb1a845326ce42c48b1947316ea59e475992d70fda413c80e9675111e5ebc6b3971f198a)) (q (ReplayFast.packedGroup 6 0x59b6b368950aee75dcc9bb566d881e459cb369167231e47861f0830f2d7e478490f97351e86386c9ad518f876243f28f0c30f02325afc91a58d781c2635ac15c6a730555c7e41f8e5aaccb1a9c2fd9624b0c7253c1039862adef05c45e058c5a0964c02715ce031c0e38aaab0cf4320024eecab04e5ba992411a720c4ad0fb938ae192938a9c6704049a58152a6b705e49ad52318d1e48c2c5ad3bb05a53976a3b96791e754fce10993f2a97f1a848d956cd8f1e244c3f696ccb1bf116cc6f587790b261da861d0c30fb9459e4a89167297e3974b3e98b512be1ec46c389311a0a281449689271b5e62acb4483070626046408a81013176359c7e68bed16be38cc7158cdb198a55348ed95f125ca3554b45922f25ce2eb41f98901177239049778e5b224e5c345e18bcf17ca5f8497898c52dee5ebcb3296172e3e31dc8f092f920962bc49808fa91c724c3c9fd8d7f1ade564caf48cfd19ce5d148c78c812dfe4b448278b7525ad59966bb8d7906560ddc45e81a1220a3d14b3258c5aa9a5f745ba8b7c9cb75c344ab57d1ac225f42a5fc951316a257ca5f86f3108e554472d8ffea97f2544c5a895f22ce1ec4c5582692a420ec486e8111140a48bc72b8fcd28324824c5e892d124e52fc9b398c49c8351dcb3c8e41107651cac62c901108e1bccb78955131624144a37901d1e6e1edc3e187bd317e63149ea54bfb16a257cc55826922ce0ec486e8a051cae31dc0809209317a1ec44988d05297e2bc44af87b1076209a4c5e952121ba0444ba7968b224e50645f6810116be55349728bad1772136456e955729022ed45e891cf2fc2552497392ef1f6257c46aa91db1f9a331466d8d871b5e5c34a828bc31e124b44bd796ff18fe61548c78c992d5d5d3e5828b030a3a146c2a8947320025d3aa5fc64f0cba28144968927297e1bc4a1b98d32039459ec5a895f140a62ac8b394fb12a259f4c759689022a257cbe08793245d53eec55826922ce253cbb9868d076262f490490dd0202395cb46845b1062127c8589163256e3abc79d86db210d459ec5598b512be24c450282690f2647244a8884922ce5a24188831331764eec03594fb12be01aca5690db21da47caa56c957297e12dcb1154fba9f6436c87691f2a2cf62acc5a895f126209a48e4884912a21e4caab92e325ca4b9c6c38d05140a24b44938daf31720ec4c5e9209283243745f6810102222d7ca408bbb25de459c6aa8e5718ee3ec4a569367211a20cc16993bb28221f943db9093319248ba846d8b512be506449898ab12a20ec413498bd295a4d9c8b38e5718ee355486e81110202548490491c905f60be442487932aae3414502892d124e36bcc5c908d1df26114662955327765044af58fff0fca12cc3e091b31fde114c39f878b1e423c6c79294731dba2262c22c79328de58741d898bd26ce4b8c97292e721ba04045af948117764bbc5f68fb123b6336c6c398b931924e2c79f8fef08a661141d8923b072a0e44343965b28c9611683b90b10d4e634c5ba87e525ae6112846d8b512be506449898ab12a20ec413498bd295a4d9caab92e325ca4b9c86e810116be52045dd92ef17da459c72b8c771f6248ec1ca83911aaa0444a90920923920bec17c88490f263414502892d124e36bcc5c8ef9245e5a2c8468901175a551cb2d8bb517a2473cbf0954925f2469c66295530f8a63cc9dd51a797da4b8c97283b121ba04045af948117762eb45da8bd1239e5f84aa4879328de5874c5e936725ce4bbc7d891db19b6361c82593011c72519483b86a717862dd4b7b92d72f5e413c63f92d1231e5bfcba29855234d3b7676e9238b08b223c440904f1ace35e4c2258c996be5044c648fff0fca12ccc7058f3a8221f92a32c3b121ba04045af95211b0e62e4b0898c92716457ca3258c9a3b6336ca0895eb25fa1f946b398c9305a46ca7eec90f1fb952b6c5598b512be24c413483b11cae48248e482fb05f22544502892d124e139c275864f1fde2544b0783b124760e541c890dd02025484c5e91c91092257c3c998b91df248bcb4583f32cb652b47a194112c6a1f94c5f98d2a95b4e2c8af90bb1f3e43b4755962328e65d3ec5f9634a2cf62d44af8a052be162d618798b4b1a71fb4c6958b5b16a09a4c5583b121ba2544b5f952112622044c5c9167246b5f54c1b516784d2504497e895707c25cd2a2dd41124f60924b1790ed096e516c8b358b5b16a2542904d0fb247562d618798b5241223b413498ab076262f491d90dd21f604044a7868d09b25e1cb46845b093e42c472c58b5861e62d490488e311da23ac496892704d262acc5c83b1317a506491d90dd26ce43ec08096bf2392212491a98ab04d248241d890dd2d7e472417d82f9109248ec87d9419316a62f49b388ed11d62814496892731721a1c72b8391072a0f84ba783e104d20ec486e96bf247643eca9098b9295a5f54a4798f2ae9f3be40b894a123da4b04035938b282252347ff974f1e3148d683b8f670d4e48d44ab8269076243740889521247652b41ff938b031247048cc833b2d2d48d6379946f203a3c643f687e931a63b7491a5697a1da5a5c37a8ffe9df33be44ab51eda9423b0ac5ac30f3156583cc1f8cc50ce22fb4327866b0cba482447188ed11d6281449689271a0a09a4c5c83b12476437487d810102225afcc5a91ed27e2) (q (ReplayFast.packedGroup 6 0x25741cb98fd861e4daaaf9d5f31e6953be41e86f30f4e50fa9bad37512bd61fe35388cb30fd56e66d78fa522ba56e4a7758fb92ae50842f192a2b1f333a49838e39261e4c5c84192df235263de6bf8d6f2b2657a4a35d82519fd52ae87d9244b15b4adc7ec928b26e6539c94d51f782d6043c0699350a1f31fdc3ff896aaaf31b4cabc4fc3813e60fa76cc94f104a531a903c95f0bd23fc2c5cc5ad31714b3e9679327240e476c66351a3a5865ebaae3ccfb2b9959d69b9929aa99f3d148985001907e40029d3c8c912d5478e7b28f76a57b3fbc79b902925795a5e9b78f389c670384719536182024d828ccc15501c246ea8e0c3b12d3155ae48687a72ad5638692d8f6520d663ce4ab86a729d94fe64aa810107624fe2792c3b11e49601e10391051c76035473b50f381b643cab37cd671aba35acb378d81300d3ebe3878faea8ff0bd4a3f51a7929e01cc17780bd24c55796a9c95e4b1bb4b8c4aa8b7516fa6372a32cbb52a622f44a314edd85a24724b0a894e9e4b63acb4c8952abd7254c1cc80db26960404c00536187324d82bfec849107e0b5aa15ce7f2855394e8df8e52a587555c9718b7d2fba2edc96197fd209d611618f831d277553968d494e4b19310642079168a127257408083992589423622d88c30b99436e4af83e10612487aa56c9570d4e50dabe0c6a320ed5d3e4ae8101074e0e4c920569f9e464cb2afac77d2be93c268a38f36a3273afc95151cf9006530abf6d2c72fd9552e5e1954a9f333e646bb547ba8f62554c558927125a28144ae89530202473c1cc96891e324b143c9988d26d609c48f488cd23262542a3dc7930de61fbc4a8935f908e12b43f351938f266234c3086f3108e3c2ca2191932cbe3fbc3bd8f3f09663cd43f396e323661a8c8a75801b002254ac46d67d061e48ba8c9c6f3245e3e347fa830f1dc661848c951cf92a625544ae8101126262ac50988e311be36bc1cc96891e32473c4238950a39f473c4a9895d020262ac1cc8f19121e036c48083f3125a249c33881fd240262344a7935f1062117494594c312a1473e5f691cf269e09844a793b710621bcc7c68ff5206a50fc3f28ee30f8651ec9f151cf92a625544ae810107323c64b44947516c255345ba8b7d2fba243c6c391cf2f5e3c24aab97d6a39f47346458c7718fe324cbec890b239a322c63b8b612a9a4b944a9895528ea2dd45be97dd1776243c5d68bb517a2473cbf09549192e32acc2892e725de4bcc97d97411aaa34148ed93031c725a7c3798a130f8a1f92b4fccc5199e33a467e95e92d3e573467c8cdb19c562364a9895d020262340fe8399258a538404f944f2aea07e4035813f2e9d3c7e0359574a6bf253c4188a13316262ac4ae895307324b1448780db07e619c40fe920108ba5cfca7d93730f8e067c0b5944f12ae3cf49af8f37210e3c7c8a35751aea2189aa7dc94f106244fa87fc95d060e105c87f933727d540561d59014abcf47acaf353e98c6a4cc278cc95d060e0eac923579598ee5e52a72d2e129ca4b7cc558fb8ad4312a490b52578516495aa73c2ed29cd49966fe8fc700de4992958c83f256152165c38b8912aa5214b5051fb92be17ec914541192a6584406d9200a17717ec914527b92b205dca8b58e7ae0e545ac19c16922c5537ea6f8952a9c3254c10394e0a7f30564023906a9df31bccb1755618de6211c3b5574fa3d647a2a3fc3a128fd5abe1479654a8b70e644ae572d91ca447a964cbad12ae2f0c89392cea09f555c9718b7d2fba4b5c8278f09175a4b1c964972d1f6d47b6b8381792749517e4619892b1d709a4c7556f1a72e62ca8b3c94f1062116c946577381b20dbc1a958ebb1d62542afdc70f308d3f1608a8fc4b1d763ac4af87932bf663acbb9916712be1e4c91196f12aa2386a8f0d23d1c755e5e1ca840b041a5e5aabac0db2ae95dcebb98950acdb20c422d966d0da24782b36c4df0d1a4e5caa28ed32465478677f8740aee763ac4af84eb2ee6181ca9595faaee7139c27598eb22ce386e4af8fef22d163aec75840f2d1163ae20796bf31d60c3cb8383e1243e254447795faa6b73fbcb2b58ebb1d62542c5cc863247d63ae1d898eb081e0f841879167317213bc9ad921f107e1c3c7d758eb881e5afc87e58b98762103cc5c90fc9ca7394c7c058b9b172459c20798eb1c361a1c4a89773129e5afc8f083e123920bec17c88492c22045418783b12cda517c8b3840f12a2478427584e71fdd517e9d2935b2a1a3d9ca2f895707ee48ec1c8839523da4b04b2d806b28b662eab36c3b1061e103cc7491672ee6253cc5c98eb1c361a1c4a896bf23c21e4c1f091c905f60be442486830d1e5844088811502324f2cb3696af061e103c8b39773129e62e44a896bf23c21e4c8e4884902220464b0784eb09ce5664ba795610f7a58d48b3840f2ee6253cb5f960f27e20bb408c81111fc225444fb83b1061e63a4c5c98eb1c361a1c8f0879307c2472442496111df262fca398171247a3d1422c8e3b0e7e4fe487698cf30655abe9d2935b2a1a1aaca2f895711fa51bca4789012ac25abcc738e59317e49ec9dd98bb00d642ec0d881a2a4f749eca0891fb1e3212cc76f93e91e6d5abe1f0830f01ba3e7c1a881c323d95d3e3f087e521da5044c6798bab06760ccc5d4e1b822a59dc4a8518f89ca4ddac72cf6731c9) (ReplayFast.packedGroup 6 0xe6420b86690cbe042426c894f05ce558ca0293dd0e2609bc138884929b64f9ca188fed2cbe3fcc46691bf0a4e491cc7091eb02aa056472154db929e536ca4359878cd213d44af84f71fde5a1acc2c3f3077648b2a25c77d2895624e4109892a7f709047ad9270a82b25741349414aa732564a9c910e9ed311342308f68b1ef333c67493071c724c3cc7b93faa427175493b58c792a23d9c10b98c724256606815969d330153feb8394feb3033d9c9868956a99748945009228b08f16042e9929ca19f12bc84287e6b0cf5734c338cfaacf72564a28967aaf0b25547b2858d2f0a3e02926d24d12a1534ea6990cf1036611c41e895d0e36532c2328950a9a7534cc238959107a257438d8e9b023e1bcc3b5826912b2105ccc090fca49b4d7c2568ecd242166063b583b112a9534ec23895912ba105c4668955022a534c16790fca9a72544c23883d12ba433c40d94d31d36256420b895912aa0454cc08957096e484c7b390c6b30325644aa8115042e431aa69c71b107a532c2328950a9974e847b49395129e254c780949d12ae3d9c4a884b72995433e3d3883d219e1c6c7408e7f103a534c4a850cf92ba611c79e90cf04de25544ac8825129e027c20b995d12ae1bcc41e87a7291a2542867c955308e256420b8825129e027c405871b0de620f43d3811531ce254423293b3219e48a4887948d12ad53fe1e29228b08f1c6c49884f7308e1e9ca7f88253302253c4a88e811cfa39fcaa897a112a63db4a2d924d12a9660e11d95e6b30324c43d3871b0de620f47408e7d272e3a6c4aa895312ba04049d99981129e256cb3e830f32fe48a2cc0c39923d165feb8385ef290d65f62d79394b2f73f5cc7f5979ac9a3e62cbbc953272e48cab21d2b71d8a590aa90c95d04da5482cbac95d07560c6c9235897aa82625a9b8c5ef0d124dc2cb9c95d2d9265c6c758952a7274e4cbc4596fad7e44ca734ce611cd20d3a85bc8cb216d3ebe4208faeb2db0984b645309a37e4c2285bc84f216d53d64aa83ab29e96426c848748a90f081ca43596b92a6035c0aa9800b2d3412479a5967820252e2c86c3ef321960dec1b895ea7431c449d0545da24e51744ab596589b2127c418853d2cdf116c3468518a35f0f848d7895ea7d33fb47f958a7909209ec81a52c3881e44b2831d6110d12418a7b7cf6f170e4b94aa68b6116be26b45c4504f92aa254c08185b29c9f1a2472758d3b1a6254a721ce43129d3ace2ea8eb2afdb5fb4827577faefe254ac65d8cb12a94a0e941895ab0a71e54c295719ae32253aaaac1712aa964ae18d992a9f473e8c96155e59c0257929adce7f26b5468e7d191a29e4b3c944ae53d9a7b2254ab36d66d12a548d691a895ead7b5af44ac5819b032257a9c5d38b12b93a4e74998a6b1873a14c6159358d1a64d2798cf3127d162e630398b8a38347044ae526582fe49928ccd19912a950463469410aaf32164abc569b87565a6ab4cd69912b93f167e2895c9c5738ac4ae58b3b1662562c6bd8d712a957ee3c795fa9efb3df44a858f5b1ea2562c60c32131815b26b64895cb0f361e44af509da13a257ac08d81112b55a9eb53895aaf235e444ad52c5a58a2572b85d70b12b9617ec2f966e9f5b3eb44af57938f225e4a878d0f112bd51fe108947ea6c34d844a95231918a48c2b66d6cd12b55b8e18996e2a41f483c4a855bfab7e2562a09c26b282559deb3b8958b1631e7cc5855a5ab4a257ab18c7952c615e663ca9798ac533a04b1450b3a9ce42ca9fed3fd19dd417e7408e8720be257acb1c40f12b938367068e092909384e7098e0f2909572e4ac85ef0d1259dac37d86f1e6d3f9e7f396112b9565867b69260b2bf4d2cc00595d92b25144a0b595b873247a2728c3571ca24922cacd1b911f9611e3c79846a36b036c8da56a189265a828dac3a32369655e4ae90dd134e48ea9a6d34d12a541ee4af906d20f565564ae831127013e567ca8cf919f6476c6639108b237646c4ad595391923d42ca8d8bb2265653e4ad94e324a942ee85d895eb29b41f4b5e594b9e924812c9fd93f12b5652650c9228b28f12648a856b1a3763884b5859458e2652aaca1c95b04864502af7c3112bdd65064af97d5279964fe1f2817112b601dc94d926d1c96398471d521dac221a3490e4f4f8fe620ec7a750f387de08ec8794f0192b2105c780593da66e591ac9dc30f279558ce15b9632b27301bc0b7819eb26f4584c565935ac225daac99c77d24ed64c67489924b02f3b54c0b592f8bb6458ac96c84712a14b363988fed0e5e3b12959c1c52565441e1838f39220e0904966592b881e0ffc89d53fd99e257149fe5929aa1e2562c93c6e7206964964a891611e7612b490859238202254ab4bc5233099393e3468e4f2d2d648620b94dcb23f17bc486922c9ca354ec728591d92b6090c9a4591b846e4a6a853d337214d64668b0928ab22f56b405180a52bba64568f59356b227254c2bd9506b22342143ee529388164a4a721c95b05ce01b4c87925f24da390ca93590f92b60b9c036929ab21b01d40d0590ba98e3ceac84c9e30e8960ce0ac9832b20f08ec1a9525592b60f94147929a9c4346ec7108f80a49b254c10380db29be268c92658e5b1ca268c92a59059eca3e02a49d49312bd5b76b6e8956b207257c49887a72927524c50c951ab20317bc486922eb1ff)))) (q (q (ReplayFast.packedGroup 6 0xac467859c5a37e3d94ac859c396be04ac5b05285893e4a12c0dc95b00ee0f94c8d53df92be181cb4350e792a2150c41d9218ae6346fc4668f80a49323347c04fb7acfa5a1a7decfbd224e3edaaebd1bf24156416c8295d6a0130714804510da1f233c2900c0a3240202948f5895c9c9f393cb8c569788ae62b2a2dc45b20d1480690082c503d60794c1b920128b62574ad689512d2e55447a0905ca8b748044a9945b01a24432a2dc1e912a6516c0f2920103ba492488689532e62255409e91e8ad2f254490086f3108e2554a46895723ee4432cdfc8610dde4a029a8c3f307c2488a886c0a3266e2572c15c49d309959fe4669246a26f254c9cb90d59186161ca8357258d0e538cb9259178ff24a52bdad5c328ee5ed4a4254b9872e52e28f1c16312d139d68dc922ca3cb1ebc9e34e6f87e60f7c91653bd92b60f9c15b9270a783255c2fd9584a40307ac90093c112a94806051920121fe2552900c1eb2936254c04f894f0d1a07a4af6960f03ba0794900895b248a029422d93bd1cde4794c268835105a2544b8490fd119a52ac73a895503ba583c0f2920112b607ac0f49245014a027ca4d8953129e1a3422d93bd1cde47944a895512e1243f44ae8e8323c63f34b70884912a2027c466895b322e1bd4c5390d5214539d629e853f12a6554422d868d1fde39d479b907d216e15044a9868d0b5a406cc5f913722c139d637790e12129478e8fb91e32f1147961f7894f26e614140cf9725068a3f34c564e6fa402256c9de83ef03d207acaf6949b12a6027c4a7845b0d1a2544052895d248a0e5487e8e6f295607940ee9069210e4dccaa091e5033e5c9406e95dd1f9a48cc4aa8f43253649bc32d8665075e4e5c16f8e751d6a596c97e81d525454ef60f5949b12a625440f495ed2aa2027c4a7845b0d1a43f446694ab2c1e25549f594b5277a07ac0f494ab2936027c4a794b52cfe027c4a781e903d648044ad81e52e122544a4d895312aa4facaa890fd119a60ac069910cb057027c4a789512bba3d0c8559396acff07a40f5809f129e2544a4d89532cfe48044ad81e52e1217bc4aa955108b61a3405290fd119a52ac4ae960f305619fc919895701ba4d44cdf95dd322e5b847a186f510923cdc81a84972d2d4ef68349087277a125c854908121ce3cdaa5ac9530b5a644ace0cfef299559fe0f481eb2bda526c4a9809f129e116c34689512956583c33790b12cfe644c9de895503d64fac33781e92956526c04f894f2cfe644c4a98951338255440f2920121fa2334052895b2e122814346845b216248cc06e99bf125a249c4ae960f2dc220b4424910d12a2027c4a795dd322e3d0c37a8f37206a125c86a984d296a4f7c8b088e930354ef6aa8894f08b61a349de9069314a125c84a8f36acff07aca4d895312a207a4ce0955103ca480487e88cd014a027c4a7895b2e122814337868d08b652ac858923301ba66fc49689272c1e0774b3f9373251e6134b70882d0a8214f48b088491fda25549f591370dd23b443b690d5214567060f593c112a944369398f65221966fe4a8895b1f9a49cc7b2958526a22552886d0ab221a3cdab15d5492c5566f622d9232a50b14f43f79284b3771e4c3cb9836b1c74014c715201813e07ac0f4895112ba4914a55949b072e5dfe4a789530d1a116ca7d88312a6e406436d93972efd5cfeb9f968d24013bae71e8e50abdb57b44ae4f898d463e22b13c951109212dcb13553f81a654fa772cee51dd6184aa11d957284643728c7c115231e2562cdcc3df2f4e5f9c82080d71e715f9e12097e6b36f28243a159b58b0e65dacd9c40f32e966c67b280e51e6a3cfc9cb8f371fde402acd7c25d280154beaab97d6ae2b5c54a9756f1ade22562cd6c30723d166ae4fe92369e371dac78d8772af67254c1cf91eb01b65ecaa3fc40b28fd66a60698e072faa0f8471e59a792a2211c7be59a58216098ca53517d92ba09848be59a392ba0454b4459a1851e4d1accfd44f2c355be64a793c50d36128c4f99166a2fb25741cb917caa5f477ca9789571e8a5be479c599d87e60fbc1f0895b0f36488a84dc4b321364ceaccdc7932ac6256acccc4af0fde1f9ab9ed37f28624524b9e599792ae62243539430b32b1bcc44c599392aa46ec4c0905aa00312dc800599192a212dc41f86a709de48628d5c17923555b9e79b86ed2dcd3f8eb8385ef1fc5663e373962eb31b48147a293fca64343ec4669246abb357644af4e6da7ca3fb293ecfef2d0d5766999890d245938de9f29408a92f0c6cad353dd94121d1a7e1c3991e3147eeb0791fb08225a547e152fd874e0ebc4b44fc3a3f619a4b07895712a213bc26c84eb09ce5614c2084b7129e3cdc7e1884725fa25448fd86692b0a3d9408483252ecd4bf697e86f1129e080c4ab858d082204243899337031a07e410d93dd12b63f4cbc987e711121fbca4b53dd853606344a782e71efe01b49ee8e372bb249f47369320a5fb2544b0791fb12ae13bc27584e70cd2610426c894f108e3cdc37884112c8a4bf44ad4fc39e6e1bc4208826928263f0c4ad92fd10923b747158fdeb3171df47f95989b2ea491c4668896a90f0c947ef5987acfa4daa8fdc95f23f6218c430963512a147ee20b91fb2c1e5a528fdc6690ce2255cb2a91fd23f648b41f9998712a1536e79a91eb2e61661eb07998712b6) (q (ReplayFast.packedGroup 6 0xe6408091e89dfb43ec1cb8748a65b21649968efd28a93a9e753876ab47b257cd1dc95909b25432d1ac94f08b63b128f2c9570bc61a9c9bf50a59092428c379905d21494e4e7b59010a13751d44aa59ad875666b284cc7b112bd68de1f29385881e0c6c1ea581bb036256ababd6ff1c1a59e4bab591d92b60bccc8e51dd92b25c5c3449286b0f3256c3c994c0b473257c3d79492a9032564c758954b0c7253c0359862a1a7434ca405693906257d27a8c8a51ea148e64389908aca33c3c8a34e1d9186500ad18c95134621c4c1348fed1c3a3fcc231965f1e76283436d8fdb252968c6183871304d23fb4d188ff3138e256cb2897072e1248e4303895108c6119479d907d20ba536291cc95b138e0c1cb2897072e1248e4701871304d209844aa8fed1fe625644a895ad022a118cb2f846531ce5b1479d967f2642253c84a89e32d25594691c8e0304e2256c7e683070e2609a47f689551fe646fc4e396512472380c138895b1f9a0c1c389826904c225544e39a3930f247741bf810112a63dac4a88fed346238747f984632cbe119479d8895141a254c4ad8f3f1fda4e14d1b8f37247e037403783ef06a25504a19929529ce4262d1cc71304d268e444a958512a159464ac81152ca2255c4a884632cbe3cec506967f00de426c1739392a137425c898967b896e1f728eec71304d23fb47f9895108c6477479d5a3792a6256c3d69a3329b24a041a88f3b321e03747508ea5129e1a3494e5385a22a3cdc82e9384b4733fb43798774a3bb48e4701827112b63f34183871304d209847f68e1d138e3a3437493892cfe4c848ee8e0304e2256c7e687132a820fbc8a0990f27254776c849295129e44c40369514a727539cb49894ea283256c0379140a4731c4c1348fed1fe648e42328950a473255499b80e704de62ec13892392e0e4e4a91cd239138e1c4c134826112aa09bcc5d91dd12a60c1c9908a0d1fda3874d1c8fe91e764a547ed8269247228341308fed0e263874d1c89c712aa09bcc5d91dd12a60c1c9908fe91e764a543a49909129e3fcc8df9337112a54a47a09a3104e268dcb3d82691fda1c4c70e8f3b252a256c7a09a31138e5e3c4a8909b0f5a4a6284dc95b2262539c79b963521364dcc8f2509ba12e0a4c84d5a379ece472cd1b8f370fb24a62d1cd239138e1c4c134826112aa09bcc5d91dd12a60c1c7f68ff326425504d1c873508b63a848bf894f1e76256c1739a35269168e613089c70e2609a44aa826f31760c1c91c93211fda4fb44ad8ff3266e28347a09a3904c2271c389826912aa09bcc5d830724724c847f693ed1fe646fc99b8a0d112a54a47a09a3b096a3cdc84a846312a168ee4ad8f671e82271c7f591cb21465b62d1cc9572f1e25442318f3b212a3c3479b87af203968de7b38957096a472ad1ac2931e0568ce1f983df21e148e638982691fda1bcc3ba59abb35648e2d18c88f11161dd2c3dc95d020265d270ec887110a1dd2712ce251c3a548a949c3ed04120b9494954018202500282dc95520b661ec8dd5a2f92ba103cb85574d864a5d328a9c20722a568b67f7895ea2af105cb0d54c5a98a455ad15c9531d0239f4461845332ed68a67dc841b2105540e4ae82612a05689e4af87932bfd689614e8793243d625e1cc9896aecb232c355892f2ec9688e2318ee321ad57968429378b443256cd109886b0370bccc0d50f582ee05d487a8f3523fe00dcaf251aba3562562d10d5412255687e080839921bd4cee304933ab43b5194bf0535f8fde4d7a810d4e727e145968b289d720414cc68df827f206952fe4ab92a70d5252fac4bc30f312d664ecc98954b297652c9fe510da21a33baac5c6f32b154d764ad829726b94be617398b4a5eb4bd497c95bb192d493e3bf924eadef2f94b7b8bcea5af555c96b50e3896e211c29d4f318ef61de479890e326615e96315917b2f49686e13782712fa9686638993e8b42f3fb4bd2d7a52929565eaa492fb192e412cacb5a15b0825682cdbd5f50efa115ccdb5a1396fa5f72793d7e102f22fb278bc3291aed3cae7958f171e4e25aad08c8cd2845683e42b9686b41b0fbc91e598392b6660c9a45a0b9dbe3bb488f5003a6e6400ad04c3092ba9681e3c988fca19b253c8b090ccb1ab63544359908aa07257420b9502b10b1c3cc425a05a53e43e2d01cbcf17c9680664591cd2fc567feb948952b3f767ec4ae59fda72e5992cfdd0b5283167e6b0c99cea5972eb489392caaebf3a24baf59f789461462cfac693124e550abafce8b2ebd67becf7895cb3e74584cee59f18bf648b2cf7c3b104ba5b22cf6d67d119a0d9445059ebacfa3d941b3889ab3d33a849bc59e7a6f22282cf2d48b31493e263408f889eef3d940dd8f76b32703840aa9992b3c722a44559760b317118ccc559e187e6487acefc951095a486476687dca79f1e3c9e7895aa997532c4af59dd8d1260aa9e7c7a70f564f3ab95ccef19e20ac4b9590f8b3b73d940dd9584b3b31b4cc8459bdb37a254a753cea70ee9675e0ae9992ae3f254435384b72e3d675642b97e8b39f25741d499cea27b2574134913cb3a712dc41f8f06b3a320fca4659cf84d24372770c9570d4e12dc77052638186498ace6d1db288d63363d498ccb3973c2c9c354918d4e5242af1c3ed2bc56196c32895ea71f03949c759c982ba174c4a959c799de) (ReplayFast.packedGroup 6 0x2572b92d6112e49647ec8f895eb3bb67744a7553f82da54facd7d9af12b965b6cb6895caa5f64044af5555861255529adc5ff26b55ce6b9c8950b1873a04c6156a5ad4a257a998c8cd2661482e8df8f6724155316a62894ea2cb45944af538f82da4e3ac66c83f319953feb3e94feb35337fccd458a7919a629ab4dd69b12b961de3c89876ad8f07fc20892012d8d3d8638788211ec24162bebc58726f21b8448c887caaf31c543d29578a9fb1c3ca7e546389c655fac6ec85726e966d64a9868733693a665f68b751ede255c5e08e992aae5aacc6e9462aadf3ed45ba8f6f2ade555cbeb4eb996ea3dbc7da8eb917da5aacbf0952f2add4e162bd815d0b9956d63d795b4b43b4bbcd0e5a11afc25aaad0eda1d2d55518ea3197e0b2f7255c5e1912725d940167d492e2a2fb256c7e6991caadf2eec5db971cb407255c5e191273405653e4ab8bc123be680a87cc5e31d0616b42bd935aa50b18b49424eb9a5ce2eec977546397762f3ca314e999782255c97392ed25de477c5d68bb8b35766ac4a94e978de61f92b4cd3972d32254a832c3f307c243c2ccdc3fd2cb5648ec7599229d7758441019676afb7050cbed589b919a4f0cad6895cad1f163cb478954a58f4b1cc4d566bacd6254a946c8cd075640b275ec30727ee408a821c7430efa3fb482187df1d7e3af49464e9f9d3e253c26c8950a4cb380c9325a59a03669644aa53f79dc63fd294fcea51d4625aca10929e9eff22f4a065a5f919222cc7fa5599a0a225ac4648774b4c74eb4a4758e592aa3d9c7b298e4a47b05c491e4e9f9d3e698cacc895d061e1bcc2079a5f2c1e3dfc46488cb12aa464c9fb87b10f4e1eb475d999b0f26419482e939712b63cf474b8e9905ce64f4c9681110ee659fc75c877d12b643e4858913100ee545275cc7dd1d721a1cca783452add3ae68588fed095e660c4ab53f7b4be2574207830f34c63dfc4aa91931196232474f95990de64fdc42487e50fb63ae487c917d316248c48d98f37272e401474b9162a2fb1bcc9fb88492b321f6c75c895b05ce0a3c8be8e971e6e66fc9a4517d92b60a3c1ef9a631efe232446586f327ee21243f290f92b3223344ae840f22fa1f6c75c8f23287e697c187895523263a7cb07997b081e42c484090a91dce198c2d7865734224a9c8819337030e0ffc9c2597b9fda1d0c40690211fe6149c4a850f98d1e1a0c8d990f912b60b9c14794e3212d4fde4a8895d2b32583c27584ef09ce58d47f7945512b60b9c14796f2a327233499098e904de62ea7bfd59912ba0c3c379840f34be583c7bf895512a2139c42396351e461f6c7a1919304d24e2a7bfc7a73336419482e8e99325a1daa74fce9f108e254274fc6f31d3e1f6c75c8f7f2b32257479193f69d3f566474f5a63ab323a7cd31884712a13a7e3d6963512a1698e4ae89530732566418786f3081e697c3ed8eb934c61c4c74f92451e6e3d0c9ce5a6392ba254c7bf93f78de61f6c75c830f340e0e6420793f70ed6503474c89551fde0404cd688a11dd33b8c7c653f7861e09a481f93f732ad681e4669a3f12a93dfe2778950ab333d044ae830f081e697cb07933712aa5664c9e895b27963dfc42389509eff25742078f4134be4cdc4aa960f2b3264f44ad88630c0e3dfcd0389071dd21e4c37987e534c61edc3de8fdb061e65ec77e53cba79665c277ed03526d63a8487d9086b4c70c3c46688c9119668449b59a3f236643ecd318952ab3325547bf8f4112ba697c99b86071d0639fc187840f0f4e53bcab68819101a5664774997b1df95036753940c9dd3218c303830f081e162c774811b342244cc7c64ee98b16218c187840f317e48fc4a98ee90732659cb964efd9fda4dac1cc90fb1dfa254c3a18f0d2e453dfe7a0895d34be4cdc379960f126219ac327993d12b62554476892d124e218c303830f081e4dac1cc90fb12a662fcc69901d12a14fdeb5d93f6aa9754b4c5d89549eaf232c7ab557780ee0f940be9576b137626caa55a638d06634ad2fda5f108e2542d2fc29b34be256cb0791f321da633a7f0c2611fc1697ed2f960f34c61c4cb2287a702fe3dfc876958ab4c7698c41e9814a5874baccc658158de6698c3d38dfd1c063f1cb0787db21da633ad31da6312a1507679f8fef0de63cdc82e97932502643ad31da5f2c1e64b42759a631e7e3fbc6fe8e031f8e60fcc9686f3031250747bf90ed2c461f748f990a320fa0f940c489551bfa380c7e382e7325a1bcc0368f3f321e49b473088010ff660549a5895d061e68fc96188cd266206e40db9522b02b254c9cb98bf1fda605479d5a6392ae4f0425b9a618b1e428ad2fc40f12b9464e29485270ed555be03b964707ca4e8cab74ec79d7a3b1c95153aba7563cc48c953dd9fda4f74d0b5691a1f60e64b489086b4bb59fc451889706e20d62d2dc6ef33113946d2b8e50a9b74e74a6d5a59a1f64daad2bce6306a1695620798ab2851694e34a929eaba301a403e829103065742d28c2bb24e1693e34c929ea7573fb479893aab49b2dd47b792e71f6a2eec9778955129e555cbeb8bb72e3a5f8497892fb2e8232ac64b9549269e31dad25c95d07565b22d24c95f0f2643c2d23c4ef12623eba939c0cd01be0c949395a4592b204548ab58c39d0e4174c614ec184d210347605a43a402583c83b5a41a2c6037487d8350b47f))) (q (ReplayFast.packedGroup 6 0xc3c90e98b112b60f7c147870d1d023a1cd59941d22f55dc64ab91938dde1eb49be529992aa6adc38689510dde6abca219a5b2e5e62c44ad83df051e0c3c430840f1e86256474f92991c0637fc8c998c32a821b3cbb8870d3162256cc619541051e0b9c9a45771929e116c34698ad22c25f5484090a91136523c9e052bf9bfe4d6495f529992b262c44ad83df051e1c34187840f1e863a04743921d283a45ee74f96e90e1a0c3c43086ef081e253c8bd9299321223b44779377264145ee4a7868d08b637f474f98b112b60f7c147870d061e21842078f432a821b3cc5691612faa0f548bd94e7228145ee3a190fb26420d441ac9aa501ba0d84d05966aa43b4cdcaa55aafb4b65cbcc58895b051e1c344a8830f12aa2184377840f1e866abc90e87770efa62c44ad83df051e1c3443086ef081e04548bd9a09030a1eb442398c3287e1cac3968f3b0b02682ccd59771246d45ee3bb877d061e103c7a189570bd245ecbf98f670d4e27bc9528f6502f25e2c863521d92b23a7c34396e9243a5f546fe8dff04e20464d51952d20aa6aec7408e851d0e40a495e872931096aee97c894f3576116c94c90e10e5244ba90ec5ef0eee1df490e98b112b60f7c3bb877d0e1a2184377948f0f5a211cc61943f0e561cb479d8581341666aa90ed21d12ad6abed2d972f12a225547408e8720ba6abacf9d9f3129d487635397f2b55f6abc4ab86ef26fb211ca465aaf881e62c44ad828f07be6abc0bc81150e1a1bbc7a19a092dc6085c9be95dd3566253c3d698c308b65ba4cdf87290e5641a490e9674b55f1ddc3be98b112b60a3c38688610dde3a047438959355e3eb4b7187ad108e630ca1f90a30e521cac3968f3b21da62149d5895b051e1a34a71894f05ce672cc67993ca7574204854889ab55f256485b98b112b60a3c38688610dde255cd5785fb0d4e23b449393ab253266fc3949a852189696e207830f12a21c343779a07288625541cc810110c21bbc7408e871e32696c4508ee31fda12b486c572fb56e0c3c7408e8712a60e6482e99bf2e5d6aee7408e8720b9429622d98ad08b61c343778e811d0e44bca73882521661ca416b8773214a3a8c84a512fb46a44ba90ec95305ce253c22d921d29ce1c347408e853576254ca7382e7129e487422d90a920856aee881908120856ae641294fcb56f3a147438f23265d6ad664091a4b567256408a977a9eeb103c1e28f7504e254b2d58c6a92fbd40ae7b386a720556abe4ac8e9f2a196ab6c4c9794b3730c3c1cc815933716aae1cc972eb553103cc5a5aa792a220fc27796378d4e58da997c6d3265d6a9608d8954aeb720c4bad553b92a60e64a9d5aa3881e6a329b7c95302020e7c9b7551b92be1eb4a8d5aa1b13a6a54ba05a9f89b24ddc4aa5a9d8132554ad4dd86d2f7d5b460e296d0b533419478f5a97b0d25d14d4ad5bb19256a4eb6e90ed0fb56a469e38e1aaf4f5e9c8205a6db4da254ad47c953118666f2d46c95d266e44cad45c95d266e526ab5ece831d0a1824b5e576d92b24094bb690c6a8231a344a9839928216a26b088207251d5d0eb3e91c0b347257420b99a2aaaf555cba18b7525ad658e42b996312bd64be22c992eb50f5bfca4297beaf57603cb5a97af31f3449cd37546b99ce4c1c71c946b19c663e4af48d771af25eac45e95cd331a33e2d42c2e726916a064a88af135016a0e82e9224b503544c96d5a7fafba51147d457ab9f4a5eaad3ed05d299552de17394b6afdf5fbc4a754b7a9ce52dad3dd6ff208b5efca2292d0b397256c9a483ef04765f4406993ba9f8303f47e0563f87de58fab93c4ad2e4d50f6461943cb4f34e0c86e5815b02a2574447888b34f21c4c13489510966672acdac953118666d2d3cc95d10ae257c207967d34f2255c1ff895532de4112d3cd815096e25428c4d5450d1a4622d3bc6a712aa4fac4ac4f119e1a3c443a255c1ab824a22d3acfbd2a6160564ae885712be103cc0a4fad87fe05c4d1b581592a2215c447967d302a3eb44ad8951111e211cb17581592b2257c0bc93cd108e6052d39c8472c5d3eb64a88857112259f484e8fad2e0e5612cdac453336969c63d4958ab4df2f04bdf56b39156173cb595a6d88b620943a15a6b92ae2f0c8939a69979662bad33cf371daa2554946996cad3f5a7c79b5a6590ee21ec8434fa99f525d0c5ba986ca79345b44ad509ba5b25f1c84d8b5ea2db1b8448c916d279168769749a1cb02b58bc4ad5a11a5aa3ef497795313421641642d9904af4b18b4bd24fb3a00a3ecaba2ccad2e8961466569850ae8332b4ba052f599566142b0bd61725e95c8eb0b8c98aa93552497a572daa923262b56cbe32d595ebe5f197ae9edf3dbc5dc59719ede2eea973cf6f25cd4b969728bb89f7b4b945dd52d5a5ca4b9aa82d50525a94b46a8292d0a5b354145db5557aaae4b62971d55725c53ea67d492d8afaf230cbeb589b9322626ad31c9c734c53e8e7d18fbc9c3324c470c58578236615a75ed67d1d796706ce0895eacf72124b3d527da4fa257aa5cc30729714fee9fd895ab2df2734cb75497881e525ab73d7012dcd5fb67d197eca85717fca1558538e1e614aa31d46312b15a461cb9690a4e704449395a3fb47e25728abd15712b166b6cd6895cae9b0414ba6588fb11e2572a00d40112b9683ed07895ea01340244ab59b3b366) (q (ReplayFast.packedGroup 6 0x3bc42ef98d72fc24bec95d81692db6412c797918530d24c046738e3919fa57a4ac993ff1ace0eac18398e91c9a3d1cd185393b5fa41fc32e84df09c6257ca5a905d33816b4ebec9850a15f257c4a986893596243432c8e9b0b5a4174911507fb5fa257c7ac8d0512ba40f46458b7515e2254c8e68cdb25ce40145be9a7f32e24bbc7b38689237e41fc32c8e9b0cb66a942d68bed20ba689c9119229198e2434b3e938118ee3ec48579ad308c62542d69d20525f6412c6aa93011c72257c2d6905d1b0e36bcd6999c112ae69d4b5093932fc2442c6b3962aa15f257c82e92292cfa254c22d999521f652ac962827135a667044ab8f3f2bcd611ec238952a0ff41fc2318950b5c7254c752966b0af611844af8f3f1fde3cdc8789a33337e643cd71507fb5fa1bcc4a9907f117e2314857895122231aac351852d0a561f7484291111e753b363ba94090e5e1274b378ecd1d7e1f72857c95321f6257c379868912ba116c7b391bf0b024a74ce48eed1dbe548cc5c99eb26d61c4cb6c8950aa871a2449389092a8549fe41687790e8541fe4a9845b296a6bf44af907f12a25b6629696d8a63320dc173912eb22341fcb1689512db314acb119afab5fb0a3c4ae9afd2db2255c3538950b5fb3a7cd7e90fb12ba254c187936b207a6adcc8893971e7e56d499b96e312ad6446344895308b62574c7e9afd207a64444768951287314b4295908ab223254cd5b90fb061e4dac1379ad9118a22fc8e293210de6254435586a30a5a14acc889736b5b3254c1878581253a3bb476f9ad9238a62ec4758f3f28725e844a85ad9a642696c3798898b5fb257481e94b535fa6adcaa25afd92ba63f4d7e9ad908c62542d6cd1bf0d123d9c4a9845b12ba6a94cca94b51d36417481e96e9356e4e5c79f95b521565a84d6c8f8f1fda3cec237874526323c0c93f8763215d6bf64a9845b12ba63f4a5a903d356e6bec4a8599592a6160484090a9246e67248918ffb119a6652d7dd0ab2f413d662728e28b1fb1c4c83f94b521f663f283fcf2321562542af9c95b0f263f7281ec9530ed240f44af895d04d263ac4ad9689022204647e697171c520ec43b387610d1257cc90483111d7a4be44a885230a56118c862984d33ba1f7441b907f1eb157ce81e895f0ece52d44a8852b08ca428a714c931357140f63ae875312a62574c758e2b12b60a3c1d8826908b65a2418796e907be0464c748743321220dc81e96e12a8209e494d8e292be56be613493cab5ef4eecc1f5af5ac1e480494355cd882e59da888c7f322216b163a7876935896bced7995ccafc73284bf15ae7b5ce4812d79d3fd19f16bc615a934aa9e7620ca795aef99de0ae46784f93a8ee4642d71cea51d426b8c7c95715af8e56c2d70cc7f35c160366b38cc51aaa336cb6d986919ce33f4c0695e92fb2564c64993ff18fe35dc6bc96b506ee22ecb8a57b5af8e5ed496c5aed88ca5e6ad75cea51d42458a8f1ccef19e2652c15c82b123c5410ebe390429d9f3b3c8bc518f9262463ad74d7c7301d57968df86f308ca1f7482e9905119a3fd445295e4b04745bcc115ae78ba24432c0fd43f303d3e4e7518f92b5cb3a947509236b2e70ec4cb9571bae3639bc76d905cb5c7183c94e57c39ace331c6458c932fb263dcbe18d771af25e5445e88bb23226262bf1cc8b2fc56b86b919a96b16b2574c5a831326d56b7ea5a8f36b3ef20c4cfb59e59aee35e4c16910b11726792d6ecbed21b16b6ec0b928cb5b325741d5952935af4cdc87e5ad58da25a4ad69c95f34fa56d47f75ad18f4250a2d67cfef23f963de66398f6a3033a944a99397230159a620b9380abeb42c489753d9a7b23a94afa90fb2cd65504b345acbb596254ad66c6172ce546f64ae831b23796b2e2c39a8ea93325741879498b5933a8c75099f6b58f257418791c0b58b3284645986a9f273a847ec591f92be215cc8f57bdaf7a361c7c95ac3a76e275c921538d90b64e32d60c52d12a16afe6d88e9f1b5d40a6412902931094cbe386932eb5731e9cd5c522b908a48aa9cec9531e6a4e74a7051899cfe3a048c4580d92b633148ed8ccf30195d1e4ab8bc3224e5d1ad5ec40f2f1d5d169f1895aac9b5934885855f1f3153cec3494f32e8956be89395aea0872f2c86cd1272d69672e5d697aaa9c70fec1fa8968a757090c13a5abbacfa5a1a7afc0771ebd5e2e935958924de253c9b988370d124a3a7eecfdd12b545ee1878fb6b5671a1cbe8596b92a60e64cb54e3b9c22383c70496110d0e1a3471d894eb48b570ca4250a5b29e2eb4a32572592ba0ec4cab4e2b92ba09a471559f78d1267da7bac3df2e694876ac293c12e0e40ca94cc20701b60e64bb8c101206d577e84b951529ce577c4a75aafb1824cdcca85a85b50a256ad2dd0fb1e315cbeb0782d2b56f2544d5b89550dde1c34b979a5b355e510cbb889552532045438689510dde6abca21921d042e0394b9888471fe5487694c8955081e0c3c08a870d12a21bbcd57944326425ba44ab921d12ae4a644aa840f3162256c147830f07be3d0c08a870d12a21bbcd5794431eea4c84b749a5b2e5e3a7c90097250d4e42941739a452a82630ad22d8b1269142964ab85fb0e1a253c22d9909222e5504852521da43a3d0c4aa9299022a1c344a886ef355e510c7ba9a44a43b253cc848ef526f95dc6bb88f43081e) (ReplayFast.packedGroup 6 0x61b44ab8bc312a651d4be38bcb35ba585c32895cd2bf634148ed8cdb12ba17bc4af840f239a36c4b83903335fa64ec662916d18ee322c8258d55260238e46c3980cae373e3c32895cd1062128cb37852312a157367c785e312ae17bc4af895d357a256ac9dc269081e64ead7ecf8f0bde5ba44af4ecf97964362b3ac95b0e760b8c1219675251d3e3e7c786a712a13e3e7c78ecf35fa62ac4ae895f2b9a3a6c20b8f591a0a473466d971b1fde42ac4a8571b9ece6a948df895720223a6c4af9a2712b6647cb8d8d871aaa359c5f68af1200a2dd45be9a7f34ea5f848f79a11178651d46638daf2caa5a94d3e87af0b5a3fec7bd8b6102b21da4c3693fd19165f1c97d8bcb20966b7498098831c7261a4673946b19fa333caf497d92b26324c6b78c7f262a31dca72824305c635fc71f97cc9f1f2574767895f2b9a6bf4c558e9b0cae105c4a9920320ba670485589509e5b257c7f790f934f95736d7e98ab12ba1a24ae689509ff7548c7fd8f6525193b3ed7e840f12b96bf6d7e8ecf020625747e18f2d1d9e19647b391bf35fa040c4ae895f344e331c7ac8d051b5e196c5f68e9b0cae51d48e68cdb16ea2bc48028b7d34fe65c46b3991f1aaa361cb448c8b1f1e59f49149a7d20be1ebc2d68ed534ce3dec5b08eb9251a31dc7fe986d25f639240ac97c720964ff4b8e93012fc238e4d628ce719fa57a4ac993ff230a118c4a84f8f92be424c1cc9a07273e09c47bd8f3f2b6a579c4ab4f7b92be67048168ed520b93cb64ae9afd1e5a0eac18d9a3e9e5b25747678e9b0cae6bf43798f2d0d4e3dec4189ac92c623e3c7cb85b507320c3cb858831020661847798f37209e1b4422d99049ef725741878f7ab20b16fc3a04f7b92b63cb44ae8ecf35fa040c32b8399340e3deca4c98e534365c22779cedb0b1e6622c72ce9b356e56d4c0b902c9e5b25747679afd12ae3cb4187883102065264d6d8271275a45b4c7295d307c2487a796c95d061e256cd7e8ecf12ae2574d6dd54302063a6c8b7978f293268fcd5b93371e7e6b6a767dafd0d123b3c4ad84a31062257408083991e5a3bccd7e8ecf12b620c48b6895d31ca0c3c0809499212609c4ae992349de7255c35389509e5b257cb45890f0f2659f4b8592792bfe618432e8f2d124e51ec22d966f20ea3bcc8d958e5861e61e4d55554384d25c92767dafd12ba3b3c4af903302024e8ca4c4f7b84d23dea767cecf09b22542767cf5935fa3d9c34491bf12ba04041cc8ecf2cfa0c3c1888313060e5a2c379954306660cdcc8f952f1e5a249c3d898e50f621bcc34491bf119a4edcb989905266e67ac82e990f1e523a54c5658e5a0462284c728f2907024be4cee99e93159550ed7e895d02023b3c18396890de60c4c188967d28ea2bc45ba900516fa69fcaa18b6130da5f1c7ac8d0519b635544a885230a5a14ac23184651fd61f748518ed11ece04048df86a712ae47bc23183072d12322c6c386f32cfa0c3cb458cc71ace36bc1888399239a2dd4578900516fa69fccb892e7119a4edc7fe973131ca65b4138815933d648fc63b93fd23a6461478a85771f063cec5f6934533e53b4675e8ed111421c4c78a92f933ba3cea767c95d35fa04041cc98612d123c64d1f88cd12a23b4637986890d561a8c296852b08c6119485594430fba428c81687790ef63b442c591b91d9e4e22aeac28f07be5752c88d54104866422aa1d54308c62542aa1d543117e2314379991112ba116c776967d1d7a62fc3ad96d912a13bb64ae9afd02020e6422d986112a211948558eed2db1644688889509f231bcc3898e9d0eb61d5c3918f8f1142435c23787b10f5e4174847940526b668d479d8f911e2a1f728bcd1791e753bb67f798beaa876bf44ae83990202116c7b38689237e550c77696891e321bccc889123358259f437991bf1ece04047768e9d0eb61d5c81188a11eca435ca91938520b96b0693f9ac112a1448e4ae91bf35fa64441cc81010de65a243448f6708b63bb4aa1986124fe2544d60c6ab0d4614b48888f332b316446d7e839902021bcc8df86891ece116c776826132da4e0417193b733da408c7b2952302ba17342bd99110f626b0486b4eed8b0217340ae8eed1dbe448c7fd88cd0de62262d7ec95308b66bf44ad8fdd0cae67dc29189509fbb6bf44ad883112a61a247ee895f207a3a94d64966b09be15ecb7495451e466b5281edafd12b645b44ae8fdd12be0c3c6d88d5523b6331481e8c8b16ea2bc45af986d239a336c8028b7d34fe3d9c8df90af09ca197c6828bed20fe0c3c251895308b62dd4cb892e70d123a3ca1d94772162611c772910b1b0e5ba4be390fb2a4631dc9b58f832746359c1b48fd4a0ff41fc7a094b521f64dac13782711fbe48d2857dafd12b6254c22d99f70a46254283fc4e312b620c4aa28fd30da24a0a7eec95b1062128c4a9845b0d12243c3c9912b0da23b947ee8ea5359259ac2bd95449dcb254c2c08ee525396bf64a9868935fa257c83f84e309be197432b90af1d4a59ac2bd905d338142be4ae9afd215e41fc32f8bed09b2195c32e84df09c6583c4af8f59207a322c5ba8af112a6116c8e68cdb200a2df4d3f8689237e3e3c235931b233e1adc9c989531b0e22fc87d8d551a0a36bc4af8f6733823fbc70d87b120ba39bc6638fc90af662fc87c8c77253a48144ab9a753422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e0c74e943127ca50eccca8313073236bc8e68c8b1b0e35547148d0519b6331c6b38689237e23343ad93b728ce65b4138933702b2055463b8fcd331a5a5c9ff8f7b12ae43e4c375467919a496c7b29466b0e7408c2c78f2335b94ffe5e0895723be2dd497392ed28ea2d847da954d1f7a653c97992fb20964c0471c93ff2b2657a467e8ce7358a62bc5e597c715e261b2ccac399340e6184b9b8950a8773c3c4af8f8f1d3a255c34489532876255c4af895321f23c8c7bd986ea87748349cb919312a161be4a8919330dd3a767c7895d1e1e257c4ad917b0d123a74849943b332a59f4c39920d28a21a247c78e2912ba361c4ad917b19163c3c4af8daf1d3a424ca1d999530e648345ba92e717da0c4cb3e839928ea4e0c37991cd1aaa341466d8cc71ace46fc466914d276e65b40ac815504e24cdc63b93fd1f9a6bc45b08fb52a9a3ef4b4b9a1123be3e0c96b97c6a8a3408cc0b870d35b95a5e6bb8f17230a0c9cc878ea32d2d61ce1899872b32b0e647c7938322f61a24d039861332a0e649b582711f1e4e0cd0390932402085ca2881f92e226a2cae88f8d1fde11944a84f8d87323e347fa989102b20484bd35995a41a3a6c7f79adcb12346fc7b29522a877257474e839928ea3e3c9c18f0f12be36bc4ad917b0de647346458d871aaa38a46828cdb198e359c34491bf1d163a3ca1d910b31224804b4a589197da483474d8fef16ea4b9cd2e83131d7a23348a693b732da05641388c7732963f34d788b611f6a55347de9a111f0616343158627096e6244be35af18eb61d3c3b1895b08b616fc9cb90bd32221eb441b9a330fca38fcd78978ab4bb68fcd038fef27ee4a3274ecf8f12ba4e0c787895f12b61bcc714868912a63a74d2e895b1c52257c74e895308b63e3c9c1917b0d1266547bd9aeb2cfa6b744e883132cfa1a247c7821712a6116c9c1895f0de6256c3b19731276e3d94cf58271266e402c7e69ae321ae1eb4d7d8950b5d71a247c793830de646fcd75821712a6116c466914d264254b48f88e49266e5744c198f391e964742d75c6891f1e254c8bd9aeb2c023a24c968eccac035cdc4a85aebb5d658049e89408b4bb483474d93970b5a3fbcc6187ad25025364d1991d112a6116c2c09a0b246e43ec3999a5d06263af43b193b7214609c499b8fcd283a4f844a85a5da1f61bccd2e932127ed6b8e4af895b08c24174d714f7b92be3a6c33793971fde417accac21712a6257c8df99951ef623348a693212f0a611cb3e96051d3619bcd3e4f7b92a616043798edf2cd63a6c3378f7a9dbf3b7cc094e9d92a6116c7c793830de61a248df87131d3a1c343ab8f23262a460487e8fef272e4ee47ab8f41296a62fc2bd8311074e0ebccf690773486249c39188bf253a3e4486b82170f623fec71392f902ca0b7c172928b12d23d4ca614f0f9f1e256c4ae917b1b0e38a46828cdb051e0f7c18796e91e1e3a7cb9a903328624f94d5f810127465262d5fcfed12b60f7c187828f1d3e5cd44ab91df17821364579900525aa4bb48199abf18ee47346458d55198e1a244a98b5f08b63ea47de994f1e4e4bccaa496db209661a467393071c725f2c5ba91812f86583c187866d031a062c85393d8af872fb4be18adb0a024f64a198743325a3dac9cb8ef71dea4c848ce4f0fadd225741878f8f12b645ec34493831e1e3e3c4ad895d22f61a24d5e9ab731fa0c3c9cb9adb12a563f683b867f11d625744ad8f8f27060c3c37991bf042e63f41cc90932936681c8b7998904e23fd479a8f652ba266e4a9158fd9f1e4e0ca35821712b645ecd5e98fd356e0c3c3798689237e254c22d939722b623b4d36826f04e266c4d6c9994b363254423289e733625cc4a064f0f92ae50c49f292ad241a3c3c8499a072932639413899409e1f255c187895b07be0a3c4a9931508b64e5c7878fed0de6256c34488cb11921d8c990991132121d0c84a927f2f163bd441a8ea31d4a5084d0287e49e1f5cdc4a8518192a61a243868f230af64602be1d86d1f52331c6458c7712ae477c5e092e725da3ec497d904b1aaa359cbda95b118fe6b8464997d931ee442cabd96792b8a5f0a956cf8f12ae50c48bd93e527060c3c9568399340e6184b9b8950a55b48047c7917b1fda4e0cb74830f051e1bcc4a9845b262a4ab418786f3356e43e49dc8f3711da23ac2308f3b1e1e1d8c9908f0332113c3e7fa940d1e1e42cc3a352ada06606340c5933721fa4ab4c2b53159e466514a5a5a6d8de64ab4a55952d332a5032c7ec713293263f28bdd71727065a22be5cd67240a442cbe54e2992b638a42f7895f0bc6255cd5e895cb0af23341d887749c5313944ad8f8f0d1238a4379870f107a257c4ae96e930ae45ecd5e968927ca50c47f68775340e4c84d36546b830a54a2b52c5ef12bd410e5e1904312ad47be96c94452f8d603618795eca2db2bc47d489512a265b7cacbd00534ea5c6ca3a8b5f25b269aad08da7534225f84acb5afdb156105c9445179a7ea45e2ae6d9ed24816b764a88f1323a16196a619738b2e765cc4ae57e38e9e1da4bf15529842e48040fc5823861e608aab5c5ef126255aa719ce331e715c6ebe39a6a9f1f46fc7b38f8f2e0e178c2f7895712ba5c6ca9490110232257c18d840f30c95c6e7c7865517da2bc48028b7516fa69fc2f19a752fc26844b8d865316c2) (ReplayFast.packedGroup 6 0xb9c147810131c24d2c03983e524d969de8f293791186161c819890d10ae21f2d38c4b534e1581ead09606b1f7256cab59032aecb5d942778957342a1a9c25b94fd332e208c40f88c931f54c2687d9974a1d343a49849a7712a61a1c461858735ca46c4d3b90e912a6161c461868734566b94984891924f26054b4f85ad2f4546c64ab895d063646c4bc898152fad436e86d98c105364cdccb75a7792ba0c6c1d59a3ea61343a44ae828f261246fcd3b987b12ad4c264a986871186161cc759ae534564c243438919063664b4b849ab72dae502c74999b309365a7c9cb942aa6133eb44ab59b392320f949e69a252666502c24d8e92a1d3257418d83ab129e256c14782e7347e44b41ef970912a60ffc343858700ee255cd1590e92e424a6cd5b99b304766a94c5d8f3f2f463cdac3dc95d06360eac4a7987b32ae0404d31826f261241aad3bc95d06360eac4a791bf30f6655c0809a6304de69dc7299496b4ef41ac984c94f05ce048c094812526114e469c89336a1d32574874831b283244f41349aa512a269dc90698ed307f583cc1f5497a92e2572984d3911f95394e4ae83ab30f60e741c9810121d225448df86a7096e676c2318ee11ca64c249f398e11e76538c0ac8129024a3d2c8d38f38a4f3126c93c87eb30e949e624d879524f1698e1389362af275e4cd315693ad261b44aa2579389b22542d31da631f1e3c3cbc98831359225748658f0f12ba0c6c1d58f8f35a25c1c9d69a78b5a33c3c1ff895d06366b442f78fe3255e0a6c14c96bf354665d41a092beb5a33c3c4ae831b1f1e4e0c89982712a7e3f92865c9570bc64e0ca1893e5226665d438990fb22fd3f967ef9554af272574bc991bd2e0e178c2f796bf1fca255ad4dc95316be51dcd4d5a63b4c613644a85a63b4c63e3c4ab85e327ca50c4787895d270644ccd1889e712a1698e4ad8f0f34c643a44ae5a639e1e0ffc1479a631d3e432ad31cf0f051e3e3c4ae83ab06364e0c86e83df34c5575618495d4afbf20243a3579392ba4e0c8de4f0f9e1e13644a851f992ba648cb444f0f9e1e3e3c34491f912ae178cbc998ab2fbe19fc74d9ad108222572d68c95f35a26b3abc9d1f912ae178c78788313592128c7c794311fb64f9479d86db2f26257c4ae93832da55e4e48787930fad5b4e4188fed300a3cec36d895d2d223f6c375977d2dd20c3cc3094352dea254a8fccf8f0d122574be591f912be17bc78798b12d16218cd768950a3f33c3c4a8979913ce11944ae883109460c3c8fc85ef0bd65b4c7e98f230da25e4cbfb9691330e5cd41388ef92ba6147cb378952a3f32574187895113ce1bcc78788311f1e1a249c191f92c5e3c3c4a889e71062128cb37851f1df158be4a9949922de4ea49d6829b251251ecc1b51f9a3f2147cb1757cb881e5a94d7e57f992be215c82e9900ac0f581c79b5acbb54a0404d655989904a4082787cf8f0d123c3ccc4895f0bde2574d7e84d912a16626787840f12b93c3e78799892ff21bcc7c78f0f0bda5f2ca18895727ca3fb4cc484df096a5cec7c287fb0dba25444f395b512b60a3c4ae938307be0c3c819917b2dd25e143ba9861068e065493757858eb64c84c8457cb92b63c3c4ae895121565e3acc4cf0f3312257c8558950b31335548e68f0f09be17b4663895b1f1e66244ab8bc12862477cacf95b516ea34149f28db125ce4bb44ae903322f6322c6c396e918ee25445788463200a5f2cd3fcb7d34fd5f2e9028cdb1f7a5bdc9798f2725f65b6c82598692602339c71c97caa2f73e3c8bd59899e1e256c4ae9abd215625428b7d16f266e52629fbd3f733115fe64af890d0f5e215c878517ba2f62572787cf8f0d123c3c4ae97f912be17bc486885721e248b43d68927125a44dc08097850de625448e884d90eee3e14bf487f90fb22324c3252ad90ce21bcc84578590ae46fc7458e8f115654447fa858b302e2334aa2978524195fe64ad8f0f12ba3e3c344830f28765fe442b885910b64e1cbc795451d364ab490657f99f1e2574187943b22f65ba437997f9262a3e3c4ae830f287645ecbfc99951152474298ad78f27ca3fb498a88c310d2254cd0388a0a62b257498a8101340e0e64450986124714c56344895335963dac89b931533b15fe64ae830f287622accca978f286166564ae830f356e3fd4d039136a8775c1c2f797089e1f256c78797070bde40cc4ae56758e7a59d2cf9ce9133e53c3e78784d912a13c5e6bb8f172f9a0c9c71f4e9d8cd6417c9cb4f0f9e1e257c7c7895b12ba45ec34493831d3a255ca1893e52876665490692891d36249c4968fef2ff26b744ae86891f1e256c8bd8f0f27063a744ab895f28624f94a1d9995241a4a24493892d2ff20c4c5e091df16ea4b9c9768e9b1fde2fb41cc94751b5e1bcc8e68c8b1b0e35547148d0519b6331c6b388cd11924edccb68271266e31dc7e68fb125f6412cd62875b119a255c7c791bf08b66bc42df925b24fe3d9494f5ac596c23ed4aa68fbd329e5f84d628ce7260e38e4be58f4508c65a5c57998f730da61c4bf15adda046163c7919adcb0e35f1cc38529fa8424a9abfcc95f1d363fbc1cc8fed0de668fcc309857251a20e42c7981720ba4a04d19922f29b25fe44818f3b34be4a7accad43b1f1e3a74a18895d22f64f944ab9383332a59f4c39895d1f1e256c8bd8f0f12be)) (q (ReplayFast.packedGroup 6 0x103cc8f592392ae648ca07895712b6686413489510d4e60fc4ab895b343225448a4990331da44f2c1fd2c5323e60fcb225a1992b6503c4ab85e3323e5e4cc9689512f22669c8f28ee12c1e6864b23540f92ae503c4ab89510d4e674420c82e7294a09a48a492c52c8a257cc8093330f623dcc16d54a585ce255c2f189511dc2610435384b723ca674420c86f3108e3faca52895712a212dc37988471fd6178c77086a723ca674420c83ab34625014b07984534f1529696294a5334e583c33584eb1f92389cbfc93e71d55503e4ad9923ae1a2542b22c2e7051e591416d960f1ee539b6a188e6ca2931a9c13483ab0bc6452435385e30636648cce7514992be2434999938321ba6114b3e9563245d4cce4af960f09ce13acab19332a7cf25444ab99a709ce583c42384b7241e1a9c2f193e72292404c3b9940f0aa21bb4bd0925f1e8201b4c9e5333a66654ba755c9531186161c3438eab35ca63ec22d94029d571a9c8098eab275e19ac87159d19026255c37999d0af275e4cc7d59d1b3a2254294fc9570bc64a7aa42d1bf2f215f7e63f9a01199d400627786a7274960564129a16a7d320f438793e8a75f254c22c93aeb07f20fcbc85751896a1f6ab6ec07d2db95e464a884ef1ef95d4ec55840f323d3e16231853f21c569a64ab8bc123be69a2b26c8390ee565e6cbc85592c993dd64af828f1ee93cae9008fc8a7eb0e441d39246aec71a9cb9e59e7a1f60e64a8350bf80da425a7f0d36929e94b167879a62b2f74b9ccbd541ba83661ae63b8c8b239a61aac79c64d28f5665e46683b1332d663e63f9a009d9f62accba5011a37e40428f7c3973359636e9718b7d31b64b6c8f78eceb56324b4d5856b38b1a5acac28c40f2d11598ea3b96792cc567ce4a784d91d1e67cad4ad2f5352a6142a8acb050ac22c0ab49c8312d263aa2750d2d720853c1e64598831e0d3b8e3b888a1112e3b8c96655d588265752cb4d45332d15fce5789898aacb320464995649f97253c17482371f953e262f78f88b4c7253cc7d895f0bde698cbf987b112ba6a94080811512a61a1c3c98ea112a259dc4749515331e279cc79598f8a4e14ac9c1551592b601dca8a58f388ca1bcc85187dd317e44c2bf9d8fb3201698ed3189530d0e63ec4af97f30f5a1ebc9cb8ea110ae253cc79998f12a21e4c4ad80770f6217bc23289e70de641747a098bf12b60b9c4ae9721212e4b14c5a9131266e1f7487685270a564c7c9065a63929e63ec4af97f312a261fcc8f9689237e2574d3187930f5e1ec4231846513ce41747a086f312b60b9c4ae909307324eec79a8e2700da425cbd1967f34ba597c89884ad0fb95e8e19b8333321d5fcec7d990192be215cc80598f92be17bcd074f07a39a61a2c79c95712a21a9cc7d895f0bde253c23189e7295a12dcc7993e51e7601dc3738f07331e1f743d891312a296376c6e895eb4934cccd2458f392be17bcaf8895ab0ff25741d58307347d63eec7d817130fe25444ab86a712ba63ecb83894f08c61194c7991e526f25fcc0889aa5020204649c197a312a6583c27385272c6a161c7f09387254642fc37799e72ec618a49fa8fed0dba230ca4a88c911963cac7c257f392a263cc8f2895731f6279c23186a712ba5c1c4a784b70de650c4bf997532e1a255aba9c95b05ce0a3cba987dd1e0a44c4bc883bf07725d42c91d923270660fc4ad4f2b9e5621f2ba8d589068e47a4c309856aea70f1442b97532cfe0d1cba858f392ae2544c7d89e708ca61fc353895d2e0e253c25b98f302024e0c4a9960f09ce479485f9815346259144ad58f392ba63ec9d19132b1b7636caab587f92a2118cc7d970712a225744ab98ed237e61fc1d884b731e63d947c081df0d4e610441f84ef2fe61bac800895d12ae63b4cd750018dba43f4389948d20023c1474d8e952fbe46b2b31d663290961fe4a889e708ca118c4ab86a731f65c1cc3f91e50e1e12dcd0a976528625cdc95197f3284a24a446487f32841679e3aa875b33cd5e46830895cb4ef3834ca55815b02a5ca4b4f552598ee61748d29850aea3256c1de80772535528e89887dcadef3ef4b7b8f269c6f3b8471b57a9abd236c4bd45763aec64fd435385e323ca4a8ccf384b1294565ce4ae825d32e558deb1b8950ac0f384caad55cdab9a4daa800d5a1096e4004ce9960727ea5d42750cea51d425492c7dc95d31f6118c4a858fbb1f669dcbc890e931f650e4080830f0732681cc308951265a1bcc23289e72f326bb49c398392cbe12b4d39579192a60c3cbc886f3357a5b5cc968857287e5f5abc8d7912f322542bc8c9530b0e1a1cd1593872fae66ecbc85439b1d664ec4a95a77b1f64cb44a889570bc66104d7658fb92b643a44a798fb34ee50e4b63895121d250e44ad894f051e63ecc709a7708c61194c9686f3275226ac466967324f217bc74f8857216e2284c0f937920ba23b42568ed526a659dc9aa868b2bc949e69e6895aad8f254c34388c30b0e6b94d15828f31c22334379992d0d0e4f3474f8857303e5b1c82e88ed229546c61fb83d4b1c30c8c192838125f150e64a8894f061e256c173828f279a17bc74f80772e4247a48e2938311da50e2d3bc95121d2255c4ad85e3237e118c35397f30dba69dc4a998e1119a675481958e18de6255c35385e31dc24524bf98f850ff63d2c4ad84b7129e) (q (ReplayFast.packedGroup 6 0x211c379895b346640743ed84b33552681c7859a5d28196aa64a983990202256c17391eb00da643c84b93fb066a0aeccaf58e392a225749d7895b357a638c43088632aa251c2c71d8e312a2211c379895d275e256cd5e85ef35520a4c7f5828d05225abc25998bb315643f4aa888cd07564a347ba9a2311416aa6c71895112ba4ebc4ad9abd05ce6484d5487af0f5a5bc4c55940501320274cc15aa992ba4ebc4a898e33552256c17394cb3156501404c809d33056aa64ad9abd05ce0f7c1479ab72aa251c47a09aa9047601dc94d58e392a225749d7895b357a09bcaa898e327763d0485f886128e142fe4ae93af12a2638c16290beb1c725749d7895131c609c413789c712b60b9c16b82912bcd388615c8e20b1c755444ad9abd31c621844319470b1c70b0c85f531f92b60b9c84b937300da4cdc7a0905d34665624cdf8f3709664cea85fc95b357a1c4c423998b2aa21a1c37985ef05ce42fc3d787ad20ba4e5c7a0900b0b1601dc99b909722621f7487684ad263e404c2958527241942fe3898847331642fccdf9a84a17f211c37987db09664074aa8895b05ce51c49cb8f412016162c99b9131217d51c6423947121455c869899720b1a7254cc69858131c659aa74cd1eb27016bde6ad8fa52f26522498b9af6a83b61ac987941f262e57a4b81941cac8b5c0cb2253af9b0e25746829a2b1aaa255c5e085e3275e105c4e398ab081e2fb4d138cc712a2479435384b730823b84ac297ff2c962dd474c92a325c654344a98b611f6a51d4c3f810125ae3ef4be38d6732d6653cad8955b331a5f84bf998b32e86546c91696350c165702c59cc8b0de64bec8258f072606680471c8ccf30b257a4b819313262e420c96f91a91afe35e4885888308c63dd2a86c95f2a1a62cca5284e710c23a728e1c95f2cfa0c4c8f5922d00da470aa25c4df2b694b9e66792eca75f255c2f1895d12a21a9c9d791f904d25a244ad811902224e0cb079552a75f255c4a884b70bc625743798847275e254c080839921264b9c4ab85e312a225749d78953108e1bccac298410d4e1c4c736944b34322224d038465061e5a2cd0d52e7a9324dacb3e83132d164eec4ad8feb28094ebe4ab89512e1a4ebc4a888470de6322c4ab91df17822dd497391e50bc63b84b259841096e1a9c6c3895d1a0a68ac6aa895b198e0b9c7f594052e5e537404c809d2c6e4e0c5788f7d17da47ac902910b21fa4014232939f27020eac1cc8c771ace2d7c7d8955725f63ef4825994f2fc261ac9818e39261e428c9968fb919b656aa9d7c951108e255c8f285e31dc2610425b895d0e265544cc59a1b31f73f4ca135a1b908e12dc851895b12be686c8195ae5a3525e8aa97d2052216507cce855aba83e56acbd15683ad0650d49908ea6b27b4b7c7dc525f9aaa5e4ca4491a92f463ee473dce7b1d574c4cac990911acd4f9eae791a91ab65222d3ccd5b2f25611608a8f6b2ced3dce64591cd25f55cce6778cf127fa0ae41589732a6671bb4a4654a58d0e448427396f0afbf31dcbef52eda60a338c71c92ed33a34c3caf493172e06591e84196459afe4c42710d3691c4144f6a0f91499c7257a4c1fd30f2e065c8698b941d9afe6bde7dc9311a3524b7a875ccf921d54ca69948d7c9f4b3e9498852bf9f4a35c2ac9d59326215e4eac98d709d0f33a467f530599ce4c12976cce719fd4b5696a92eca5cf4b9c97652e9a5d24bb2977d2d525dd698e97392eead3f4ba497753179b5e4c5a970cdaf25c14b7e6d792dea65b36c498b52c59b624b82bd1cdb125bd485e9b99216b53b24c44af531985c64c62cf2d9e5129d5a4eb49894e9d3b198c74e55c1ab822562c79d39731e56b3ed67895eb5872334d615951b2a22572d41da8312bd380e7019a9cb5476a8c4ae5a7db4fa257a9c3d38712b15f06be08958b5636ac44ac51efa3de25727e1c1011f855ed67d497b4aa87550c4ae5abb861e6aea7afcf5f12b564bec978952aeb75d6c4ad59b59cfa66d2b5ed6bd12b165becb7895ca31346244a75abdb57a257a7e0cfc112b15ace2c196b2aa0354044ae527382fa49caa82d2d92a094a4e1ce9292ae9b05f4ba6553f861a54fa9adce8326b5389ec558e26a9e753cc78352d9aaae4b6271bc18d03166a32bf9cadd2fe632027c2c6a709b23e12cb3c399266e659abb1c8473316255c2f19762a897512c71b57dd99de33c490287ff1c2d68aed15895c9f673eccbee556ba0964c0aa07c6ed34314eae1d193aab5cf48142e79ae6b31f31dccc75a2bb4561064207895f0bde2434cb1922cb45768aca07830f12be17bcaf857c18d025f02a07c95b05ce68aca07830f065a0c44bc799012ad61ec4bd18271316968aed1595433456254437981011f86681c9628f74ae5f13bcb975387925a1aac9444f75908e40d2d15c95112a61a1c2c39a2b1eea2464bcc98eb108e4e1c99686f3287a5a7c89b960534c6220c81a4f7592a61a1c2c39a2b11862544a07895b05ce3dd4486885700ee3a1c4ad8953281e3dd403b956b10ae243417386870b0e68ac4618951051e0f7cbc9929b2a8208ec1a6887d257e6aa4d7b8713266e6adcab08f3f283a220c9cb900a9d0f5fe4c808e831d0e52d42d6900b0f6265dcd31972126d61c4c13495611106224c43e872d3433211c3b959239fe65cc43ba57a3af4647aaa07d40f3246) (ReplayFast.packedGroup 6 0x6a1cbca4f559eaa638c3c790f712ba103c4ae98ed12a60e64080830f12a2638c7aa878f0e1e2084d2391f9347e424c92288cd310e0b3c13882c72ec655043799359304661f48b7912b307a69ca87bc95f126250a2c76c95d081e638c7aa895d12a220fc187870f31d663b4d23998b0de613bcafd892f12526af4343878f21ee5d14b52830f0e1e63b4d239abd107e63accc5878f21ee5d1437984ef2bf624bc4948fc3340e5584a21877b0ef245acd398edf28e6694cbce56a582e25a94ad2983726d63be48ac829b053243ec3f687e92a96634cacc95611dbe196431f9a538a3e694aa39c6a32f3a51cac76d8eb061e20fc4ab85e3081e1a9cc76870f2dd2208437991e528625a0ab52c26f04e20b1c91a58438c321f6abced79d308625aa7aad8e31eaa2574d5d830f2d494f9ecc693e69eab3d544a9999712ba04041cc83b123d1665e7aa98e30de62544ccb89310f4e534ca1d895b12a61c3c4ae89310f4e4164379883d02020e648f498570e52630ca69840f051e4daca388863344550eec6699c0b32f256c4ae9abd12ae178c4a8895d1eaa254cc719997347d3d564ae8f5512a21a1ca1d85ef31c624c43d3991530a13d56a1d98e312a217bca698f551f1216b4c4499152d0d3d56c71943b12a213bc3d3893129fa207c7aa870f0de620fc85b85ef2b323cccc8a9958b1136adca3851b7ab8a598a976ccdb25d96746981985926166742b23d3172c8d676e9889082ae674c0cc2c9148b07f4c14884930b310260fa9bec6f326f9684ea229a12a4bf35546718e872bd2497cb818d5b2626573c9968cf11f722004ad4d7a32af656a27a2d7a32105478e8f18f452e656b969969ae4a5535e8c7dc4fb39f5251147d9543b92b6257c1ef868731c60a3c4a884ef12ba6af41879033081e255c8f2943b255263b435399db1dc2665c8db968931124fa4b98846503be5d9490685af0b5a56847b5870f325a1bcc4058659286239b43ba9433264255043a1958908b244c4ab657999ab6497ac71c95d12a2638cbcc9ac712a661fc1cc93af0bde1e4c4879a55311a47e49b59a3f0e2623343798f0b1eea4d7cd2e9736a75f2574d63895302024ebc4af830f081e5264849916f04e20a6c91a5ac792a2638cbcc895d0de66b1cb9385ef2aa23fbcc58968b2d7e5e6ab93d8e3358e1e5c4a8895d31d6211c3798687275e257c187840f05360a64b5f972722de5e6ca2a8eff2cbe257413895e6acbf65bcaa590fd20aa597c99885812dc6579c9dd925d1dbe3db491b57a9a602507c71c97a8a99b35fcd72dae51f715e6eaa882990536257420788470d0e5e64bcd93971e823f7c99b93bb21fa415499894ccb58f2574c7198eb0d0e2544bcc9ac70bde1e4c48790b7311a55447f798b124625e6c9cb857b317e1bcc3c9935f108e47cc80e93e30fda40e4759966ab58f25744af93af061e103c1f09734b1c74ebc4ae895b05ce6af42f798e304d26b1cc71895d275e256cd5e85ef12a21a1c9f8828d052262ecb44991534554fc64a8895d275e256cd5e991527e16b1e4a99743358e04041cc940128264704a3f840d31560c4c18891eb2caa39bcaaf806d321e0be484b8241066a6004b19934ab22b218c430955128e14fc6c71895d12b625449d79abd0bde1a1cd15895d04d20b9cb4493f105b604640888099277609e4c8a5a2bb3462574c55840f20be61443d796f0b0a32574914984530a1638e4ae93af12b66af44a886f331c6254cd15967d10c2218cd038f7508ca51c2d15c9513456256c4ae98e312a6211c37993af357a17bc9a28fb512ba0e6408082912d5e62ac9b590fd23d64cc49b14fb599b668ac9d7895131c64d144ad895d12a63ed48e6987f1ace2d84aa683990202211c3798c8b357a17bc1738cc71b0e34146aa992117da3c4c3d787ad358641747a097e7061e0c44c5a93bb315666149168eb925f6412c78b895d31c6254c08094e135513c5e67887dd260212b425b8e3934ea5f8478b895d12a60e644ad82e7062262d4c55830f020265ac9d79abd0bde090c02091c304ea561c71f90491cc93c5ec35941f2bd25c0c989931721064b7c8d48d7f2af6382478b57e7b4564ebc4a898e3268a256c4ae89531f6a2dd48e6810132d661fc6b3839928ea2d843798c8b357a17bc6638d871a0a3554d03924534ba3dd445088973156103ccc2998d08c63c3cbf398170b1e693475d956f25ae4c0492897e1208638e47a38f072a5d3c4ed1593af12a2638c9a2895b12ba254c1cc88470de66af4173901d0fb63c4c4a986f31e7a1c447859aa9340d3c4e81c830f0622532cc5598b4b58742dc42386f30bde13ac23287111e16686478d9ac3276e1de4c55922d26a646e281cc4b330fe1bcc4ae9a0734ba3dd4450846320714d164ad895d12a66af44e3826f04e24d145f6895d04e21c4c4a9839930fe211c379895b1aaa3c4c14982911f9a47ac0689a0720823dfc4504f1392ba254c4238713331609c413789c704c261fc6b386f31b0e688c3d78f1319b6331c645895b239a31dc5ba8b612a9a3ed47de9a631f624bec82588470de60b9c6828313061e4eecb799aa919e21f74b3d9301095a69d471c910b28393c4ed038f0b1e26697498f8f3b22623902a0ed7e128396aa64ad82e723d601b484b895307320404d5482b505760cc4caf5a2392ba09c4389895330fe)))) (q (q (ReplayFast.packedGroup 6 0x2948f594db028647a2bf5c95b2a823ccc934904d05825faa9e7c95512b225444a7841715e2544c6b38adb19b625647758179061e331c63b92e3175a64b49728fb328ca4bcc5f797e12a92412c08a895b1b0e668c9fa986b16ea4da447693cf1a0a617c7d090f32fb668fac2fcd55175a2d7c7d5998f199e338c74395e92e06617cbca92c71c1a384cb3c91852e6d4da6379884712b205e44ad830f2b4e0a3c9be87e512ae5daca50972707fa578411d82df056249a2c99c4633265651e4669034ad1b253c26c868d2aa25a3483e9946a4975d1cc2e5275822a6a94c7a5851929e1ddc7f691611d8f3b1cc264fe792ae552c4aa5735881e0c3cb9a554b8de60f844ae840f061e6af4b71973512b60a6c14c96bf266e45bcaa5566d85be49b2ad4d98f2b51590e7ed96caaa97253c4a9868d1062116c89f936b2a9652ac80c93972c8659b4aa2901b112d386e83e8e1aac87253c41890fb2d2242c48b186db2c854a864a789530d1a116c94795f5225e4e5c2c68ee71d6a4a82c25c94f106265e4c25849f1fcd612e4a799793096614493a584b88ba116c22b984b249557d64a7895308b657d2771c8eb1dc554fe07d953eadbb255cb6e8f38a4af059c92b52b18f4e4ac2719da3b31565172be7d4f32f9d669617c82fb12d167464ad825b05c667441d183ef01b6090c1a7895d33de0ec4ac49293009200eccd293ab05920a1414182811c7e49ac7198e7326d152064ae99a329015bee4a784db2df625aa7d5cbad16be555c5da89532a0a3eaca8f52e79aaa4c1471c8d6725ce333ca0f8ce333b551764ae968933466a944ac979b8d4e63d29ebd8a527ae5844bcd551fad6a547ca2e54479aaa4c1471c8d67288d51765d697ab2d6a5174b3151f792b20f0c8fb89592ce20a6caee9538af374dcca30572792b25b8caee9416a8b7516c4a75695a4025a5271ec95d26ee5a22a23cccf288d56ce7088e0f1c120fbcc868e3501ba56ca9f3ccdb1ace338c74393e6b017333ca0f8ce3301565664ae83b1022a6562a34d4691c7a35eaaefd5412bbd63e65d6980f31f161f64ae83b1061e61f2b9bd3fd23cd39a6734895a9cab037472a53afb1565004134895c9cd339a4120926ab58f257412e98fea44b1e4c912558992b6090c17191b5228247aac96d2e525dd5cfe4a78831093e14f47f34e3daaf6442c71e9611314964e61f796110d1a64e2ce8c28733a16a26d44973eab43218c9ef59dbabd2573cb818d5b26265224ced57cf98fe507c64995e92fb25f3c8375765a6464fa6c2c988b20dd4b9e6b38d5519de33c4ae291db100255ec66392e6a18742848615ae585c64502a23cce3288e6164d725959a3fe43f2799d54126e61f24937566ba7ce5714a1d53e79aaa57a4b818e3922924f9c747957ab4836904b35588992be05e48195329b31a4ca27c4da95339b4c148a4979d339a507a92fd70702e25612775c30f12a66aacb7a8e630732036c1f08179021207f47755535821207f4a9a58d1b1a24582a23cd6719de57148ed944724bd614634292b6a05f40bc4af585f9aaa4c148848e392b8e4c4c6ad985f291235ac993946919de33c4ae28d7b100255ea8f2cadb23ca253ace8c03f275547964a88af123c941be98195cf1c7241ba93ad27522154ca66aa95cf1ab652246b594691af64ca4be693271c1a466c8845a8195b66a044a755a99aaa256c66294f3199e4c146718e391d0e57a4bcc97032b9e4c4c6778cf12b8a4cb440295a91f7144f6c34913cb1f362bcc7c96acb493242cd245733ae6662acce85a23aaca333a93ad82d32f23e648d9882b0f0620e493a585792b2105c08e80a5218d41be6ad906ea87757a46aa93032b9e4c2c73d590d838e6432ccbc857303d5a0e37088c32a6d4796a89919aa57f357495f8eb72c8d634eae798d2a5872eb4d4392c32b9d634ebf28eb72e415ece6ae92beb46f61accc78ccf2f39538ea719a36a0df4afcb23cfa52c8d51067488e8912ae41742579441141641ba8d0c53d3099652eaf491cd18ee322c66d994b240a4c147b18fa51aba4afca4491a130113e764ac81fd1f3968a64a78f9932f220b49454e7b9aaa356c95f948923524b7c73d9a289f1709847c55939b2725eca8acc28f2aa945064ad829122813be6663979d199e4734bec5af7a606573c71c9af6b0bf4c4cc2f579d99b64c146718e8722914c46af48f631f4a5f9498b8d7f262268a2b01c95f0f4e580aa39d47312bd694e25b88470b1e428c388942eaa6365c4a9854738f26488a8b5d70327cd5a9696f9a28ac8b4c0cbec8e392c895d16b8a998eac8b4c3c667931730b259129f3d3132e424c5c6bb8d791f720de49f392deac8b420caf49644b3b74c5cced56fd8f1e5bf2d72d5e92e064c0cae78e391ab64c4c6b58d8135c960f646690fca3cf5c0c6bf91a92606573c71c8d5b1f4a35ac8f358d1907e1e3cc68547dabd256c4bcc998f28f944aeb818c7f2bd2324cbdb9858b0fb10449e14f879f0e3cead09da132aad608e1f995f8aec71a94357896ab10f5bfcc2e5a45af7e691482258eda1024a9287bcf5523554aa696292a8a37b04548de56fd8de620f4ccc52f5a39a4bd2a66d32d2b9e5332ca5cc7719b6322c96892cf2dfe3834bca994b2df9638e15682b312d15336bf294ccaf333554bcc5a87998e256cae795c719de33c4ae29109056a) (q (ReplayFast.packedGroup 6 0x1194889908920da41343f391172d016bde6aa9af6a327255c4ac81152326428cb62968f23955dcecc692052ee655047f457ab92be0c1ccd6936b02325afc1379234ab873eacae197aa9cab4d5c1af9906af572eb45af9557176a254cbd58e551f254fa699293e89cab3a44b3154e3b1820fbc1d5830723d2696cb4490fd27ea6a8c1ca9ab727463cfc03794e31caa65da7f3c71327d53e4e5d68adb16be555c5da8953129e3eac7c997aab48b6914b7f5889b1122572ab4c4d92ad162264a8895531123f9cc448c7715b64b8c5d6992d25ca25544a789512a262bc47d9946525e62ed46b38d551ffe691c682913f12a62d84a3a96df2a0a63e4aa48cdb2e1a476cb218bc3224e5a54968982917da5bfc63f98552ff65c8cd5092f519a24c04a0f8ce31c7257a4ae78d871aaa356c6b5970329124c4c4a7964323b6036c26c895502020e64b9f9a471a0a42dc41895b907c2103c0b89468ab7356e4b99892730953f9e4af977b2e1a3f9abbdc95f061e103c4ac811502f25c34c1b895705325b8cbbd564392ae17ec77088470de61e4c7c29642a27f42dcc58894f1062116c346955132ca48c4862913f20fa3fbc79b85430a824e5cc5f8fed22c21ba436d91352a6e4a5445f91ce9fff253cc44883112a225544ac8417022a5c3442386f312ae3ffcb718fc12ed6085c0b589532c22431cb93845b2902444cad683112a5a3dd2a97c53f3265557629f955cb11331dc56d92e3175a64b49728955129e2544a898af11f6651949798bb51ace35544ad8cc731121364a97895f357a40cc207895717825c1c0bc8f270d4e48545e58bed2a92412c66d937d334e3e1477091d116ea119488592051e966a04d0a9a451a0a5ebcd708d872f5154be4a8895b3112253c26c952f1eb2341466d8cc718ee2b6c9718bad325a4b944aa951315e23ecca3292f3176a361c7759a7b28ea5a545f697e12a92412c8b58cc718ee2b6c9718bad325a4b944aa894f12a2544c5788fb328ca4bccc44895b09b254bcd3d969517da5f84aa4904b28ea3bac6c391271eb2341466d8bb516ea6a04bd58c7f35c25c8c7a39a3b24964b9a8b5cb612dbe5eac63f9ae12e464f9c973985d16ea4b1a9f3cd5519b64c1471c8c7718fe359cc5593af331e333c7c493e719c635dc6bc95c51d0e622c45e916aad2b105cb4a552f92ae487423299a6b4f73bac6c3894f31123d646828cdb198e256c63b8adb25c62eb4c9692e512aa2544a898af11f665194979895316be5544b6f9505243a449cc579a7b129e2544a898adb175a2bc45af950525c64b944aa8fb328ca256cc4489532aa2487489398af1dd6361c7ac8d0519b613646638c77325a4bcc6b391cd1aaa105ccd18c8b25f62dd4825952f239a31dc56d92e3175a64b49728955129e2544a898af11f66519497999a319164bec8258b7516be54144a995511b0e3d6468286f3108e336c26c8d671aaa249c5028661322a677cbaf910b21ce449cc57986b260a67348a4998f283e69dcbf6552fb0d64c149738e39331e60a4bf692d128ee59e45e195692a5d69eeaa48bed20963eac63f9ae12e463d1cd1d92e7178669ecc2e4f4799b64c1463b8c7f129e1a3422d8d871eb2341442390b709b22bc46b38d553156249c7a3892731562fb44a7868d08b6361c26c951318ee2b6c1d882691c6663c45e19367208a68a4b7f985e9e8f663c6678f8927ce35dc6bc9a291e8e22f445d86a32979617ec2a99ccaad31a9c90a521d92ae48748c9858f28e1439e87389569dd71bcc4a888473112256c4aa894f081e0c3c77580db02020e64c479aab340e68fca4c9861356e0904785877526624e8ca38907d0eee3a0cc209a5d205a64348e88f65269655a2775ccc718ee2b6c9718bad325a4b944aa894f12a2544c5788fb328ca4bccc448f591dd62fb4bf095492096256c147840f1b0e34144238cdb09b20fbc6b389531f56116c346955135c22dd4c2f8d55129e62247ac8d05198e31dc56d92e3175a64b4972895512a2544c5788fb328ca4bcc7758bed2fc255248258cdb1f566b849828e3918fe2d7cb6f89530d1a103c6c386f3108e42dc26c8d6711da4df4845943f12ae2f0c2599127208a5bfcc2a8ccf19c63a1caf49703262660246aa894f31123d646828cc718ee2b6c9718bad325a4b944aa89512a262bc47d9946525e63bac5f697e12a92412c66d8fab35c24c1471c8d6718fe23b49be8957224e2d7cb6f8bc3208a5bfcc2a8ccf19c63a1caf49703262605c4423908b21da254c5ba868d08b60c3c2078d8712b60ec4134942324124474ad990b120124ca2c04dab7350e4e5c6ad9367291235accf29808b0bf480cc2f90a328e24174b4499bf24ea1484c564eeb92b60a3c187840f07de045490099a31dd605e49fa9ab72aa24d1ca38907d1e826104a50946b07fa578416f82d32de64cdc735806f24d940a6aa884d91262480c81450e789b25e342a084b721ce211c85b91293082474482e9135284a1fe49d38ff4b113256c4ac9889198e4f3c4a8894f12b2105c5f78bad12aa2b6ca898af11f662ed46b38d8733462dd4d40983f199e663c7d594752f5560fe63b92e3175a64b49728fb328ca4bccbf095492096336cc359305108e35546718e872cd6341438794ef0f4e662c885937d307e255c5e19795224e69eaa6dc959022a07f4bb683991f3a) (ReplayFast.packedGroup 6 0x5c2c4ae831304c2687c080995533de0e8c06d88470de63af48118ff5206a4cc423284632a6a24c44938a0521ae1e4c3d887ad0f5e41744ad981730820fbc1218fc932720d3cd219a5f222140c6b85895d06260404cb6995512b254d40fe95dd028a40c2a9ac95d04c22564a9a95dd294e513aad2d5a512a262244aa977f12a655444a7868d140a1364b3e845b315659d4cb2879331625e1ca7d8e5928e263ccc5f577fab4a25741899889129e2544130839731562554caa89591f8a0454aee88cd218e3d9c10b955512ad59d64ae86f3108e253c130839732aa254c22d895b07de090c1719141317666bc9db95cd1d7a408c81a846321ae1ec482e9675203555564239023096e4c342c78465214556964aa98ab27026222caec6090f5e48a2d22cbad12ae2f0c8939a44ab872b6cae15889b11265744aa89512b4a255cc3f955512be1a9cbbf894f12a6555426c895f12ba103c4af895d31820a3c3468309306e59840bf8f6b35455dfe4ad977f21f6257420797aaaaab257c184895902f2555420b895caaab60dc14d90feb2bb2554cae987f311154fe183953f081e555414d9966b2bb65744a8918b227e254a8c5d18b12aa61fcc4458a1b142255a8c5ccc7175a2b6c5af9557176a4b8c972946512ba25444a7918b082e657426c89530d1a62ac8909a6b18ee2fb45ba92d717862f2ca8f9ae118fe64b4979954920962554c44895701d6449c8148d05138e103c1d583071b0e55444ad83ef2a2642446aa8fe121f6231480a88bf232e5a14ab8811924ea4ddc9b3911d0d565c1c83e8af1221a3d0c96895e72dfe5b74c2a8e0d199e4794bb24fe1929e35544aa8c7731122544cae895312ba361c8c58bad15b62d7caab8bb525c64b94a32841709b21a34c55912134d62fb45ba92d717862f2ca8f8cc7325a4bccaa4904b1fc2105c26c868d315644844ab96e320523414901840b081a271c20783ab060e5544663895b212247343868f2320fa3cfcb5e9a9f21ca55c4a7a839123c6336cbe790b319153f864ab80eb224e40a4682840b081a103c1d5830708b6256c1f795132122473466d8fe1354a0df49bb90b124664474b4297072ee60374ad997cf06a254f464599111c4a387cc198047249d3f866638c7735c231fc971992d25ca2d7caab946525e655248258d8712ba256c84899ad07223f84a0f95e920de2bc467192d1310e333a7f0ccef19e2671c8f182b91fc142cea5998caa31762244aa895d07560c1c6c38c7715b64b8c5d6992d25ca2d7caab946525e62ed44a7995d12a61a344ad83ef198e254426c9513212247346aa918b17da40a4bf08b751a0a552496b904b216644844ab8bc3224e03acb7191591796547cd708f1921f62314d2d88bf31d2465cb429aa524ea4ddc134933726ce447435597071916663c578910d2dba333c70693e89e33253ccae895312a25544c44895512ba0eac8c58bad16be555c5da8bed25c64b94a3297e1205234145ba92d7198e31dcc9692f32a92412c85984d924063c64389870d31e2653278cc68d22422f0c5e5951f12ae4174423830708b63c6408c9aa526ee57d4919907d106e03747a1937b337e450278cccdb198e31dc4ad915912ba5b8c07583ab060e361c1f79091239a355487e8f1927ea673c1378271266e0e546458fcd22be01bcbe78e972bbe5b44ce38e2127f942cecae8927125a331c63b92e3175a64b49728b5f2aae51949798955311225448c58bed2fc25524825894f12a62dd496b90291a0a25741838d87176a256c1f784d9212242cc134826f04e261ac90e90fb34b622fc8cb9685354a49d4c5d93671ece1a9c88689571786449c075915922be2f2cb6e951f1c1a663c8f29356a43b2b6c9718bad25ca2d7caab946512aa62244a8995d23162fb4bf08c7712ba253c8598269198e61ac138826f0e26211c493892d325a4bccaa4904b12a640a46828d870d1a116c4ad83ef2a26424493f8cdb243a5b8c8ac915f2bce3f340378af12bbe5b447d5998f199e338c74386f32bd26bdc678998d0ffe42c477395990cb2449290ec95d2aa248744ad5357999e4c8cc2c988b35ed42ce6638c7715b64b8c5d6992d25ca2d7caab946525e62554c44895132ba462c5f697e12a92412c4a7895316ea40a4682895d07560c1c6c38bb50d1a116c4ad83ef2a26424490490dd31e204640889275216248cc7e686a701ba255c5e191271f5a2f2cb5a8c7f35c2336c859895d060e256c1f7935706c6641a859d8bb22be01bcad98af12da24b44cc6953d2dfe507c70698552bd2479466799fda6466bda8c5c95d060e254c4ad83ef129e668c87f81151fce3cfc148806f2316696caef99fd12b6462c87682912402253c4a9868d08b61364330866f2bea42c441b90b3228264448649218b3fb43b44a9811534b60c1c7f3868d08b6211ccfe82172022483c839853d0a7e196c8589012b3fb211c4ab86a70bf63e14cfe943722621f74d5b8efb2a356576c44895530fe2564cae841712b965764aa988912a265744ac895d21fe0c1c08a9a5b1fce4062caec95932ba105c4ae595d92ba253c4a8988912aa256408a884712b643fc6fe8e05014605dc8c5995d218e66048768f6708ca464a937c4db3571577eaef926ea033253c4a9845b106240644ac81150f26211c6fe8e05014605dccae90c7256a66044ab8f672c22))) (q (ReplayFast.packedGroup 6 0x3a1c32f95f6aeeb1394afd581fa64251329ebc95d21b62552c3ec94f09b25fba743c95528ea4b8c5ba9a1335025f1abbdc95d12aa40ccbbd895aab53322cad455a7ab4e3a1cc3e895d32762552c3ec95312ba63ac4aa4e8792b2668c4aa55a792a2569c4ae89551d0e09a4b5b987d129e103c4aa914f12b217bc71e51b187b246c2ad3c95d2066256a8a7d61509b2505a743c95112ba5adc4ab894f2ffe255408a840f2d11419e4a7849720cd435686a8952ad6f5adc207895cb0cf4c8cc335825b04a3a1a80bccdb26095adeb5b901730fe2552b5bd6b712aa453c4ab954b129e569caaa895d202e5adc418895109b2215c3c986f3108e0c3c9eb9a07303d453ead3970d12a1569e4ae830f2b4d5d2e455974aa783211c4ab84b70de61f7435385fb2782453cc50977534a5569e4ae901712b64a4c14783e512a25adcaaa95a7279a61441fe8ec9202e550c4aa4ec992aa04049c78ec9119a54b4b3f9337072601bcbe481ab038e070c0d7999b2d62638cb364ec9908e1bcc85b8857129e1364cea8ff51eea22ac23191611e7612b43ee8ec90fea4344c26585192b64f344a796b712a2136480b89570d4e17ec9e098a1286e2554aa19a53216e61443498f30aeb7256c3c9975ab413624481a4ec7929e14f476353d192a220fc9e856b7a02e25744ac96b701462554a6dc95d2126536ac5ec58d12aa5dac4ab593787622552c95c6dd1e0a1cfa80bd55512a6253c80b968312b55336af493031ec64c3ca66501792ba405c8195783a2c24284bc152a192ae253c412870f25415d5e5d68b5f17824b444ab89532eae4bfa80bc95d12aa0f84aaa89531186253c22d840f061e254480b99353256405c4a783e112aa25442078953326a0c3caaa88c308b60ec4134993709b263acc5e895b216266f4147887b10e65554461894f08b650649b598f5068e62b48b085210a4a1bac78292950ff6682439f5937b3462562c95dab72d06256c147992b10ae1bccc9b955120fa445ea389781a0364e32c9bc94f12a664d4b71955512b25c9ca0b989b04765854bf490e1326d405e4a8830f081e2554aaa89531186253c22d8957202e6adcb41895b051e6684bc0868d0d4e17ecaa89275222e538c26c88572e523cdc79f8f7709625e24b9d93372a5a5fa2bc0c94f2f0220dc4aa8959022a103c4a99555202e5a0c4ab89511b0e446ccba914121fd446e42b911b2a821ca4438935d21fe694c88f511b929e5e04416883512a2405c4238957096e25544ac811517de446c682840f12a65554b4192e3175a4b945af955728ca2ed45e08bcb2a262dd4d4b96ad198e61ac8e68c77325a4bccaa48c8b2db66274d5b937d11ce5d8c26b96152056464abb1c847096e1bcc3ee937d0f5e2bc4aaa89531186253cbb1887d228e553c4a789532aaa5a0c6638b5f15b64b5c5d69557176a2f2ca8f998f199e336c6718e872a263adc461845b0afa160c2db8f2325862e24a978f112906652aaa7d4711e46553abb1c8a5114e5d8ccf1578192a2405c4238955081e256408a9781061e253c4a995552d06256ccd0828f356e255c1f088c308b6421cd3286dd209a584482b921b2c2a3d9cc63906d2ec14136aa0895b129e254c22d904d337a4dcc799929b1ce20b7c17292fd12b204549fa942327e60af4863506d88ca41b4a1b511b929e254caaa968312b60a3c4ab8951081e25541f088c308b6209426d911b0e1e461c4ac927f20ea0454bf59ab92562249449587ff2df5405e4ab8951081e25544a9945d129d538ec6094e332ea6a3416f9141868e450288dc953129e1a34272911b202e24c4412840f1186116c4ab85fb1c7a6adc38795f5225e66dc829939721023ad4952555592aa6224aaa96e912bd5deebbd8950a2eb45d47a68f98b41320dc9345a9795b62bc4d409044ae5b5cb4d4b51f787c2104c8fb9a08a27b4c0489e5781af02256289ecd552216592c89e585792b2085cc2b55a59cae0c1c4ae5669acd2257283dda7120f55556c4495550746036cad2894f12a225544ae96e904c2040481884d92b1220c4c5888470de61e4c8f98e970966386c2328f5d0e2211449d994f92cfa48948b487c30c966a22ac4c94f12a22554c44955520621364c3f895d02020984b748d870746036cad2951315b64b8c5d692e512b6331cac483ef04860b8c01d834f15e24eac7d98e67176a5194a0891b5082e2fb48909a1d2fc2255c5e18cdb224e67445e5926f19163dccb5a8d0516ea53cc8259a8125ce6914ab251b5929e25740809589007640c4a0880db12b60fbc1d18243069e098417193ab0efe46d4b3e84d930fe67bc9db88470de63af43ba91770e4e1c94c8c503192ba256420b9030a667211c3d69332aaab55544a7895308b656944a8988912aa25741cb841712b268ec26c868d2aa2255c9018e85335a046493a9a9f20fa1bb47a195e735ca4adc2909a729d0b254caa8905d108e253c34684d908b651c43798e971d0a1c34c6187370e7241a4c52903b210242a48815ae592b6090cd725555ab4a2544c448955129e49bc4a993812aaa136434695512cea2574379884704c20e5ccd18fc5119a67b475e903508c6435c3c987b11e56256ab3ad67531625a32aaac95d27020c4c130839732aa25647e281152bba23348638f67042e55544ab55a5b1122554c55894f12a25694cb688cd30fe) (q (ReplayFast.packedGroup 6 0x20c4754545d929e1054c9d895328ba2542ac0c9551f9e10549e99581205e552aac0d3d32d6e2574819895b1f36253c41884a31f9e0c3c344841512aa6be4ac0895d2066331463b8bc115b64b8cb5b895723be4b544aa8b7534263ef4ca792f31f9e10549e9830f12b66be48e68c8b25f6412c2f1894f344a139432e867109b234145f68af32fc261ac9ea894f27a613946829a251aaa25748198cc518ee2f0456d92e32d6e255c8ef92d512aa2dd4d098fbd329e4bcc7e78415061e256cd7c91cd19164bec82591db0ce22fb4bf0986b260638e426c8af31f86361c4a98b5f19b64b5ca0f97b528f94f569f293d52a2a4b6c84d95b1331e361c66d9446ab034f14ac08ea9309a254c9ea839902023b2c75f9861303a25747e784151f85607678786f3340e60743b88fd30e5a6042d12cfcf082a2574187894f2d6e4f4cd12975b07be0a3cb87948f0d122554d658f0f2d12254437990ab1eea681c8fb570f92aa253cb5b8fcf27a62574d1289572e1e6adc72d987f2a7e44da72dcf0f1d3e669ad12d0332791642ecf9990aae1f09a420a894f0d126b2c1d890fca7ab256c7ed883109464f5479d970f34494f4e7e796b727a6396cb53895d11da256420a93bf11d60c3c4ac995b2baa681c774595b92a22564084830f32b54efe9df89532df225429dfd3bf12a2255418793f526d13ba67748ff4ad4f5a9cb5b895d1cb63f3c9e988ed12b2105481f895d1cb63f3c20a99fb12a940fe81f811512a940fe187894f12a6116c34d895912a242acb7c884712b657543798955287e505c7f699231f5b1c4c3888f23328a40b6a96901b20595a9e4ae8e5b1f9e4f4cb5b841511da5a9c7d6830f12b2042420a903ead4f253c4ad98972d4d3eb64a88847129e42ac4ac810912aa542ca0b8217229e58447d680a5014660ac85a86f3324661843898711024a54b4d04902cb3f72564cfd9416a77f04544aa4ec59d8a4efc79d4e5b9f9e4f4c476895126fa255abfec951096e40acbfe8e5aa34312748d053d392ba4f4cb5b89532066256cb7c8950a7a7253c9e9882512b225740848fcf082a5adc4a888132066256c25196f9248f40cc1cc830f2932491c16399e1344167ee05280a333f54f4e682895912ba2fbc7e784152d6e31dc56d92e3129e254457895131b0e40cc9e9895b198a322cb7c91cd27922d84aab92d91f7a5c7497792f32fc24bec825895516ea51d4c3f91a31ace336cad4577b822a696a7e7c94f1f9e254cbbd96b72ca217bcad38955259a2574a60895d081e17bca9f831b356e4ee426c8950a9833c3c74f9ab735be42ac4a852cd929e5decad396512d6e25547e789530bde1a24966977b2d6e59442f7894f12aa54fc7e795a712ba6adc207831b27725dec74f9650a59b3c3c4ae8e9f356e103c8e2830f259a52d4cbe90ab12a16b7e9cb997d10c662facbed39727423cda966d2cd26426514a265649ab6a43e49cb8f371e4659229dcc95322a24ee48e28fe71f1e696ccbe9adea3ef4cbc89b553fa15625427e7c94f2d6e59444aa8fcf2b4e1bcc787895d061e681c7ba89509f9f3f3c4aa953f12b93f3eb5b965112aa5dec4a789571f9e3a7c78799a69f9f61fc4aa595b92ba253c4ad84a310621e4c48796f93442656ab54cadb129e333c6688cc72f2a5a0cb7f8b6125a150cea1987432a8243ecb54835d23d157ce4ad88312be559464ac841317de5decad391cd19165adc63b8adb25c6253c4aa8b7534263ef49778fb125f659447e78e8b1d1e257408a950b282e25445789a812c2202940519513213642d4b8e97e12db6627488591f71ace530414791b1225a0ff466d926f1a0a361c8b793f512a62d7c22d96f928ee331cbe290d930d6663c667982519c657a4a218d5523ce671caf04fcfaca225544ac84132ef6569cb5b894f12ba0454a85941712a25844b0a80a501463f3c85a8fad305642acc9187130e223c8cca294992a5a40b476a9912a887254c7478e8b2a22230c84054c1929e256cbad88310f265be4a609aab12a547de8fb8958b057253c3bb8fed22c260aac91c6f3108e085cc91944301ca626a7d6c28f1f593f3e4ac8217129e256c25188310f26243cb7c8fcf12a645849ed9508aca35decb5b89512fe25adc4aa8959082625744a789512b4e0454bbd89570bd242ac4239ab7061e59444ae977b12b2104c4a8884712ae0454b5b85e9242244cab28c6f326fe5944389871124363c8abf8c9570bd25fc4a18521ba1fa163c94656519fda662c3b994431e7611949908f372ca26422908d37f34613c26cc5877326f211947845a1792a2211c7f69a173212278c36e940322c2118c9089831ac2a66029bfd37f129d45e634d96792cc63a448bc537f8a7a255c4a7849d26fe3d9c815983124355d6e4ad84a32eb55deebbd840f12b95c3e1f9970eaef7253c4ae903312b620c4b5b84a3061e5dec344895527ae1c4c386936b21f60e64b4853d7929e2554bbd93d71ace569c4ae903312b65dd468299bb1d163a3c885954b2f5166ee4aa977b27ae552cad393d70de6253cb5b89552ef63c3c4ae903312b620c4251830f0d12255ccdd98372a323ab4b5f981f2e915a46b4894b52a8a5b02bd4d2e312aa2dd4d098fbd25de253cb5b93c91aaa256c8ed8cc5239a322c63b8957329e178c979943125f6412c66d8d872f5261acbf09a6917da) (ReplayFast.packedGroup 6 0x41729e9c94f27a620949c4895308b61a6cb5b895f0f4e674ca69895d20ce6704c5599c9251e566c3878fef0de625644aa977b282e04544a880a501460b3c76c91eb295654b48709782b393253cb0a941712a95dee4a789530d36255410b977aa7134f4cce9895912ba105c4aa895d282e0b3c9c459d3ad6e257c4ab93d30f4e253c412895133a625444ae8959021267249bf59d392a61a6c22d97f133a64332ce4d9a312a95dee4a7895308b6255408a94f52ef644bc2c099c9246d4e264ae89592936042418983112bba5a744aa5311abd23d8c9888eb71cf54dfe4af895707321c3c2f48959129e136c76c84172fe221049bf93891fda3cecd0388cb141a4edc4648ff32cfa0c4c83882cf266e11949038ff72056418c79f8f3712125fbc2c7860d254d4f4e9e9967d12b25adc4af894f12aa5c444ae8417022a25448558847347e254c34d845b285e085ca0b914f014660c47d686f31fde648c785982b111221fcc4d93210b023b9c93380e53392416aa17c95512ba256420b89512d6e257c9e99711129e42ac423811512ae17a4bf8937f10c63fbc7f68f23285d68fe4ac895d082e2554b3e9a3f343e3fbc466871330055c464aa99a312b14f4e4ac93d3082e25729e9cbef18ee2b6c971895516ea684c7de92ef1f624f4c6aa8d0512b25adc4af894f12ba361ccd18115191625445789a81239a4beca8990ab108e426cb8e97e12db66274b88895316be1a6c22d96f9198e61acb969417229e029405191a123d660c46b38fad3316648c88587772f3a39748d1572d97de2b6c971895516ea684c7de895d15e26a044a789512a26426cb8e97e112b2668c8e68c7725de3ec464592fb2db6627442381151b0e4f4c6aa8d052d6e257c4ab972d0bd20eacbf8921121f9468e66791a3331d60c687f8954ae2325644aa99a3239a2fbc63b8adb25c62dd4d098fbd25de3ec464592fb12ba2bc4d40894f12a2544c84d971d2fc25b6cc4e81151b0e4f4c6aa8d0530fe5cb4a0b80a5014647acb88572d9ace25444238bef2d6e257c63b894f12ae56c42f4968b18fe663c9bf8cc72e5a333cbce910b2aba118cc1853d392b25adc4af894f12aa4f4cd0b8217204a58444ae99a3082e5a744a89615014a028c85591a123d65c444a9845b118666b4a218fed32461c4c388902d1e4566b64ae8417335a4fac1a49390b42f25544a7895927a65adc4af890d12ae17a4916922f31561eb43d7895112ba668cd0b8951108e1bcc7845a1792a6230cbf8937f342e3fb4389871134a64a3487e4f0992ba253c4ac93d312a2255c2f4987f07325d2c9bf8fed1e121c4c3888f23276e4462d0bc95712a212dcb5b895f0bd2253c4ac93d32fe24dfcd0b5711ae226a2aaaed55d12a14f4e08b80fd21a95916c3496449f9f2564b0c9416a34346844a756b7ad6e3f3c9e9945d12ba0c3c498894f104a1054409903312b6128cc778953248e5aecc1b545da8ba253cb5b93d30d123f3c20a8955312e2574aa186f32a0e3c3c7b888eb1d3e682c94e86f312ba0e640809a0727ed4a764a9845b0b024a7491b9aa5328a4c847714f719ee22554c4b95072a964f4a7b8c94f2d6e25549e998972a0e3c3c7e7841528ba550c4ae89570bc63dc4a1884b50cb219749d097a9356e6974b248952af532554c4b95071ace253cb5b8fcf082a51749e995431a0a3a2c747910b2e125ea2cd0c94f0d124f14a3d5507929e5adc7e7841528ba4f4caa1895d30fe254ca8383ff3342256c9e28e9f21b5541e20a89570bc63dc4a1884b50cba3e3c86d9ab735bd550e4ae96892a8609a41d89aa512a663a42c09506b12f0c3c4ae54918bc618ac2c694909d53253c412868912b6128c9e2878f1d52254cc4b9282a96352c4762545d92aa5174b5b8fcf27a6257420a830f129e1a24ac091b12be66684a1983ff0de66adc787960534b20c3c20a83990202681cc30956112a16966d128950ac0b253cb5b8fcf082a257418793d30d1256048d895f3334250cc1ff8f0f28ba1bccd5b88eb2c0a0c3c20a83990202681cc30956112a158164a9845b346a4a3c7f6849732fa5814d2c871334322542d12c953129e1a24855982b343265f439194b4a8675adc4a793d32362255ca198fcf12ba5adc4a793d30d1256048d895f3051e255cada945d356e2554c3f8953344a690c7c79648b48720dc4aa987f12a64e5c4768a050d121054d2193832ff96896ac0895d28ba6adc9e996b71f9e46c44a789572b6a2554c3f8953272e116c20a830f0d1257cccd08a05344a68d47f68fe71f1e5922a19c9551e1e669a7f3d20d27063f9ca1951b1ab023a7c9e9545da7a63f3cac096b712ba68946aa830f129e1a2420a945d1d3e57cc14783df334246c4a4783fd35f151764ae8fcf2b02255ca2e8954b5f3359c66d8269082a253c3448e9f2be60a3c4988f791a0a361c493892d061e31dc56d92e312aa2dd4d7c993b0762668c9b58f0f3426331c4a98b5f284648245f68ec31f7a116c96b91631e9a05949779a29170e3ec4be3971d2fc2552482594c5105a5b84bee884912a22bc49808f7d2a26468c71c8bc31f7631fcd70930f30ba602aa62c41504d20c3c4aa83b12846253cc9d895308b61a249049163140a3a7cb44938311da24b4d1a928f298a125c757945d1e765e0c85092bb0dd65b9484786b4abe7253c4ad95f30946))))) (q (q (q (ReplayFast.packedGroup 6 0x253c4a8895712a65adc4af93d32cce256ca598307076209a49b598f127160e541c899e7223a0a447bc89570c22596ca2d8fd11c5a4082cfac905118267d2d24c95f2c626922d00ccdb34023e22d27d3d32d6e693cc55991f2c4e25545ba9a4f082e2fb4c5595c71a0a524cb13895330fe2552a49cd671d6e31dc56d92e316c2555c7de92ef12a651d496b97c72e3a4bccbf095492d6e257c9e994930f26331c8258cdb33966b849828c7f1b0e04044a7895115e2544c26c934125fe6174667982519c657a47b1972101b64d84a9d9af2ab8f693cc5596b72b8e4b2463b962712a62554a3a8adb16c2555c5ba92d7349e105c5f6904318fe4b8c7de97c72e3a5f84b9192ef25e65524d508bc312ae4f4c66d8d052d6e253c4a88af12a263eecc2e9525260a4b3cd2793d331565adc4af92b30bde2434cb1922ca567589c4a9895512ae4fe495952cf9ace3adcd309753198e2eb46679127304a466caf498671ec6361cb9052c9ac4e254c4aa8b6116ea693c20b8bed18ee51d456d955725ae410c63f92e31f7a5f1cb8e97e12e464bbc97995493542336ccc792f5260a2f0c4ab93d331563414b5b895f129e254457895131f765e5466898252bd23d8c96485ef121a658c91655c7a2ba256a964ccdb2aae4b5c821998f1786255c7dd979519a2338c8e68c8b18ee2eb496491272b8e4b3c6c392bea567036c959990d220d693e9e99a4f129e13644a8571b92be1e4ccd095feb4c3257c42b890b0f2643c2d27d3d32d6e257c4a78951108e693ccd39569096e3e142329a612c4e254cc3f8954b4c36984a885a4f98ee693c6458adb2c4e2d84aab92e31f7a254c4aa947516ea4b5cbe3971d2e365b6c4a789512a262bc44ab8bc31f46663c97a91cd25de4bcc97d989d108e336c68293d32d6e257c96589552c4e61fc4a952cb9ace3adc42b86f3216e361c96585ef1e1e5a2cc8f960b198e570c4938ccf19c6573c7ba88c922194b2e8e68c8b18ee2b6c9718b612aae3ef4977895312aa51d45ba92d72f8e5c7497992fb2e365b6cc4e894f12a2544c578895717863e8ccc792f5260a4f4cb5b8bad2596449cb4a979517da334499292c9304a6204ae39646b49f589c4a9895504d25002945c95f32ba4542d66c6f310ae253c22d8ff530b66b3445288a71e52185483b928b0b76693ca455627ac4e253c9e9868d2d6e257c4a884d920365ca435390770b5e41749be501b95b64b8c4aa8b7534263ef49778c772c4e2fb47d8894f12a2544cd408af121365c74bf0954927a6136480d94752d6e257cc4f88571ace336c3468d05208631fcb919aa12296255480d894f12a2255c08096b712be4f4c4aa868d265e554483e9471271a16b42be8f65223a675c846514bb31e5a0c9979551216e4bd46638d8720fa51c466795c3229616b42be98bf19c6573c493908d19de33c43fb97dcb36b257ccda87ad320165de4af932f2e5255142fd845b0d1a510c3798857118665dc3d796a131ba5d447f6875931a965de997885711861a3422d99770afa5514cbe8f230ed21d4c9568ff4a037253c9e9868d08b65adc4af895111864cbcaa89116abb3257c2fd9a3928c65762ae1ccc7331e333cc1290172bd23d8cae1589fac4e253c4a893d32d6e627c80d895f12a2136499795510d1a5fe44ab91f728e1406eaa8895f265e51c48fb93c0b13f253cb5b895f27a62544997955111861a3422d9116a3ef2554080868d0b5a15f488e908d02ba53d288bd07d222d5fe64a88847334e1a9c25b876120ee1f6c3d79396b36b52d4cda97f8b5af5b8cd6b544ba89647dab13d3d312a2589caa8894f09b2105c461845b2d6e257c9008847265e41f4c4f93d312a25544b5b895f265e41f44238955022a230c4a7868d08b6085ca9486f328e24e347b2901b024e6244ca391bab13f255ca5686a7096e58dcc4f9569208e4034c958e1d0f62599441b8e26ac4f25544a796b712be4f4c20b920131d6256c13490ef2c4e085c4a8932f04fa554483e959128e23d949c656279092254426c88c308b6255c2fd86a7096e589cb1b94ad208e45843d8998932554f4e4ae93d32aaa253cb6f88250e1e66dc9c489531186116c4ac96b712be105ca7796df2d6e257c3d3895512a23f3c9be8956a9df215ca779379223e6054840961131793f3e4ac8417282e3f3c16793eaadbf253c9c4895327a65554b418cc72dbe255c8938bef175a2b6c5af9557176a2f0c5e596b52326663c6678d0512ba2544a898af125a25bfcbca986718ee4b8c97294652fc26b84c12895918fe5c8cc968fb12a926a8480b96b725865b7c4ab895d12aa256420b9417014643fa961cd671b0e4c428c9c95533462562ae1ceb72e415b7eb5b895f1a0a2fbc63b8adb25c64f4c5d6992d1f624b949c48b5f2aae5194bf0954912a655544ac894f12a22bc4b6f95c318fe5c8cd50895d082e5a0c4238cc712aa6b8480b8d8719b6215c8c9998f199e609467195e91ec64b0c4a796b712a225744aa8959022a211c20b84b712be43fc70280a32e4e40aa961cd672e964c44c6992c3240a2f048a7955ca3272554cd18958a0576604815846523255de6bbc921521f64eda90ac8250e1e66dc90a974b29294e264ac895512ba105c9c480a329b567e620b99f8b3a757a4b23cf632e435f94b9098ab2c8d4e264ac84171f3940364ab87ad201a) (ReplayFast.packedGroup 6 0x66dccfc95fd2c7252bca1b93d128054936bbc974b0de63d9c35298152d96493482890850ed2671478e8f50b2b331dc5f78adb25c62eb4972895516ea684ca3297e132b2322cb6d992d1f6255248e6989d27a625640bc895f2d0662ac682816b17822ed45e5895702ee05d4aaa9707129e25746c38115266e25445789a812a264114bd7998f25ea405cce993d312b205dc87f59d39ace3adcaf886f3198e333cc1299d330ce43f4bca88cd2dfe67547ba8463290565664aa93d312b205dc0ba968331566562b41c95527a625644ae968312b2257420b8955022a5a22b41c17502ee4cdc08a841702f25554b839683343e48b4379839924255a0e56d92e3175a64b463b8bef1f624b944aa8b7534265194bf0954927a625640b58bc1176a2f2c4a789512a266a0457890452f5e31fcb919aa1331e4bd480b8d871a0a05dc0bc955512a65d5cb419795198e3344c339825349e43fc6b3521390da5732bfdda4f2ff6619a9e9d3d312b95ade7a7990ab49f3adcce955c3998e619cae153d3929e4f4cd2796b71eb2257a9f3d87f198e361c9f35a35910620e494f527792be116cb2487ad0e1a5364878944d1fe63cec48188c91072385c93b855d12d539764af95b51e5a3a04b2454918de6253c3449491343360acd0c54f1929e2e1c5c494f11cba1774a459a34a18344048c888c92181677656d894f2f6a5f1c57999f31cb94e5634485af272a3e3c83b5a31b3e6211ca079491346168a64a7845b0d1235dc6bc9979345222f445d99dd1fda484c79d5a4fad6e4f4cd279889129e2544cf9966712aa5f2e344895109b21a9cbe5895f0bde4e0ccd384b721563e14787846530fe1a244a9845b34b652d479b90950c5642043135667b49e62249e9895133e6253c26c951315e2599c8e68c8b1aaa3414b5b895f18ee2b6c4aa8b751f6665eca989a81108e4bccacb92fb2db66274d7a9013315624b449399a11e4a361cc3f8cc70e26359c787986b0de6662cb0590171e36442c8a4910d19b6507a809daf52cce47346458c7716ea65ec5788adb129e2544a8989551f6654c497992fb349e6224d4095972db662745e1909b17964f4c42389572d6e257c2f790130e26271cab08fc312a9558678790b70de655847f9960b1e36681c3bc967d1ce9404e4aa96b712be693cc44894f27a667cc26c96670bde1a246aa8d0518ee3c9420b8bed270e4d4c86c8c7f331e6a54c3f8d6733ca5c6c6c38cc7199e4bb2792c1010732613c78786f3276e3dd2d7ad667239a322c63b8b7532f62bc456d894f12a2544c4aa8fb32a624bcc97d9a4f31126a04acb96db313a2f0c84d8bcb27a6211cb5b895f2156255ccf984d90bde254cb7c955112b6331cc359af5315624b44938f250e26404c4ab895516ea6a045e1894f12a2544c56d8af11f66426c5e59667239a322c63b997b2a624bcc97d9a4f3112565cb6d989d12a65be4663986b27a65adccf9895b35ea62ac4af892d124e3c94389845b108e42ac26c8689223a693c84896b712be4f4c4a798892cce2544cf98b753502255456d8af12a263eccacb8bc321362f2c8e68c8b18ee65eca9892f325f65b6cc4e89532df2256c6639af51b0e249c49698ab30d6116c5af88472156255c26c86891a0a3dac3378659272e696c5f6975f21b24254cc79477215242047738581199e3eec93398252f2a6b9caf499fca23b4474c97871312be254c22d85ef0d123e3cd188ff321626b7c39598c2b25f49d4808992ea0273c3c3798fef33163fccb058f1b20261de48dc9adf0f5a43c2792cd8712a2693cc4489532df2331c4a7845b2cce4f4c42396b712be42ac26c85ef0d123554682940f1ace3c3c379960b1eea68a4466979d21fa333c08a8f25331d503e4a7884712a65894aa8845b09b21a241d5830721fa63a49c194b521623e3c79b8f233056503ab12c5ad272e63c479186ed07563c3c9d95af592a655444aa884712be42ac26c85ef35ea1c4cb12895f2aa242ac2d6905d33815896b128f8f3382662c3d69adf20256bd64af85ef0d122554d4f89532aa242acd7a895f0b5a4174ce05af5b5ea572cb1284171f1e43bc3798ef8b25f2554d2d992f29e93be6c5390fcb25f42c4c9790129e4b2fb486c51ddb1e24772b33c94f2d6e4f4cd2798892cce25444aa95ff89b21a244af85ef0d4e6bf49c19688a8f7257c4aa98eb0f2651ecaff566784d25adc9e99a4f31122544b33894f12be243c26c85ef12aa6684916967d1e49599e6639a4f31124f4c4a899f3129e1364a898af11786255c13496b712be17bc3448d551a0a31dc56d895516ea3ecccbd92db2a62426cacb92f31796552482596671ace3be49d793f9020251d4ba19371245a664c48489031b0e4ff4cd18bed270e480c9a990d916c26794aa3957e9df3599c6b38b75129e25444aa9a4f31120ec49e984d904d25adc4af85ef1aaa34144a98b5f3346480cc558cdb198e31dccbd8af115b6253c4a895131f6654c497992db2b2e552482589571786668c5f698db35c2405c63f96b712be4f4c2f784d90d124e1c6c3845b33e663c471e97c1124e68a477c9149236e4692abfcc7f1f765c8cb22d1a52c89480e4af90ab24065bc4abf886134f946dea0f91b71f75599e4aa987f12a65adc4af9a4f3112253c4a893d312aa42ac2f799a32cce62acb78886120bd599e4aa9a4f3112)) (q (ReplayFast.packedGroup 6 0x59f44aa941912b147fe8ff988f081e2572c47d1ff12ba623c0808954ab2b333c98798592b2a4aa28ffd9592ff247fc4af879323f262aca1451f9b2b247fc8fc8954a3ff25748ff895928e6106c4aa99592ff24f4cb838269343e5a2aa39d3d32e0e5fe4cac947323ff2564208895501fa0ec49e9818d031647fc1cc9240a8e7257c4879472b2b32574cac840f04d265644ad828f254250044ac90d51aaa253cb8b83df061e254c22d97f927a65c1c4aa83b12a86548471596891c7a4dacc78938333ce3d9c06e99b5136e0624bc790b326b24ae411d990735f239ccbc559b5929e5fe44aa92a112b24f4cb8397172d124e0c4ab86a712a14356bfc894f21aa2554d529688a8036564207826928022552950d95902f24f4a7f8c95f10ae3fc2cacc94f2ff265649e997072542254ccda98ab12a2480e4ac84d9240566d64ad895f336a3d14cac89592af24a844a997f9129e5c5c344826912aa0ec4c7890771c8e359c6c393d32e0e47744968b7515b62d7c96b8bed18ee4b8cd098fbd25de3ec46828d55198e2544578951333e657fcbe0959717866794aa498db209631fcd7097232f3a333cc2a8fbb1c1a384ca3b967927fa336c89e4e4792aa5a2408c93d31c8e3f347b3894f2e2e116c1d882692ff20c1ca5998cb2a8663a44a88e2f21de0b4ccc48849296e4314a63990b0a42430a950d57932b23d1468299b51aaa331c95090e530fe2552872cd6712be5fe44aa8959275e4f4cb8382692e8648b448189091b0e417ccae947502024fe45f68c7715b64b8c5ba9a131f7a4bbc7d883b1129e1a244a88af13502544c87296f133e61364aff93532086565c8cc8b61270e2f0ccf2954718fe55249fe8fbb2e466a84b2252a192aa09a4a005579b2b225544a789592ff2255caff8950b2b3668c4aa4f4592be253c7ac895933462552cdac9552ff2253ccda8f4532b24ebcc8f5959a896257a7a2d9a312b166d6bfc93d312ae05ac4ac894f336a4ebcc8f59b592a6230ccda52a9a65a46a495498ab1e895fe64aa93d32aaa5c1cbfc9959341e05c44ae93a3081e55e4950810129314a864a784e512a6230c95057f992ba361c9e997f902e2255cca88c7712aa2b6c9718b7534262eb497294651e4e4e6464596db325a52b45f68fb12a924734c4e840f27462f045da8bcb32b25554b83894f12a22bc4ab49a812a26136435384b71f0a3b848228fed334e4514bd79805331e331c97a8ccf304a5d5c0809498aeaf4f4cb8397f902e2255ccac8ee1129e3e1490295132aaa3adc6b394ad17da341456d89532eae3b1cbca875b26466754a66595192aa0eacbfc831b081e4f4c9d1817112ae05fccac9555129e6544cab936b28463d0c4a990fb0d1a66f42be95452cc21a9c4a85399aff24f4c9d1817132b255549cc8955081e253cb8b895727a65c1c4a789512ad2669c7c28ee11e761d743b48ec72fd2254cb3e9724a7335fe49e99959129e103c9cc941512a54e6620793a302e2255c34693992e2e59843538950aff32574cac97f912aa445c0809475239a322c56d92e3175a64b463b94ad17da3ec497d92e516ea684ca3297e12db662745da895f2aaa4cbca29894f33ea4f4cb83895115e26a04a8984d90d4e12dc42399cb334e31fccc78465352a69246638ccf2b865e549638b6108b61a3446198f5270e16b49cb905d267642b484390bd0dba5ceca1b81b520226b32763c8c3129e1a3422d93d32e0e13643538f851d8e3b84a015117b2b2253caaa911712a15fe64af9453129e6564aaa93d32e0e5fe442b9977315668e4916887910da21d48a3918d1e466422cbbd55532b2514cbfc895d04d265dca008954b2ef253ccbb8952aff325744a7955532b252b4a2989552ff209a4b4d57f992be4cbc4a9868d2e2e5fe2a29d45312ae449c5e194ad17da2eb4aaa8af1129e2544a898c7712aa2b6c9718b7534262ed45e596b518fe6a0482296ff30aa5aa4bca92e534065f84b919525325a3ec4aa49aa132b24f4cb8395f12b8734146c395c3222e61fc6b3511792be4cbc4a9845b0d1a230caa89116a8a731dca568bed12ae449c5e18bad12aa2b6c9718b7534262ed45e596b518fe4b94d0197e12e462bc44a789512a266a0482296ff2a4a6154cac84d9325a3ec4aa49aa112be3414aaa93d32e0e4cbc4ae94533156361c80b928b295a25544a7895132b24f4cb83955512ba514cc55895f265e136442b8f5ca517359c42b9a61198e4a2c667895316c26094bfd4f5da51661fc4a9545392be555499793d312ae05b40b7945312aa253c4a8995907625a240809aa5023247ac4a98f5d2412116c3469116a95b4f4c4a797072aaa65640bc816b03c6077c4aa958592be255c4a884d90d4e5614a5699a723a23d948df97311f0241e4cea5959a7a625640bc816b02ee26c40ba95552e0e253c4aa9959336e4f4cb83955512b205e40b5995912aa25740bb89b102ea253c8ff96a2b36f209438799b7107a255cca4895f0f4e257408a895109b649bc99b892512565de44a884db0e1e257408a83ab27d65864b759639286e4f44c0a577990ae1bcc91797792e965b2c47f86a52b323d3c807594992be1e9cc5599492c055a8e4ac883d0e1e257c4ab87a712ba0ec408a895109b65a8c20b892512565064b75967d245e23fc926895d076204544a884172dd6506426d88250e1e) (q (ReplayFast.packedGroup 6 0x255c83093b30e261c349b590fb296a5514cd353b3929e41844a9845b12aa56d4aec830f0de65db4bfc93b30b02629c9e993a32bb1629e9b598a7354a679a9d9d061129e254c4aa95b52eda5fe478795d9051e0c3c4ab93d3276626ac9d1894f08b647fcc74962d129e5db4748982eac5b3fb47f98743106e58b29d9c94f2eda5fe44aa95b51e1e41844a995d9051e0c3c37993d327464ecac53d4ab2a5a3b7ccd553b3929e116cbfc976d0d124374a5593b3314e52c4b168edd263141864aa95d927a604049d19498ab6b4f4cbfc95d9051e56d48309acb1caa2552a58c94f2ff25db4344882509ca52c2d65c94f2eda57644aa83ab2ff21a249e99acb274643f271bc1e31c6d39561ef831b032605fc9d18e55355d56d64aa95d912ae253cbfc976d23fe4f4c1e08e9f356e56d4787964912a604049d19498ab6b0eac1e283c10d125c1cada8fc30782078c0c6818b35193f0e7e18953272e48347c7997d296a4e8c90455d992ae253cbfc976d27a65c1c4af95d912b64f2441884a32d163e6cb18890f12ba61e4b3e95331db63b4ccf3819703260d42aecc94f2eda57649e981e712ae5fe4c5597ff12a157664ae894f2eda576426c8950abb3255cbb6894f2ff22554aec89531f863c3ccd355d9a3fe47346458c772ff2255c8ef92e317824b544aa8b7534263ef485292f325f6257cbb693d32e0e253c4ae95d916be512c6aa8e5d17da5f84b6d989d2e36137ca31892d124e19ac32e92811ace3c3c37990f91cda68047918d79305a5134d1a8772ae3747fc8e68c8b18ee5fe44ab91df25c62f0496a895516ea684c7de90a525e64bec72e8bed2fc25b6cc4e894f2eda257c4ae95d9289635545af92d71eb23414ada971b3562361c663986b28c6249ccee95b1331e333cd14894f2eda47fc4af8f591a0a2b6c971895516ea684c7de90a51cba2fb4bf097f912ae5c6c663986b27a65c1c4ae95d916be4b5cd58944b1aaa47346458c7723be2f0496a92f325f65b6cc4e95b50d12361ca31892733ba56c4cc78ccf304a57a480b8e39212243e4d1895931e462bcc98b93951f723fbc79b905d25be4dd4a6c91a9120635fca7897931ab6619cbca98992322654c8805a299ace3c3cd14979ca5035fe44ab895f27a65c1c9f2976d129e138c26f91ff2896116c34483070de643e47f794311cda5514791905d26ea68cc94094d91206690479d8ea52c9a385ad00d1ff2ff22b6c96b894f2eda136457997b52b6231dc63f8d8712be3d646829a00b2a722fc45885d10ef6654aceec9572eda5fe49e9970715b6253cbe397b533ba2e1c5c48af31e9e3854353862f3141518e4a7976d12ae5fe49e9970728c63cb272ec94f2eda255cbfc8e5d09be138c3388f2c9cbb25544ab895f2eda47fcbfc93d32e0e253c72e895527a6257418383ab278609c4137944e9cbb3c3cb248e5d10c21984496892728624f9493b55d9abb22554a3a91ff239a322c63b97f912ae477c56d92e317824b545ba9a131f7a429497992fb129e5db44af8f591a0a4f4cb8391fb17da5f84b6d989d2922136426f84e315e643e47968fef2a8a3c8c82e865d2d165364a188cc7232261ac96d971527cd52468ff91cd191631dcbfc895723be2b6c9718bc125aa25545ba9a131f7a429497992fb23f62fb4bf096db313a57646aa9475129e5db44af8f591a0a56d4b8d9ab11b0e3f0c6638d671e1e61ac37990f92c92397479187ad10c2249ca4894d926ea68a457989032f3a430466792db2e8947ee4aa895f12ae5db48ff97f927a65c1c4a791fb1f863c3c87c96491cba3a044308661125a249ca20943124ef39b493b55d992be255c4a797f92eda4f4c99785872bb21a244aa895d35965c1c0ef9584abb35764bcd866b26b65512bcdd76d129e5fe499795b512a24e5cbcd576d92b24f4c0bc976ca5a72544423853d25a55db64ac976d082e2572bb6d7f92eda43344a996f912a14336bb697f927a65c1cb45895d12aa687c4ac93d304de09c4a27576d92ba25649e9816b129e2544a898af1198e257c5f7895923fe473464597f918ee2b6c97189571782477c96a895516ea3ec47d99a8125f63ef4852909b20965f84ad8986b331e405c66798251b0e336c671976d12a62d7c22d869b219a5fe44a7976d12a62d7c66391ff17de2bc456d89512a26255c4aa8fb316ea6a0484d95b1331e333c66d8ce31b0e4b8c7de90a52fc261acc1291cd191631dc5e091df25aa3ec497d904b202e12dc4af895927a65c1c48697a50b0e3414af48f632fe259ac6b3931131a6619cae2979522f25eb2866cd552fe24c2c8668d052bd250ec73d920530ce59e4d56566b822a0eac87e826f04e2513abb6ccc723fe5fe45f78af115b6253c4a8951312ae25547d98b753502426cad8998f199e336c6718d8725c63ef485297e130d660948e68c8b18ee2f048ef92d51f624bec825901712be2564bb6987f1ace4df4b3587a71a09433625b88472ff2253c41287a70e1e136c866982b284a3c343a357a592a6230cbfc894f0d36116c4ab93d32e0e209438784db2f4a63b4897576d929e25444aa97f912b204544af90ab27a65c1c9979093031e05d40bb89571e6a5db479e8f6730423cda8ffd1ff32b2254ca3d895d31d62552a3dd47b27a605e44ac547bb2b25fe48ff8953129e1a6c4ae947b2ff24f4cb8399592d16) (ReplayFast.packedGroup 6 0x6a6cbdf50f7a1ee58344ae50f7a1ee0b9c4ae8417013e255c4a884b73346211c3798feb05a61c4ccc5961aacf744c4b3d50f792a2255c25b90f712be1e9cac5561b813e43dc4af89570bd2257408a8f552c3607fcb1c927b02ea5cf499b983caf7f2bc44a897bf2c0e4112bdcd1cd198e5ee4d434ff19fe2257ab04c95f0f3658227f8c90d1fe141ee4af87a729a641ea78ac5f53381408e3c987e4ad97253c4a8884709b6557437987a72d96255425b95d912ba0e5c9b595cd276e508c8118f15228a163c79d86a52e02433c7908774a57b257ca69890d10e23fc42f992bcacd357644ae8261108e0e5c37981152cd26554ae693b728460c4caee976d21ae50fc2318fed0ed95a2e4a78f0f334d60364ae980d2bb157b618795eca67f256c4af8793121e257408a95d904c2105c99f968b304e43c4b838957282e02940518e9992ba3a64aec5593ae06564c97056a5a096338ca0f8e392b9e622cbd7da792f5d4b8698292e12d495ebebd7993d2122359aaf7c95d2bb2381caf7593d9f4a64f2bd7d7e526264c5c7dc92df34c74c14c6c9a6328d964f698b9305327969be4ae95d9073e04049db50d9abd25c0c9824fd9929e11547ec5a639d6e3552cb8d97134c5528e7b79a62b2e3684ccb84fd98a7e3f627c2c4b7108e3e14a515ae9b5d24364d3797aeb2631e4cccc9426b35366a479c5597a83e60948ed95969d133a24c9854759786255c4a98b6128ea3eeac6dcbc331b6255a84dcc8b2f76426aaded5bd3139487e19c834b243d688e6459a22b01f42446b3946ca1374734d6957d9a39a5f62acbccc72f6d4c0666d9740abc70bc410495e29c0737f47015a13a5c6684c4aa5a7f92aa4014d3f52c59b024b12c6ccd8131b14b866bf92e0a60b35fcc6c572399025c8a996cd8726594c5e6c39316a5bb361c96e5741ae824c12825d04b26096276c4e9300afb35f64668572bac2207fc943509fb15613647b3909eb2c365844a74efd9d4e1c4c77e4e1b9c36257ac68c53f31a16bbed77972a9f673eccacb5735ae6a257acaed95d12bd40068008958a08b41144aa5985b156661296dcfb316ea4b6c84d980f12a93dce9788f72b43b68747b9580fb01e5114a8252499eca4922b8bd717129d3ede7db918f04c257b2bfcc95d060e4e02bb6c7b10f4e543a7d9cfb312a95766aec976d081e2572bb6d76d2bb262acbfc895f344e331c9e991ff12ba5d4c6aa894f1eb23414c278e8b1d1e442c0f38bed239a322c63b92e312aa2dd4d098d871f7a4bbc7d892fb20965a6c6b397cb2a625f84c3592ed199e663c750894f2eda5fe4aec93d32e0e62ac0f3920312a13a864a98b6128ea3a82be5c94f2eda5fe44aa984f12ba3a3cbe5569b929e4f4cb8397f92eda2554aec98ab12ba271c0f3969b12a6480c4a855d9a7a657640b8894f33ce254c22d947712be253cbfc976d0d124f4cb838f9b2d1653ec7f75477998e613ccf3895328ee2d7c4a7976d12be2574bfc86892476116ca218d551ace361cbe359e792aa4f4caec984f12ba0e640809093284609c48af5423a76e3af4922523b929e4f4cbfc95d9309e25544ae8307075661fc4a98581247609c4137915ea47748eca1199e6af8f47fc8e68c8b18ee2b6c971895516ea684c7de92ef25ae5f1cb8e92f325f6412cc278e8f1d16442c4a7976d12be3d6468295d92ff2254457897cb2a262f0c8b68fa3346d613ec27895f27a605c4aec584fabb24f4c0b8894f2eda5fe49e9970712ba613c0f398ab30562554bb693d32e0e2574c2797f93156253c7928f0f343259f491689512ff2240cbb698ab27a6079c8ff86f32e0e253c26c90b71eea4d4c464948b2d6e46e2d0cd1ff129e5db4bfc89551e1e25743799a071eea2542c15c95324062542792d87f12a9613eaec93d3309e09c4137915eb09f253cbb697f912aa613c7878f2512a2254c8ff86f3129e5fe4bb6868909b2211c855982b216e3dd4d0c95512c4a23243868f231fde6894a5a900b32164314462871f1106645ca614f25929e47fcbb697f91e4a2542c27c9552bb24f4cc27827104de457ac27c951309e5db48ff97f927a65c1c4a790ab281d68668ff86f3129e5fe4bb6868909b26862aecc94f2ff25db49e997072bb256d44ad895d081e0c3caf98955286241844a98581278a195c9d199e726d557ceaf98ea91a0a57644a797f92b6a4f244ae830f23fe5db42078d871aaa255c4ad963123b6128c66291df15b64b8c5e092d50d124f4c63b895516ea684c7de90a52dee4bccaa4986b20964c0c71c906112a62d7c9e291672df24b5c57997b51c6e359cbcc93e50d52197c32e8bed263a56c4cbc998f2b294f96bfc895727a65c1c9f291ff1cda253cbb689551c6e3c3caec95b512b641844a9845b0de6128c418868920ea50d43b893ed2d26593c46588c50b1e4a7abccc7131e464dac87d94b49c6f253c9e997f923fe5db4aec95b512b64f244aa906116be254cb7c8af315b62dd496b97b51aaa3aa468291db198a4b8c4ab91df34265bdcc358c7717824b547de90a525e6552482593031c7257cc4ae840f1b0e38dc5f695b1331e333cc2c95e92f32573c66d8ce2a0c32574187840f07324e8c9b555f3ab6a57644a797f92eda1a2474f95f29d5325744a797f92b6a5764bb684e51d5156d64ae95d9081e253cbb697f912aa56d478795d9061e)))) (q (q (ReplayFast.packedGroup 6 0x5194bf0986b283e622c67197b728f26ba45ba92d6b33b65fc7aa8207333a036c1cc95e72ee201acb824f619ec262ac207895f0f4e683c8de9065235e1824bdf4f6181b665fc7aa8f6126960404a4c5a0f8de6257cd0787a729a6181c3049572a6db4db449894d31f7d5266b1f949922c94d2ecbf82070202667406d8399269604e49b5803729953d86cbf8f5529ed4596d30895aa37b65fc7aa8207333a036c1cc977123c1633e7aa820712be103cc6795f9216a46f2c67c95f00d60a6c04c98cf034606c48b2597fb1fe257ccbf8f59129d65fe4aa98ff12be1e9c7e0895726fa2542c7fc40f31fd6676cce830f2aaa3c04b3e93df333a532caaa8f01061e257c4988f3d2aaa6aec4a8997f1ec2256acced5551e025bd44af9a571262667430383ef12b662c4ac75a578732036cd2b9458a9975554780967d061e47ac4af816f12621e9ca659a989f8f256c7e3981aac3f256c485961ea73723fc4af58e78f4e257a85dd2292176639aa16d8ab2126255290fd8ab12622564188949aa4d7256caec823d1eb649aaa93c95b00ea0aec936550b919a616aa94c1152a52542ac49cf6d0082624a722d26d1c463914a93581987c2606490f942c9cf339e44ae51d99cf2257294bc3db07ee0c3c1ea500792ae401c94b53cb861e09a49e591aa9cf3255473c830f082646acb0691d91cf2254404f841303fe0454147939b12b547668ec941927822542986c94f12a21194986539ba7365dba73cc95d081e63facf8d9f112bd3d567aa9ac6aafb513cabe8f34b33f667c4ac5aab92b608ecd42504984e204648245263807a498aa6fc9530732537a731c95b05ce3d7aaaadac72aa95bd6b7a8e6335553d5687b8f5512b139c67388e791cd54cfe1879836b1ff63fc4aa51bda71e3f7ab9ac3e12e6963fe4ae95d904c263fad63dac712b6253c8de961512ba254426c84d7108e256420b8955022a4cfc863910f1ece255ca5484b7250a53b42c7858d31f56b1ed63895f129e46f4b0a895d2bb21bcc4a884d9108e256420b976d291a255c0b5941712a96b1e4a791bd2c2a6b1c4ae95d9081e3e2a8dec95d237a256420b95d904c269bcc06895112aa257c4ae91bd12b2105c8419668b4df255408a95ed267d60368de89592bb2257420b8261301a04544aa51bd92ba57648de895f0bde69bc3c9890f34aa62349c08954b4df46f44af85ef129e1a244ae95d934de4714c558417250e2554d5291eea38b69bc4aa91bd12be17bc4ae95d904c256948e294b8b4df69bc4ab968b12a969bed378adb3156253c34491bd12be6b1c4ae841716ea684ccb889551e1e17bcba98d5517da359c6638d052106322c971895115e25a2cd408e8f2a2642dc901935334ea51d47d998db2e465eec84d9a231ee64c04c128e392bd25c0c75593171f724b7ccf29304b4df69bcaec895d072e0984acf895d0622256caec839721062544423894f04c21bcc4aa8f0f1d1e582c14898bb276e5822b05c95b2bb20b8cb0593733285582eaec895b12ba09848de895f0bde25444a790832cd2480c49388472c160c441cb845b215642dc3448fd92e32150cd1987ad272e41dc290942321061bccc9388c912d61fe43ee5423b24a508cd7281192bcd68ceb3e895b2bb2090c8de895f216e211c2f786f312ba68cc917978b237223243f28ebd2261567e9b58954b4df254c4aa95d912ba0e7c8418951108e0984379894f1e1e0404d378e8f2c13508c7f6876ca37b25544ae840f2bb20984c7f4e8f92a2211c7475ac7b58e256c8de895f2c1224c44ac933f12a946f64ae840f2bb20984c7f8954b58f6b1c8de841712b946f6d638955237a567cd6383ef2bb225748de8fb712aa0454bb5816b2dc65a740cc819b2ab257644ae839712be534c3798ff12cb217d438c98c3257a0b8c9da95cd1c623f5aaacd55906225772acfd5d912ba420c4af94d30f4e04544a789572b3e6704495892504c25b2a8dec95d358e255408a95d904c260327dbc95d358e105c4aa8fb712ba6b1c4aa8115210620f437995d9129e0c3c1cb870f2cfe1dac8de8f0eb58f25644a79ac72dd2103c4ae5ac79eb2257ab74c95512b23edc4aa96e92bb13ede4ae95d9129e257c2f78fb6a107420caec895512ba103cd635083a1062564cd18954a107420ccd18954a107420caec82e3129e254426c824312ba0e5c4af85ef0d1225541d89a2712aa2574aec98ab32e666bccaa9ae53175689ed13991f353e4484b8b9203316e255c84f89532ca659549fc91991c7e3ce406d8e68ae2f2574aec9717238a66ba747c94f1d1e3a22c5bc95d2bb2253cb3e886310c262dc995508392be57644ae895b0f266954cb98954b01f4c14c0798d8b0d343dc4ac8f5512a956eea7995bb30d1622e985988ab5c36b84a3c941f2f6e57a467195cf2105622e987988b2f7953f687b89591eaa2552841cf632fca3e9484157bdae06420e9969082a5bb5f94982946d25ba35ecbde8fb8a1074c14bd18fb99f7262ac841571f92a213bcb8f558f90421e9cac794fca3b347644af541bb15e506cac950f7a1ee2552af6d5ed12b939ae7358968a93f527c7c3561b896e509a728c39901b63944a2c50f792ba43dcb0689569e2b1bcc7ba846528e158264af879b2c12534c78a559392ba38e4ac950f792a243dcb86895ab31769c4bdfd4d31fdd6a6e5788b5f30da) (q (ReplayFast.packedGroup 6 0x1e9c8ec8959126263fc7f288571d3e4db4a69895b05ce01dc92a93b120fa2544c3498ff12b601dc1f282e7051e49b492a8e612a821bcc0b8997f12a66334b73939722a662fcb958e35299e55b2725ce4b1c89454e8a98e4b2b06254a7f2c9551fca384470489512aaa47644ac8e9f081e3d54b7a895302e20f840e38e3b23c23e7ca6a8f5507c20c3c13493cb2d124dac4ad96bf2d9e0b9c71f54d5b56e1bcc42395512e725354a3890772e5662e47b38f6511da4df4d494fe59fca2544aaa91d912b23a7c20789551eaa5b8c89d9ab72dea254caa894d528e23a0ca1f829d11da1e4cb95915112b66aacc9f82e700ee628aa1fd1d917da25547aa8bad15e240149728fe516ea69fca3297e1081e44ec6459127318225449be8bc327de5ad4c4188470de650fcabd908b09664bbc7b99ab719b655541f0923d061e35544ac8d6712a62d7caa8966330da5354a388fef27025d1cc5f8c7721366ad4bca998d2b7a5f64a0f8ce326163e5498792dd2b9e43ac6829109348e331ab7acf5507c205c41879555040e0e64b7a80db2ee2601a89dcf552aaa0f8491e96e32f2e05c418782692796256c89d828f00ee0fdc1fe8e63355609049dd8f3929ae011c82482f91e6a4b049328167036e06e4a914fe592aa6a944a8830f23b2256420783e11ca25a24d5b97389ca355544a982071ca15ce62d685af28e161a6c349ac6b18363044aa4ecb9d965ce2c60c40f318238047038fe4b18363042079aa31bfa3f92d51d8bb354566f64a9868d3379584eb09895f081e4764cbf8953061e5cd4c1b89572e0e58a4409900112a158a64af96132e6a255c9be8950ac27257c8ec8bed1eaa46ac2078bad2c2665fc5af89530f560b1c165828f05320a6cb5f8cdb12b6331441e91db31d658a48e6870f32de359c379924512be0b1cb5f840f2bd9491692286f312b61c3c4a9882131d620f4a2f96cd1eda57ec4ab90fd2bce4cc492e52459aaa0c3c922943f2c3a51248859556abf71bccafd892f12521c3c41e9a712e521f949cb8f372b161fa47b494072d665662b14c95f0dda1c64cbf89531eaa46ac147895b31d6476c41e8cc519b65afc16387ab23b22fb42078bad16be4734b14967d21ba65bc4668d671d4e5d64c248d552bda1f948fa9556ac27584c2778950ac272564b0998a12e0e105ca8b8954a9ab6adc83e4f5baa3a3d6c3f25229a0fa257a86fd5ed072e437c91458a1902a206cc50895f29aa48a28abcfcd355562868ec895909de2542cbfd97f3142256408491d9082e455c4af817502ee4cdc8a1881b102a53fca4d514392aa25448a195d731422564cbf810922ae05d40bb933723b2257c7808957082e027cbbb949d1ece687c85d880b1022205c90f999f21ea3cf4a689363225246fc905814512b645c47f9996d2dd63ac48bf5143b14225648ec87a712bd575ec50895932fe04248ab817502ee4cdc20b83992a016286c508954b0a724c4c2994d31c3762c470d58a3a776388ab1fc0db2c7d4d8e4a882e726c6628caeb5049813a4122c9fc95b05ce64fac51c09d006e081c03b98a322856286cbf8f55040e0404c50895f1ec2036c1cc83e1061e40dcd2b883d290a424c7ef92733351424ec50895f107a5214187840f212648d27b0d8a112be103c7b0895732fe6aec409880b1022205ca4297d524c65d9c130909d312a141ccc858958202625476796fd27ba1634ba5985b2cfa59fa84ec95f081e256c84e93cd2cfa5d2cb8f5767a4c63d844ab98a112be6aec40894852ece5f5440b881b1016204c207810132fe44cc4a89991354e5e443538507237e52ec29e997f0a0e257c207810122661b84c689895345e1634920967d119a5672a5dc95b1cc652ec7aa895b2aee0b9c03b820700824cf47e38fcb2776628aa5dd3cd2a821d04b3e96eb119a52ea931cf6112ae66447b089573142257c2078f5535762044a4297d52ece205c405881332fe081c08092630dc250b413082bf059e608c948926132c2624c8eb97f512a25e44984874b0e9e59ccb20542db2fe3d54c509abb24c61b847b0895712be103c40894852faa5d9c40b880b10260404899942d30ee68bcb3e8325216a4eec79f98631d2a23341d886f333325d7274ad6eb0e822544bc88e95200d68be4af840f020244ccd1793cd1f4e52ac86e9457119a1bccb39c58d2ce55d9e2078101058e3f7ca43996f2ece43747b2950aa90b3d844ab997f04e252149b1582380d6608c7fc526392be65fc103895b00ee0b9c147914324c6390cbead42d2fa96aeec50895f23b23d844ab997f1eaa081cd5d87ab0f1e1ea440788150f4a256c03b82e712a26644bc886a72b7e142c931914312be4764cbf8e432e0e497cc0b91c69c87257c4ad83e500ee103c10395f91c96026472155bfab7e4a2474d95c8b5773d844ab937d12a162864a88f6112ae17ec35398a1096e24c43d3997f1eaa081c06d8399235e5dc4d5d9903200651840ce870f078e5c4cac69058b5773d54103839901b65dc4d5d84ef12621e9cd2b97131cee067403b8071242e256caf58e1923da56827b0d97f1eaa036cb1f895b1ec205c44af89312e0e57ecc2984f724f93d867aa997f040e3d8413882c704de0afc16682cf333a683cc0c8f551eb2400c711936d327d683e7b0827104de683ccce5557991631dcaa692e525de3ec497d98c52aae) (ReplayFast.packedGroup 6 0x62acaf8970734c22564aed86f312ba57644a7895303fa3e747d096151ece2544423935f2ebe52f4c5e95032a2152f6aaa98ff22ba62ac4ae9a612be25c1cd6389531f423d9c4a78f9d2c2a254442395db0de64d7c4ac81fd021257641cf94bd32623d2cb0f895701b645527afcf5f12a625449c08271290e103c9d1933ea7033d7c4a9840f2e9e4e047af895302ae537c4a898ff040e584c17380af12b65f4cbb756138de63d7c4a9815729be103cc7f961312a25384a4391c91092081c8d582d30132583c05580ad2fa6255cb8693cd2c6e5c1c4d98ee12cf54e067af895331fe103cb09895129c2521c8e4938118ee47645f68f55175a2d84aa692e52d3e3ec45788fa928ca5f84aa491cd25265c344ab96f51d6e040420791331ace63fc8e48f5512ae5b6c0b898cf252e322c1ee99a4a527103cc7f895b05ce01dc1f29293255639c4936567bacf649b2be9c1c32fa5537e7af89530202537cc7f56dbadb634148ec8bed175a255c5e1912702e24fbcb5a95f919b651e44ad8cc535a65d048ed9ae0a1b338e486c54e19ebe254c08094e131fd3d7e9c091cd31fe584c68291d917da3d548d5840f0de60f841878f5f267e5c2414d8e9f2d7e0a644ad8cc531d65ae42078f5f267e0a6cc7f9613279a2542b5cc9571786449caf396b9013a09c46b390552a5a25445788847203a3dd4a3787eb237e118c79d925d22163b7c7b694d119b6476c6458c77175a4ba47d892fb318a2d7c86997e130d6507caf493391f524fbcb5a930f3356160cb814f5f881e63fcb09817d02e24e8c4ab8f5f2e1a25427afd8ff12b60b9c1478f5f25f157e620798ff1c06103cc7f828f07ca37fcafc50d9a61e4362a43ce9f290e3f7c9be938f12ad436686c97a29c97392c94d57a3af464cb498b552982d654a2702ce052bdd4f7ebc693dea0bf6b3c82f51aba35663fec7f895c9cff53f44aa8e7f1cfa3a044ae84651e7a211c3798ecb2bb65544388903512a6081c06d9a0707324d34b3e91eb1eda419478f97a131e653fa911d55124621bccaed935f216e211c9118e1b245612cca138eb3908e1bcc746846308b23acc81a99331192527a8d7d8eb0de6576c4a8935f216e211c1f991af20ca6234c558e5724026b3cbc696352aa268b4a64c4b3278e509c3f394c90f7e1ee43518efd119246cab81cd552e0631dc8e694792f6e5ec4a3692c51f72636496f4eb39d6620e470b593192a212dc37988472aba64c2bd1d2df1f713a7e14e90989edf2dd44aa8f55175a3dbaa7ed4fd358d4b8ed638bad25c64b9296fd2df1d3e5e8a9e6ce9f27994cfe74f933ea7033a7c9c0507da0fa257a9a8c79312bd587eb0f895eb19f3a7cc6756139d3e584ac29d85312bd386e70d895eb5c33a7cd705023a046257ac98d93112bd3c5678a895ea58b3a7c962532d9d3e4cb29e0d3c112bd4cce999895ea4eb49d44af5471a8e2257ac79d8f312bd4cbe997895eb187630c4af528da51a257ac42d88512bd691ed23895eb3ab67544af59bfb37e257acc2d98512bd53fea7f895ea16f42dc4af4faf9f5e257aa69d4d312bd48c6918895eb16362c44af57099d3e5c22b5cce9f2d71445688a895eac47588c4af55f99d3e57e2955ce9f25555446a88895ea28f451c4af50a3a146257a82ed05d12bd54ae3d6895eb59f21844af522b9202257aa51c7af12bd43de483895ea1bf215c4af5217920a257a900c92712bd47f6496895eb31728144af578d90c6257a85ac60712bd4f364af840f2e1a4df44ad829d279a37fc85a533fa67e257a869d54d25ca680ca32937d21a54e064af830f12be103c9c08954a0fb3a7c765907d2c1a255283ed07d1d3e5e344ab998b23f941f683e879324025e3474f8ecb082e485c911890712aa2dd408a98eb2c1a437c87e88cd07560e9c1d78e9f12ae3b2c87b8bad29461aa491552179d3e3b2c2fd89572c1a255283ec9513162554483e8e9f1d96485cbc68e9f23fa218c43096351d9643dc0ff826f04e25544d67952b26a23cfa90bc9572c1a2552bc6ce9f1d965e344aa4f3f9e7e12c490b957c9d976984aaa578d92ba58344ab86610ce228143c989512f1a3b2ccd39437108e3a8cb0d54a398ee359c74f9a611aaa1bcc3c991db12ae2f047b794a319b64f045799a7f28ca4fbc97992f72ea22574bcb8d05109220e4a7482d5198a0b84c629175232a506aba8d75128194a8eb0780a712b13b2e4ab895109563b2c9514e9f9d3e2572bd8ccdb23b65ec27afc23b1ebd3a7e74f8951287a255c73c86a70bf6476425b8847334e568c23288ed201a46b274fce9f1cf339e44ac540da81a3c8c3889118a81b3a5c37989570bf61dd4a06877b0b1a3bbca5f543d92aa25444238951287a4764ba689591d3e3f949b688a512a663acd5b879326cd50f68ec895926da5d344a998eb356e3f944858857287a55442be9470a6cf25644a890b712a65ce474b9367246246caba6d74d32ae25447f2936d061e1e4cc60840f326e1bcc4238955020254b481a8463332d655e4a8936d31fe09bccab933727761bccd3990ed26855d36ba680e512a9655e138830f1fbe4e3c4aa5937861e103c134993732ad4db620798ff26da256c1478dff1fca398c4aa512d8de64072731d8ff12b60a3c7aa8e6307ca05c4b719aab225a0d349dd8f351cee06c49324dff9bfe380413892f8a6db))) (q (ReplayFast.packedGroup 6 0x4b6ccc5895912ba2554b838957282e615c0518e98abe34b6caf8895512ba255ca94816b282e0454b718e052bb954a696d89572be225544ae952903fa254cb089780a42755544ae95d9072e484aaf8d5552be2331c4ad8955358e2eb4971969f25b6680ca898957224e62bc9788bc312ba57644ac8bed04c26a7490091fd2d6a3414b0b9a4b2bd23c1c4ac95d912aa67bc4a998df25b6255caaa894f12ba2554aec99ef12a664d44ac85ad0afa6a3a783cf070de6412c99c98a912aa5554af892db12ae1bccaec895b12ba09844a784d921be64d4af1839f02025734794886d04860fbc878845b213262b2af1c94f12ba4b6c4ab8955326a5e02c54c95331520e7c08095e32e9e5b24b7f95cd075e688c4529aef19b6338caec95cf2fca5fe46b35781aaaa253c22d88c32f02637eaaa932f2aa251c2d25d2db12ae2fb44ac91fd240257644ae826112aa253caaa9a4b12a664d4461932f2aa25ce4c6f9470b4974b6c4ab91272a265ad4663895b12aa4b8cd0198af2aaa437c4ae95d92bc667bcba79a4b2d923c1c46683af1fea2294d778cdb283d39fe7af8e7f34e612cc70d4ecb9ebe3b2a9a7cf5f269d603e7af980eaaeb3d7caba4f159ebe3c52c29cf5f30a562c67af98b0ad4b3d7cb5257399ebe5ce44af578d9ebe5e329a8cf5f26a167c67af99f0a0f73d7c83d53c19ebe4f02d30cf5f34c14cce7af9332b2bb3d7ccae52759ebe49d2a38cf5f28e14cbe7af932eb5073d7cd4158c39ebe630a946cf5f251962167af9884a7bf3d7c9ef59d59ebe6752cdfcf5f337d53fe7af94fea16f3d7c85b4faf9ebe3ebaa69cf5f29a5417e7af905ea45b3d7c91650f19ebe43c2918cf5f246145767af915cad0f3d7cb4351159ebe4452b2acf5f2ca957c67af95f0ac473d7cb1150999ebe4262851cf5f214541767af905ca4533d7c914552b9ebe54aad67cf5f359d639e7af98e6b1ff3d7c470895ea9473d7ca5150279ebe409aaedcf5f2bb54e6e7af939aa1bf3d7c86f52179ebe485a900cf5f240147f67af91fcb3173d7ccc55a9d9ebe6a7285acf5f21694b6e7af92db096e555486f895d2bb2253cc7f86f3108e256c7f582e325461f74a878959204e1a9c7c298ab330a6bf4d1e9a9f12aa549c935936e9f0b3d7ca8789590d4e12dc4238f852bb22574aaa930d12aa428c1d5996d33fd543e25b88471f0a4b6cc7f895b0de63fac4ae95d904c2105ca87961927d625527c2d2db31fe256c42384b70de63fac9518f5f31fe256caec92db108e12dc3798feb05c63e14934823726fa528c8a3895d33c61a9c4ac950f2bba3d0479152a392ba57644a792a309b264a29b7d61126de494c79c5147908e253c9be91471ebe5764c7f895b25b6211c25b86f31fd60b8c7c29269046e4df4aaa895521be5d2c4ae8261129e5b0ca87811525465774aae8f4120ba4c3423292d31ece64949bc92491e0a09f47f9514792b2136435399e39ebe55544a799e3261a451c82e4f859ebe1bcc42384b70fba555486f974b25b663fc4ad8feb12ba57644a78f8522622564a8792a32ab94b6e7af98e726f949267af86f32aaa437c7fa92491135544e5788951358e2eb456d894f2a264b6a989c03700765762bf2d7e52626698cbd151cd991631dc8e6947935a53d7e7af895cb34f2544b1a99a69ebf3d7c4aa4ecba69e3b2c035807100ee576c4ae967d06260c444e891eb21e24e74c5d8f3d21ee48acc589337209248a48b498c923fa4edc75e895d31d61bccd3095db12a2475457890051eaa2eb497292ef1e92256cc7586f32bb625449af964b216e211c83e8bed1916383c70597cd1aaa476c66292eb18ee48c4d238fb116ea341497d9a7f28ca5f84c35956b1c72488cc558fed060e62346b3922b261e3acc98b961b1f722f0c96f93ef260a5ad48954fed9aaa25444ad98eb348e34147a486f32bb64d7cb258c8b20fa2fb457890051eaa2eb497292ef18ee3ec497d91db198a2dd4d3f94652fc261acab58e391fda554491891af216e211c06c92eb1c263f6cc5886f32bb625449af90b7108e5e34d16963529913f6e878922b1d663f6cb0d8f3b12ae2f0c36d81c501c24fbcbbe929524b25ad41ab88af28f243ecce196ed2f6e54dcc2c8add2bd2466cb1097aea3ab4d7c75991d4a69f3b2c035937312ba0e5c9a786f31cae59f4189831123d63f5cc5d8951108e4cf44ae895131d6662cc07533da2d262ac92093312679395e72b895d1d964d3cc75937312a2603ec5895db301e39fc9149a90aaeb254478ad5db20ca59f48f488cd2f1a62c44ae895507623c52c07d55109ce386a755c0712c7569e66aa9a791d56603cbd15835a3b660d2b1dc0db040e58ecaba4f9d80e23e72a75cf5529d61a9cb2b983b03963e7aacbd1db2ad5494e4a980d524a539464a981011ca14a6694c9554b5a76b4cacb504b998e336c82555af92ae2f0cad74e8d9eaa25527d0c95b051a6aaa725d6111c953e760e3819cb1ff5554c7f9a6112b225747ce811512a93e764a78f9d1f4211547468e8b2aaa63fc8ae98ab2be25c1cd30895108c614fccc096152eaa597495b59819f422544231955531fe6984af8970722ba62ac4a7998112a93e867d0884712a13e867d08fdb31fe1bcc8114fa192ba5764aaa98ff21be22ac1cb915d31563e849db95011fe93e864ae82612bb13e76aaa98ff22ba) (q (ReplayFast.packedGroup 6 0x6104a7e92db2b2e5bbc4a98399020255d47558ecb2c7556be57891eb17da56bcc21884712a1610eacb95db308556bead78b7534fd51968f5959732fe5194d0e986ab0871bccc21563f92a253f4b77963f12a65544acb96ef108e576c74b98b128e21f14bc690f0ab2f25548f592db3082565c4ae960d17da680cad78b7515e269fad01c95130824b6c4ae960d17da565cd0197e1224d680e7b79a02a24f53f44ad963f1eaa4b6ccbf912723d64d44c20895d2c1a2fb4acb8bc325d25aacb0b8cc729e6412cc41884719b6473496d94fd30822574b71895b07de3e8437995e700ee0b9c130991d35ca0e5c121917d213262ec938979f20921f947ad9331057647a4d6b8f3929fe5b428e6d1cd2bd23d8c5788f552dde4d44cbf912723d64b6c5ba8b5f30da254caa886f319b6565c5e18cc718ee51e4bdc97e534f2359c75b88c321be4cbc7d2947124525ce4bd191150afa62fc9828895337a5ecc7ba8add08c6481499391092f2a6a6cb7f5597ab2e2542c21d8413086558aacbd6ef0d4e558aaf3d2db3082027404c895d12aa3e84af35ad7b08262acd6b586bafc261acacb56efa5b661044ac816b12aa5bbc4ae5127a24e61028f5d4fd17593d56645997f92aa4b6ccbf98411eaa47ac4a9895d2c1a25644a898eb12b60b9cb7197971f424eec7609a8521320a44c5d9969212e0e449fd984125b625748f589532c1a2564c75895b350a09a4b718fcd1e7a25441d897071c0662ac82f96552f1a51c29fdd3fb30824b6c4ad9a0d07de01dc17391051e725b3ca8e93bd055e4b0284bd84125b625748f589532c1a2564c75895b350a3e8414898bb076209a484b970723d259f4b2a98ab1c05425ec2092db1eaa25748f589532c1a2564c758fa112b66a1414898bb2dc64eeccb4909907de01dc1738951341a425c9fd91051e72068419a9a512259425ec2092db12ba47ac4a9960d12b263ac7d0895b350a0a44c5d83b123d16a16cbf92db308225748f589532c1a2564c75895b05ce5b8c7d093bb1d820fbc03b8951076209a4d429097280a557cc55884905f2596c921984532fe4b6cc2091eb12a6257413483b12c1a25644a88f5531d6256c03b83ef1f426a14b7193bb280a62ac1738ec1212e557c17c965b24860904bcb8335065239dc92b9104b08b47a4c5d9845268643b4b1195512451490e96d98412c1a2564b83816f20be62ec921967d066a6574d5993972ced596e96d984110923d541f7979700ee58344ac8391067a0d144e8965b2c7a6accb6782052e0e457c738896920be59dc79e901f0b5a5a6482e963522724f1ac22d84125b63d544ad807705ce58344ac9845353e392a7d0cfa125b5380ec20997f25b65b8c4ad8e0322ae43f28f5d84123d6256c7e0895d34c261047aa91eb12b609a49d7974329ee4b6cc2082691f8247ac4ad98eb2e864ebca0998411eaa3f04aed906535323942a7bd5db29ed47ae7aa963ea4af495cb2d5a99a5b659f4a7f9a9923d556eeadd9596ac7b58f4c205597a6a2565cc1a90d8a7f74b6c1f7807705ce4fec379901caac7558cb86978d26662562b1fd2db2c7e6102b86d4fd32fe610496d956312b22574b86895b2daa43c484c99f1315637fc03b83ef355658ec8af8953294654ac9cb92db30820fbc4aa895129d64ccab6ad2db3082558cb8696d512a60fcc4ad82e712b2409c74698ff12a13a36b2a8e8d274a6574b0793491ebe3a729a4c077269256dc913909704825844be892911c460364bb458ffb1fe4df28abc11922ae62eab6ad84125b60fcc4ad94fd2da94cce9998950afbf5f7cb52570dae1a2542755d84125b63d544a98eab1ca1558ec2092db12ba58344aa53519a0a65fe4ae92db308265fc4ac960d12a96106c20895726fa2542c20d84126a2256ac20c95d25b6610420b9563013e4264c738dff1c02255496d9841289e105c04f81ff256a4f044a85563b1ce4b6c04f9563082e2572c20d84112a1380696d8e011c0e09bcaa9584192b2255c81398412667211c25b933321461194cd3597fb2fe2552a7bd2db01b6081ca7b8f9d2e0e4882cbfc95d12a265fc4a9883f09de639cc29968712ae3d54d4e8faf310a55444ad94e7266a0fbc9ef8e9729a651c482f99bf2e0e6944b688f38a9a74b6c4ad824131ce20f417386f31eb5614e96d968712ae2574b71870f30a64f7ca69895b05ce01dc8248fcd12a251c485c98c2ad0f6a748139687359e41ea96dc95112aa257496d89572dc65554af898ab22ba256c1f795d90486437c4a7841705c66b944ac84d932ba47bcd52810102326a7cc5d89531f9a42d47a1991b0d1a116c93a98ad1e6e4dcc29191890e4a45ca8f7d5d912aa47bc4a7895d2be2105c4ac84d92aaa62ac8ae9ae512b60b8c13092db12ae5b8c1f78243072e437c379956712ba57c420b8959216e62acaaa90df32ba253c26c95d922ba256c171922d1e7a2574af8841712b255549979228a45b417c91696af22a24e6c90b886d3286254c7fa937326262324a08987caacf579c8f58fcd2ace646c92193651c7e4dcc4668e5f1142675445688ab230645840c88e4eabe3255496d89572aaa437c4ae95d92be24574379941704c265741cb96e332aa6b9479a98bb1e7a4904909928d245a3b5cd41541792ba4b6c4ab895512b205aca0b81152dc63814aee5a5192b601d4d2855f1abe2) (ReplayFast.packedGroup 3 0x47acacb9a612ddd47ae8f592db30822554b06895ca3d725744aa895123d6565cb778f5526a265fcaba8d6730fe2d7caa692e525de1bccad7963f198a2fb48ed95db1aaa336c8698e7f2fc23dccc5595a529e65f7aabad5752b5e53f45af91eb32fe3d54acb954d25ca4bbc379963f198a2fb4aed8d5521a65f847b998832b7655ecb77959732fe35dc6bc88b9117a48c4704918512a242dc759557baaf64d7c4a854fdab2e5bbc080839929fa3c544a854fdb08265fcb77959729fa4b6c94c839901b6081caba96e32c7e33145f68d552c763e749b9806b269e3b2cbe68b751ede4cdc9b598ab301e2bccd3f9464aaeb)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040000000000000000020084000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040000000000000000020084000000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040000000000000000020084000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 86, 91, 101, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040000000000000000020084000000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
