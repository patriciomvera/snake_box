import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeb5cf252)) (.fork (leaf 0x3d0740e51c431052064) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd259d338)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x105e04262)) (.fork (leaf 0x5b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xc357f2fc)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfadee25c)) (.fork (leaf 0x3e87b0f41e638859072) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdfdb824c)) (.fork (leaf 0x1d63346588b) (leaf 0x144858))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x110e1a432)) (leaf 0x7e0dc17827)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,⟨(low h 114 [113, 116, 122, 98, 82, 50] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩,⟨(filled h 26 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 3 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 89, 57] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 5 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbbd702de)) (.fork (leaf 0x1822844e891) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12c828)) (.fork (leaf 0x1e23b4758e5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd9dac248)) (.fork (leaf 0x1a631461883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2022043e879) (leaf 0x133836)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xcad8e240)) (.fork (leaf 0x1622b448831) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xffdf83ee)) (.fork (leaf 0x1fa3ec798eb) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x128820)) (.fork (leaf 0x1b235c6a859) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c)) (leaf 0x2023f44087d)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(up h 118 [117, 120, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 26 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩,⟨(up h 125 [126, 121, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb6d66234)) (.fork (leaf 0x14227c4e899) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xeedd63aa)) (.fork (leaf 0x1d239c728c9) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd5da4346)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x10960b264)) (.fork (leaf 0x2402803004003004) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc758723e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12f82e)) (.fork (leaf 0x1ea3945a875) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (.fork (leaf 0x1ae35469853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2043e)) (leaf 0xba15426845)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 116 [115, 114, 100] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩,⟨(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 6 5 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩,⟨(up h 122 [114, 90, 58] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 105 [106, 107, 41] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xbfd782ee)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d8aa)) (.fork (leaf 0x1e23bc758e7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdcdb224a)) (.fork (leaf 0x1ca35462845) (leaf 0x144681286))) (.fork (.fork (leaf 0x15224444809) (leaf 0x10e615266)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xced96242)) (.fork (leaf 0x1e62dc598a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x102dfe3fa)) (.fork (leaf 0x3fc7d0f61dc3785f07e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe7dc8250)) (.fork (leaf 0x1ba3546689d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)) (leaf 0x1ee3cc5b8b3)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(up h 119 [120, 117, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 5 (by decide))⟩,⟨(low h 127 [125, 123, 119, 111, 95, 63] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩,(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb4d62234)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xed5d3254)) (.fork (leaf 0x1ee3bc748e7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xd45a1246)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x107607262)) (.fork (leaf 0x6b056) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11f80e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf03de)) (.fork (leaf 0x1ea3cc728d5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe0dba24c)) (.fork (leaf 0x1a233448851) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x111e1c436)) (leaf 0x1622b41882d)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 115 [116, 119, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 7 (by decide))⟩,⟨(filled h 42 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,⟨(up h 122 [121, 114, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xbdd742e6)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf4de2258)) (.fork (leaf 0x1da3ac668ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdbdb024a)) (.fork (leaf 0x1ca334628c3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x10ce12422)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x121892)) (.fork (leaf 0x16e2d459833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260)) (.fork (leaf 0x1f63cc6d8bb) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xe65c5388)) (.fork (leaf 0x1b235c4c859) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c)) (leaf 0x1622bc568ab)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 5 (by decide))⟩,⟨(up h 118 [117, 102, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,⟨(up h 125 [121, 109, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 108 [107, 76, 44] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb8d6a236)) (.fork (leaf 0x1822844f891) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf0dda256)) (.fork (leaf 0x3e8760eb1c43285506a) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd7da8248)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x10a60d264)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x120810)) (.fork (leaf 0x1622bc56891) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfedf63ea)) (.fork (leaf 0x1ee3cc738d7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe3dc024e)) (.fork (leaf 0x1e635c69853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x115623444)) (leaf 0xf61cc2d853)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 4 (by decide))⟩,⟨(low h 117 [118, 113, 125, 101, 85, 53] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 22 4 (by decide))⟩,⟨(up h 123 [121, 115, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 105 [107, 121, 41] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11e80c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf8dea25a)) (.fork (leaf 0x1fe3bc758af) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12681c)) (.fork (leaf 0x1ce35c63847) (leaf 0x145683504))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10fe18268)) (leaf 0xf616c1d81b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd0d9a244)) (.fork (leaf 0x1722d454839) (leaf 0x140850))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe)) (.fork (leaf 0x87) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (.fork (leaf 0x1fe37c6b89f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x138840)) (leaf 0xb0d5a2b2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,⟨(up h 119 [117, 127, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 99 [107, 115, 35] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,⟨(forced h 2 1 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 111 [107, 127, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11a804)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a8a4)) (.fork (leaf 0x3d0760e81ca38852064) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x123816)) (.fork (leaf 0x1822f45a8ad) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x106605262)) (.fork (leaf 0x6704e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc4581300)) (.fork (leaf 0x1d62b45588b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfb5ef3dc)) (.fork (leaf 0x1f23d4798b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe05b924c)) (.fork (leaf 0x1ba3346584d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x11161b434)) (leaf 0x7e0ec1782b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 82, 50] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 5 (by decide))⟩,⟨(filled h 38 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 4 (by decide))⟩,⟨(up h 122 [121, 124, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 102 [101, 110, 38] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbcd722e2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf3de0258)) (.fork (leaf 0x1da3ac728cd) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12589a)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10c611266)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xcbd9031e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x130830)) (.fork (leaf 0x1f63cc758db) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe5dc4250)) (.fork (leaf 0x1b235c64859) (leaf 0x1468dc))) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x117e2826c)) (leaf 0x1be35c4f897)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 19 3 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 0 (by decide))⟩,⟨(up h 125 [121, 117, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 108 [107, 100, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb7d68236)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12b8a6)) (.fork (leaf 0x1d239c72869) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x124818)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x109e0c264)) (.fork (leaf 0x3f07c0f01c030040) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc7d8830e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfe5f525e)) (.fork (leaf 0x1fe3dc798e7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (.fork (leaf 0x1e635c698c3) (leaf 0x1458da))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x114e2226a)) (leaf 0xea1942a845)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 116 [115, 114, 52] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩,⟨(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 6 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 3 (by decide))⟩,⟨(up h 123 [121, 127, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf7de825a)) (.fork (leaf 0x1de3ac738af) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b324a)) (.fork (leaf 0x10f1c5) (leaf 0x144e82502))) (.fork (.fork (leaf 0x15226444809) (leaf 0x134838)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x122814)) (.fork (leaf 0x1722d4598a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff3fc)) (.fork (leaf 0x85) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x129822)) (.fork (leaf 0x1ba3344e85d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x11be3026e)) (leaf 0x1da3ac668cb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,⟨(up h 119 [117, 115, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 6 (by decide))⟩,⟨(forced h 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 110 [102, 78, 46] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb5d64234)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee5d5254)) (.fork (leaf 0x1e23a4738e5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd55a3246)) (.fork (leaf 0x1822fc5d89f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1328b4)) (.fork (leaf 0x2102202402803004) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc658523e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c)) (.fork (leaf 0x1ea3cc6a8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12781e)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11361f26a)) (leaf 0x1722dc1c837)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 116 [115, 114, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 25 1 (by decide))⟩,⟨(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩,⟨(up h 122 [121, 106, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11d88a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf5de4258)) (.fork (leaf 0x1da3946686d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b124a)) (.fork (leaf 0x1ca354668c5) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10de14266)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcdd94242)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1025fd3f8)) (.fork (leaf 0x110a1f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe75c7250)) (.fork (leaf 0x3e86f0dc1b63486509a) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be)) (leaf 0x1de3ac578ab)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 7 (by decide))⟩,⟨(up h 118 [114, 102, 54] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 6 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 125, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb9d6c236)) (.fork (leaf 0x1822844e899) (leaf 0x125643484))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf1ddc256)) (.fork (leaf 0x3e8770ec1d63885506a) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd8daa248)) (.fork (leaf 0x1101bf) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e264)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc9d8c240)) (.fork (leaf 0x1622bc54831) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xff5f73ec)) (.fork (leaf 0x1ee3cc6b8b7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe45c124e)) (.fork (leaf 0x3d06e0d81aa34862094) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc)) (leaf 0x2023c440871)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 6 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 85, 53] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 11 5 (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 25 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 5 (by decide))⟩,⟨(up h 123 [121, 107, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xc2d7e23c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12e82c)) (.fork (leaf 0x3e87a0f31c434859072) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdf5b724c)) (.fork (leaf 0x1d6334658c3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x13623445883) (leaf 0x110619430)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd1d9c244)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2)) (.fork (leaf 0x5702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea5cd252)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270)) (leaf 0xb1d5c2b6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 21 0 (by decide))⟩,⟨(low h 121 [122, 125, 113, 105, 89, 57] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 9 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩,⟨(filled h 22 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 5 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb355f2bc)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12a824)) (.fork (leaf 0x3b0740e51c431052064) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd2d9e33a)) (.fork (leaf 0x17a2ec5689d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x105e04406)) (.fork (leaf 0x6604c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xc3d802fe)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfb5ef25c)) (.fork (leaf 0x3e87b0f41e638869072) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdfdb836e)) (.fork (leaf 0x19a32c6284d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x11161b268)) (leaf 0x620bc1682b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(low h 114 [113, 116, 118, 98, 82, 50] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩,⟨(filled h 37 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 21 4 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 57] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 102 [101, 98, 38] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbc5712e0)) (.fork (leaf 0x1c22844e891) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12c8a8)) (.fork (leaf 0x1fa3b4758e5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12581a)) (.fork (leaf 0x1a632c61883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2022043c861) (leaf 0x1338b6)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcb58f240)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1005f93f0)) (.fork (leaf 0x1fe3ec798eb) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1288a0)) (.fork (leaf 0x1c23646b859) (leaf 0x14685c))) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x11762744c)) (leaf 0x2023fc4087f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(up h 118 [117, 114, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 26 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 7 (by decide))⟩,⟨(up h 125 [127, 121, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 108 [107, 112, 44] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11b806)) (.fork (leaf 0x14227c4e891) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12b826)) (.fork (leaf 0x1d239c728a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd65a5348)) (.fork (leaf 0x17e2ec5789f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x10960b414)) (.fork (leaf 0x640a813024043084) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc758730c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12f8ae)) (.fork (leaf 0x1f23dc798e7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe2dbe37a)) (.fork (leaf 0x1e636c6b8d3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x11462126a)) (leaf 0xda19426845)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 116 [115, 114, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩,⟨(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 6 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 22 1 (by decide))⟩,⟨(up h 123 [124, 121, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xc05792f0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf75e725a)) (.fork (leaf 0x1fe3bc758e7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb2362)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10e615428)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcf597242)) (.fork (leaf 0x1e62dc59893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (.fork (leaf 0x5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc838e)) (.fork (leaf 0x1ba3544e85d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x11b62f26e)) (leaf 0x1da394668c5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,⟨(up h 119 [117, 115, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,⟨(forced h 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 110 [106, 78, 46] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb5563234)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (.fork (leaf 0x1ee3bc738a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd4da2246)) (.fork (leaf 0x17a2d44e83d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x132834)) (.fork (leaf 0x79072) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11f88e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0)) (.fork (leaf 0x1ea3cc728b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe0dba372)) (.fork (leaf 0x1ae354698c3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1358ba)) (leaf 0x1622bc1882f)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 115 [119, 123, 83] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 0 (by decide))⟩,⟨(filled h 56 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩,⟨(up h 122 [121, 114, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 105 [106, 107, 97] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11d80a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf55e3258)) (.fork (leaf 0x1da394668ad) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb035e)) (.fork (leaf 0x1ca334648c5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x10d613266)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcd593242)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd260)) (.fork (leaf 0x1f63ac6d8bb) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xe6dc6250)) (.fork (leaf 0x1b634c6585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x13783e)) (leaf 0x1da3ac568ab)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 6 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,⟨(up h 125 [117, 109, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 109 [105, 101, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩,(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb956b236)) (.fork (leaf 0x1c22844f891) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf15db256)) (.fork (leaf 0x3b8760eb1c43285506a) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd85a9248)) (.fork (leaf 0x37c3f8600bf1742d85703e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x10a60d418)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x120890)) (.fork (leaf 0x1622bc56831) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f725e)) (.fork (leaf 0x1ee3cc738b7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe3dc037e)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13683c)) (leaf 0x20238440861)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 5 (by decide))⟩,⟨(low h 117 [118, 119, 113, 101, 85, 53] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 4 (by decide))⟩,⟨(low h 95 [96, 93, 91, 87, 127, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(prev h 25 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 5 (by decide))⟩,⟨(up h 123 [121, 115, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 14 6 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 29 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11e88c)) (.fork (leaf 0x1762bc568ab) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf95eb25a)) (.fork (leaf 0x3e87b0f31c434859072) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdedb624c)) (.fork (leaf 0x1d232462889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x110619268)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd159b244)) (.fork (leaf 0x1722d44c839) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x131832)) (.fork (leaf 0x5602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe9dcc252)) (.fork (leaf 0x1be35c4f85f) (leaf 0x148860))) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0)) (leaf 0xb155b2b4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 7 (by decide))⟩,⟨(low h 121 [123, 125, 113, 105, 89, 57] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,⟨(filled h 21 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 111 [107, 79, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb4561234)) (.fork (leaf 0x14227c4d897) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xecdd2254)) (.fork (leaf 0x3d0760e81ca38862064) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x123896)) (.fork (leaf 0x17a2d45689d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021e434839) (leaf 0x106e06262)) (.fork (leaf 0x6a054) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc4d82302)) (.fork (leaf 0x1d62bc558a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfbdf025c)) (.fork (leaf 0x1fa3d4798b5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe05b9370)) (.fork (leaf 0x1a233464851) (leaf 0x148689510))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c268)) (leaf 0xf61ac1d82b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 50] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩,⟨(filled h 41 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 5 (by decide))⟩,⟨(up h 122 [121, 126, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 7 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xbd5732e4)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf45e1258)) (.fork (leaf 0x1da3ac728ad) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdb5af24a)) (.fork (leaf 0x1aa334628c3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10ce12266)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x121812)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1308b0)) (.fork (leaf 0x1f63cc758bb) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe65c5250)) (.fork (leaf 0x1f23646b859) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x11862926c)) (leaf 0x1ea3945a8a5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 23 1 (by decide))⟩,⟨(up h 125 [121, 117, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 108 [107, 124, 44] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb8569236)) (.fork (leaf 0x14227c4e821) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf05d9256)) (.fork (leaf 0x3e8770eb1c43285506a) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x124898)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x109e0c416)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc8589310)) (.fork (leaf 0x1622bc4782f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfedf625e)) (.fork (leaf 0x1fe3dc798d7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe35bf37c)) (.fork (leaf 0x1e635c69893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x11562326a)) (leaf 0xa213c2684b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,⟨(low h 117 [119, 113, 125, 101, 85, 53] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,⟨(up h 123 [121, 127, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 105 [107, 121, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc157b2f4)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf85e925a)) (.fork (leaf 0x1de3ac7386f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdd5b3364)) (.fork (leaf 0x1ce35c638c3) (leaf 0x145683286))) (.fork (.fork (leaf 0x19226444809) (leaf 0x1348b8)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x122894)) (.fork (leaf 0x1722dc5a839) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e00260)) (.fork (leaf 0x7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x1298a2)) (.fork (leaf 0x1be36c6b89f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x11c63126e)) (leaf 0x1ee3cc6b8d3)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,⟨(up h 119 [117, 115, 55] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,⟨(forced h 2 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 111 [109, 107, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xb6565234)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee5d53a8)) (.fork (leaf 0x1f23a4738e5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xd5da4246)) (.fork (leaf 0x1822fc5789f) (leaf 0x141852))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x108e0a264)) (.fork (leaf 0x610a212422843084) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc6d8623e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (.fork (leaf 0x1ea3946a8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe25bd24e)) (.fork (leaf 0x1ae35469893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x113e2026a)) (leaf 0x20230440841)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 116 [115, 114, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 3 (by decide))⟩,⟨(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 6 4 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,⟨(up h 122 [114, 106, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 105 [106, 107, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xbf57723a)) (.fork (leaf 0x1ca2d452825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d82a)) (.fork (leaf 0x1da3945686d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (.fork (leaf 0x1ca33462845) (leaf 0x143856))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10de14426)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xce595242)) (.fork (leaf 0x1e62d459893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x102dfe260)) (.fork (leaf 0x3f47d0f41d83705e07c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c738c)) (.fork (leaf 0x1ba36c6689d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x11a62d26e)) (leaf 0x1ea3cc5a8b3)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(up h 118 [114, 86, 54] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,⟨(low h 126 [125, 122, 118, 110, 94, 62] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩,(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xba56d236)) (.fork (leaf 0x1c22844e899) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf25dd256)) (.fork (leaf 0x3e8770ec1d63886506a) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd95ab248)) (.fork (leaf 0x19631461883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xca58d240)) (.fork (leaf 0x1622bc48831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xffdf825e)) (.fork (leaf 0x1ee39c6b877) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe45c1380)) (.fork (leaf 0x1b235c6a899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x116e2626c)) (leaf 0x2023e440879)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 7 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 53] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 22 6 (by decide))⟩,⟨(up h 123 [115, 107, 59] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xc357f23c)) (.fork (leaf 0x15e2b45582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12e8ac)) (.fork (leaf 0x3d87a0f31c434859072) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xdf5b736c)) (.fork (leaf 0x1d636c668cb) (leaf 0x146685286))) (.fork (.fork (leaf 0x19623445883) (leaf 0x110e1a268)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd1d9c336)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x105603262)) (.fork (leaf 0x5a034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeadce252)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1422744d895) (leaf 0x11e635270)) (leaf 0xb255d2b8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 21 1 (by decide))⟩,⟨(low h 121 [122, 123, 113, 105, 89, 57] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩,⟨(filled h 25 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 4 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x131426d883309e5206640a853a91bb153c2a688dd0a7a206429f48dd90aa143442e8865104f205429c485590aa209c41284db11ba212c263482789de209426a84cd09da138c1de84e0904b237426184c1105e237e42384a891bb211c42484ae908f211c46e88df104a209c46d87d491bf1f5c23d48dd9022122a46dc38511b6112c0ee844891b70df4225803d089123662fc88050bf5235e31988030c6923561c2864101fa190a469c6ef113e1bc2468c8d10e760cb439c48d18706234439c832f0e7523461bd873902ea1cea467c759117e1d5a421c775101a1dda466c77d101e1dfa425c8490966212c408882d091d212642488cd0fae210a466c48d1023121440884868f570df404887ab0129232e1c5834b04ce0d02464c3270635231e0fa81c9038d23160f981f50fdd230e192831a91830e2c1ac833a917f0d441bf48bd841a1f8c45dc2130fe522e61a483428f670b1c16487f28f6b200c3da87b301d91f8e10687e3041522de16d8386916b0884111839691670c4c187830d06221fcc10e821f072d22c639483150e5522be2da80bd0b6d22b60fc82ec91570ba417287f291530af418c48a78782025a452c56b0b0120263a488090e95228e34e86aa900f1bec40386fc91431d8c450480b90161db2450c80b0ed5225644a8386913f0bec1c4489d847208c443d489b86aa0d4c1cb489984860d9c18e489783e6078244ac13507aa04da405c76710161da2447c2d7111d224e1b18370912309cc13887ee8fc31f843f7488f85aa1fba446c09b06f9222e1bd825107d2093a444c5b5016e16da443c197066a22160cd831c9107045c1c248819016062a43fc0d3018121f61bd81d10652094243dc7f904da089c11248798ff2089c120822490ef02541be487585960b3c3f74873825a04a43f648718232047c3f8486f8f0a1e5241cc8390c2521b641c861090d720e4307486990721832433c8390c15208e411852c90cb208c2954863904614a2430c8230a4d217e41185249043208428f485d9042147242dc8210a352166410851890af208428b48139026140242ac81309fd214e40984fc90a3204c27d484f902613e2426c83309e1212e40f849e9093207c24e4847903e126a422c81f0931210e415847c904b20942364841904a11aa413c82708bd206e413845c8fab113c3ea881b088120fe3ea843c907b086410d83969077189431382b9071120e630387fb0c1120de048837c8faf11d423b881783d60dfa408c1ef0711204e27a87f909ed20862898515103b08d41be8075046e0e0240cc503077e141240ac52f0a620214046837b047e0df2411c5211002148a418c4e309c20eec25c483580c21332419c83309ba13344148833105a207c26e8835091e127c2588833103e20ac26e883509be131426384b9095a1274418848c9053128c1db84a4906b133424283b3090d20ce4198835103e128441684931052120c41284731046205440c881d1042204c40887930f22100a408c8110821204e409841e90432084214481d903a10da40cc819088d205640a84569047208c2324835903e20b44158825104e12d425b84a5093e123c248848708fe11b422f88351036205c21f8441087610bc3eb842c906b113c104844a9067207c416882b0992132c25c882f0962127c248883188fa11d41d88476905f12e425183b509491f563ea842b0fea10b23eac817085d207e24a87ff092d20b64158829090120ae415882d103e206c40b845108a6112c21f8441087610bc3ea842c905b209c230482b904a11ba414c829104e208c2314829904a11c2413c4590ffa116a412c4670fee11a2411c815103e115240ac819102a111240cc81d103210d240ec821103a109a410c82110461e443c784009047204420748219026107240fc8151036110a40ac819102a10ca40cc81d1032109240ec81d103e1e3c3c683fe903f2044206481d9026106a40dc815102e10c240ac819102a108a40cc81910361e343c583fc9037204420548199026106240bc8150842205c40c87890f0e0fe240cc811080d205e4098414902b205440b878b0f120fea40bc8110811205620b881386ee104a408c3730809203e00483e30015203600483e10015202e00483df0015202600483dd0015201e00483db0015201600483cf0015200e00283a7000d200600283a5000d1ffe00283a3000d1ff600283a1000d1fee000839f00051fe6000839d00051fde000839b00051fd6000839900051fce1bc837507251fc61bb837307211fbe1ba8379071d1fb61b9837707191fae15d80068fd30a8c00147e78542000a3f2c29f00051f8e0f880068fc3077c00147df838a000a3eec1c300051f6e0e080028fb306fc00147d7837a000a3eac1bb00051f4e00381b900091f4600381b700091f3e00381b500091f3600381b300091f2e00381b100091f2600381af00091f1e00181ad00011f1600181ab00011f0e00181a900011f0600181a700011efe00181a500011ef600481a300151eee00481a100151ee6004819f00151ede0ce80088f6b062400447b3830e00223d8c18500111ebe0ac80088f5b035c00047ab80ee00123d4c04900091e9e002801d000d1e96002801b000d1e8e0028019000d1e860028017000d1e7e0028015000d1e760028013000d1e6e000801100051e66000800f00051e5e000800d0005) (ReplayFast.packedGroup 6 0xe41be817900e6022441b497d81d6245a4bdc97b05ea054c1c1497b85e60e1a4bcc0251215204609187f0906315940558566910323d42a9892692b7256c0c0888090bb2174418881092ef0d2c1bf4963818e258c1bf49758cb219b24b9c565014e159a4b8c56504be159a4b7c58d0b2925b605880b30fd925ae30a82af0c2d25a606f87ec92b705944ad4967819203141ca496584560c4c17e4963845a0dea4b0c6bb0d99257e30a89550c2d210e01c884292bb212418c481390261fc24adc163072925662ca85aa92af0c944a7c94b129d255615880e7070d254e13f823b04f920860e5882092a323fc1e98900929f0c1c18282ab04561fca3f5c3050fd60bfa4a6c27f048609f24a5c31106261fca453c37d114e21da467c0dd122d210e010805500f6242a468c383004a243244bc06f122922ce04f80a30fe124361c180e502e624323ebc7090dce1f5a449c6c50dad247e35186b890d31a8c35948678cfe1a52431c6550cd1235e32a866e91b3236446b491d8b76173a41dc5910b4d213e4278580902b20542ae48358a861572491c8150aad249e2a18556924b249449386c6924b248449286b49243248449186a492432354490869691ab235441a868091ab235441d866a91ab235448e886310ce187246ac8d50cad247648e8869123e178a48ec91b123a174248dc8db123616f246dc8db112616a246dc8db1166164a46dc84f11b6160a427c857109e15b242bc81510ae156240ac85f102a15123eac25d015a1f523fbc2d703c61fdc13781ed112d211e1b6829c90bb2174423481190ba134440888d109d1217e42e885f1086134a404c809119d25263928730928f1c9c39749458e4a1cba4a1c70f0e392506387871a927f1b7c40d493d8d7e1b4a49dc6bf0da124e634e86ac926f19d434549358cee1a32499c8510cc120e62eb88389263176441c492f8b66171a496c5b10b8d24ae2d985c890ab16242ce48dd91ba15e2429c8dd0aed211e268885e90bb217442384aa90bb129c25f486f8ede21ba432c76f0ee524a64948560904f24a42af48dd925223742b1486190c2151a494c929104e219442e885310aa143a494c8610a95234e430854890df1dc4437480b8eca202a467c755119d23c63a988f090131cdc404483f8e6a20fa40dc6ed103521063758840900f1ba440388d30de9201e4038700924f1ac4492c6a112471a4c490c67d106b199c41dc8d50ca52146311885090b3188442c485b8c3e216a46bc61b10c5235643388d511ae186441d862891af235c31b48d591aa191241cc5e9107121b62f3886c90d7179443548d98bc221a2433c91f10ce23642ef88350bdd236646c85fc923f173448ec5b912371694449c58f116715fc46dc569109f155442bc8150a81217e2738810902b234440a885f10ae141c272884e902b205429948d1899e210e25384ba908b10ec42248cd88722112437c86f119a210c3bd48cd919a1e0a437c86f11a2210c3bc48d1919a1e02404c8090e8e234439f480990121d3a41fc83f0e8a234439e483f90121d3240dc81b11a61be240dc8070e09210642088d30ded210640387028faf1f5c46986f28faf201c37f485190a21f5c41d86308faf235c31f485191aa193242cc85910a220ec317485191ae18f242cc8d50c95216e42d8859107618b242cc8d70c75216e46a864890c7218c42d883b0c55216e46b863890c7235432348399072218c41a85f690c72364302486d90da218c41a85f490c72364301486b90d6218c41a85f290c72364300486990d2218c41a85f090c723642ff486190c2218c429850b10b5218640a853690232044430885910a21422408c8150a69211642288110fae210440d883f11b5231e117837e920b08a413689048ff31fe40ae806700c51fd63fa88c6917322e41c548b5861a0c3c45a88b2901f203c4494885832e2212425c84b0535246609983868ff71fec15249178ff6036248ac7f900c5244e0988386922304e41c3490f8fee00fa486c1010705242e3fa801e921303fc1c1490781260df2482c7f90449240e08483829203041c1c148ff82060e0a47ec25306f523ee128837a901b20341b748f9867e0e2a46fc341071523de19d838a90530d0c1c54825867a0e2a477c02f005a0e0c0eb837a90a7214c47784eb09c2085c27148ef91de20942668829104a133447788f711be12fc253884510221f5c420881b11b620fc21c83ab087520a625c84bd1052237a47bc4a300a21292455c6c111561b0a47ac56504b6159a479c335063a0fd418b48db91b61132412c82509a9233e467875c91e3233c3ad48ef904a135a3ebc7d708f12046408848891db0cc418e48eb81e20e12474c741066e1d0a473c679024219ea472c5b504ee16da471c6c105c21b0a470c873029a05223eac25f015e1fcc426c8030fe120d62f6884b0bd520be2e185c50b6a16dc2d583cd0b45207e0828382905b0e0c08483a9020920ae04c837c90670d1c1a283969093090412287ee9097034414b838090270504170838690431fd40e348238496091c3f748198cf2049c33d48dd91ba2064411882110aa1444409884b109220cc415882d103e13c427084f3094620bc41a84a509c607fc23b483588fa124441a84a509c6081c2434835893e123424e84b3098a20d426c4849909212b442688310981212e42688311096)) (q (ReplayFast.packedGroup 6 0x269c4ff8981097121b62ea886c944715bc50d4a2193d20c72405c07f0ff126be08c89ae92971a0c50f483d907a252a492c92711492116452859692d7229441d495f8cb619b23ebc6b7132f1a0c50f86a68fff15942b389b10ffe265a435c5d310d524061c18903075a2402433c86310cd24a615387fa942316d450885b692a70d9c4a9484f94221fc24cbc25d04be1fca45ec8bb117a07641f2820e914316d42df48f191e22282506ca0d132e213a44dc89b132e283449487d712be25ac42289250dad263e5068997131d219e44d88669273226c49c48a39136228a40ac9971029248644d8997141a24a449048db932e283446d4923932e248a48dc997141a246a42ec99710b9229650688a490ab283442a4853941a214c2c4859e9427284c40548a19426228250fc89b0d3128765068586943728342c24a1991361a6a485c02512152456034891491ab283444d89970cca2352402c805072927361c5834b1399285e1928318929b0a44131894c942b0e0c077895092130e0c0b9890894270e243af835f0ec1226e347889b0d1e0e24168869091370e1c0978690905f16bc417489986522262406c38b11be203444d4a1184ee02ec1c04a0f849a01f41be4a0d8af626142be499f8702168c2d6899e90bf265c4d38a0b0972217a505c14f14012826014811f103d20a60cd81931051281e48e88d8940b16d405c85b69407015c03c80c711b9222605d858b0b6e16544444a0182ae013c0a449bf8fea0b4c16689bf0291215e4cb84cd1332215a4ffc99710bd27f64ec867093f70af416087ee90bf266442f49f9866a0c6a488c86b0b7e174a4fbc9f711ed1ea648c87a9122122de1c381e9116d1fe603887f890d724a443548d992522362436c92910d924c64948930907324a441c48d59252235245bc387069a22da4fbc3ef105127a619689e90705242e02c8035121527d60fb828104f925be2e1882f11ca25ba4cec99d06fd27ce2b282610acd20462e0858b1075206633c867b103220424f8c36912a709ac4a949ef84da09bc3f747b38cf21ecc33d49ed93ae059c18e49eb87161fd447b49e982ea0c9c1bd49298bba27542ed4943928624a44f3855a925324a42b949e78aca159c2a983cb0aa1275e4eb838493cb0294050839493c70c7c1f5831693c314fc41a837b0ade15c44b98551124d277e0fb827c8feb0b641c447c38f8621243fa492b8392080a4aec32712b924be497892b0b6a16dc2d685a3079a16824eec34b05fd216e1c5882507e220a24d3c4cd132e21724bdc97b134d206e40d89a690d721ac42d4827904e15ca4a1c9290ae9269e4d3894290a3269c38c485990b2257c428866293b7216432f49d990b21972420c6dd1081275e19a817b06f92756145837e938f1f2c4e3499b83ee266a4bec0f9025225f2407c339101d22f63e588bc9303012c4c04963818e032c4b188fa90430b0441047c18f8e1f024a8c9510705274e4aa8375056520d6469883493a30d6441449cf82e205b41ca49cd84d620924e5c6db1081272601c890a91f30e2c166834d04ce23e24e3c94b04560c024e2c37b039226b2410c1db1041260e08e8902921f017448747c18f8a1f041328982928325ec4a0484f90ae213c45289730aa1270e4e1838911c60e1a4d5c9ab03ba0df2403c6c9135326a436c880693871b040a386c2938319ec33c81250709224e44987d6937f052c1c349bd80fe02043f649bb866a208c18b49b9845a0c9c17f49b781fa0e12444c5ab0b7d26461bd81d11321203e14c880e915f22bc4448394932b0d2c4ca482f8b8a20bc2d085aa91730d6445c49b58b6a26742db481f8706207c1e888fe9367269c38b495592aa0abc1c147fb856e1fea3f0c0d5106d1f763ee87e90fc126164c280b5070126c62b28567015a02bc3f848bb842222ea4d7c38301c2240a4d6c37b045a0c9c47d49538526254a4d5c03d070924fe0cc819110492186422855306fa0dec29f897310c2156c2b7497b92f624fa3ebc70712f61f5a403c97b100d234e42288d291b3257c46c485b92be216a42cc95f10b124ce4af8932904f21144134809908a218240ac96b108a2052494c845125124864b5895f108a248435948db908a25ac46d48d592d621144af88d50d29248e4b588451245246e4b588451236173a427c84512d6213a42bc84512d6215a42fc84512d6217a42ec84512d6217242ac85310a923a64748808907f23a441f49438e0e250a4a0c707128121064bd8840903725ec370881a93531c1c38549a78e0e1c324cdc2811335269604380890fd9268e1dc80c0904307d4125882093430ee446e499f905e162c2ca48bd8f9a076445e499d84f609e43f9499b8526092413e4895870e053444a499989c6085c2704997894607ec252499592960c124c9c37b0392264614388fa931f25ac4228857114a213c47a8552931b031c04180c09317046c08e839493130df4066807310552376133826b070202d406680c0930b09a41bf4987864a0c7a429c84510a6261c2a888cd130a23724c3c82711b923364b9853c908b140c463850492d725ac42281d3119925ae1bd896b108a0754466496b87062334018884492bf257c4b5838292f71b944bd86e2930b218449449838fde08cc43c4981806e008448548f987160d7447c488b86f60cac116888a92fb037c4be497f86fa) (ReplayFast.packedGroup 6 0x24bc2c58598934f168c2d6495390a6166c49749b99372234c4a1885312a6269c51c89b9145e29341bf49538b3624bc498858b12dd27ae1b389eb06ba0e2251cc1930715269e4dc88d31286214c2e58865125e162c2cc49b9832626e41c5836503f2269c42e84cd009a14f4063853f06fe28e44a985cb10ca246c413855111ba26d41c44a3986fe0e2c4dc89a710ba1334026853d018e0df446e8a39071126e61c289a710ba1334026853d018e217c505819b07161fd44dc837d06fe237443fc8c1071126e61c2885d099a217c50589a70a7a031c1bf838b070a055c02689b9149a172c432891b104e154401d887f0b1621543d688e5125a16844b6812911f20e223d6c3810b4625b449687ad1456220a48dc853123624ba4d3c53d00f215444138853017e172c432892f0b16166247cc8f9070d26e607989b91012234c29e8081134d26e63cb80f3137227242a8893114da156c3f98081134e28ec2cd858b12dd1fce3cb80f3137221944e4837d0b9624c4536837b11ea08ec2cd896f133e16340cd89f4937329b442980f30f2e24bc2cd89b90fe603cc4dc8a6d10a624bc2cd87990f2e210c47a89bd14d51fce1bd89c911e926e63cc87971012234c29e89bd134d29b64a18827101229b42a8491b8b161662437c5a10702214c496892f11ca16342cc48db91b621bc48d4919870e05441a5891912aa03944dc490f8082011c09680b3121d23ee477802b11f5253e1a5894f0fe60fcc4e3487590ea228250fca1f0cca218a3f0c37d007605e43f04a6d908614f2535c37b134e27824f2c13f027627923fcc96d0ff21fb241bc9b705d605224cec7d313392906520883694d301e443f48f586fa154447a8a6491370df403c889a8ff70af43fd47df8fb21f7c47e48019002204a426c84d0d81299e2d185aa926b24d43328670924f27fc49347e186fa01cc3f04a6185560c44530497192e221aa532c55b1445298e2d685c2913701ac04f882a91ef23dc1c548058d821b0c09e88051135298618383e70605297e116825494bb038448049b5946e0e2a426c89b0d852816502884d13692646195822d132122fe45f817f104920361c1815100562432419c8331019244e1c381810286244a52dc7f5025623dc1c4491781b6245a48ac06512291f562b385650b6a16dc508827b0fa91ff650887fc911b065c0cd8a1691170dec0e8888a8ffb23944da83810ffa28143f849c980a6008c4e4482b86fa20ac1d7888c94b308f419a831c8f3b08f444348ab91561ff44094811871628de1a5882491bf22fc0be88de941f283c4eb83ed146d23de1ac89d107de23da4d4c9a910221b2a506c38b111e23024c7c98f141a0dea522c1d105060812413c8270aca250c404853f0a7a0f242b349c98f322722526c26b14991f1e3e38a44946f28dc1be48b7916e0e1a4fac29113e928860b58a2092530b2c49448258716237c1fb8824908703ec421481390261b0251dca3b145d220644089e093a327441c547a18f421e744d84a578f4e1e8c4d848c9847a23224c4c37d00f2262252ac329047a0c6a529c3830052294a4a7c34b129d294e08f8950900320044554a5193ae0c72527c9ef104929361b3899a9497029c4154a4586f621241948a4490271b0c4e18812949309ac1a588de948f0dec14389ac948b089c4c84a43870e0534021891894830f0c4834a3f864e0c941bd802b070528be51789e0947b08b41a583049477288c47a89e091370b8c1738396923b0e0c08f891c8ff70aa43fd49219242224c44d88e391c61a7a4eec22d13b927264d289c8907b0df403c883c945f234c1be85530ab628ba4b7c595133e16bc4b74a3383a20cac12a4831864e0c62450c2f11141246e2d1891a936315942b389b106f623d41be8831146528e61c5836505a62302456c2ef05a622b251bc0a30066229a4a6c1fd129928d6451893a907b279441547e3841a1f8c41e49df8506277a519c0a90fe128c619382fe8faf26a43eb86c891730e2c16688b8945f2204444c8cd14452366036809c907b0c34187883c910320d4511888114351f0e0ca8367071528663438a1890df281c472837e93030e1433288e71301230e4fd88c2916f0bc445b4a13942621ba3e6c7cb0f992106364884092731b2c42048a183ce0b7c16e497192e22282499c85d124d21663438a1c90231abc43449f584c627d2452c64f11ae287c332886292e3168c1c08971114a204241cc83910b124c6498893290cb20e44994a139426219250cca191271287650c86a8904f209c50e49439286287250dc57114352826504838293e307f44f847bf8f7e1f0a4e3c7cf138d27b64f489ec92fb056c4be47b18f62236248bc0e9122d242e07b890a9237246c46c4a0b81e20f64505490b80f6242a45ec6af0d6d1f363e688bc920b08c448247b18b16246a456c365057e0bdc456486190c2286a4f0c9e11435287e3428a1e8f6f1edc3d8839491ab0df42a9897311a9200e0a58148917722ec4628200914b22944018889136128b60cd8193104a0d341c54a27944e23624fcc32513f124760148908909f16d42db80b9109d27064e088d9115e24724b8c5a30b7e20444b889b4945716d42db80bb017221c2514c8510e41289e4b5891c944b19441c183850cca239c433497192e22292492c53f06f60df42a9897312492606336894a934f))) (q (q (ReplayFast.packedGroup 6 0x28c2418c193071620c41c482cd033623da418c3891062064c513c38b05a60d9447b48318712064c1c5808b011a0dec0cd8831070a289c1c18057070e021c04488731006066c1c48193071602341bd899311ee1fa43d88969117e27bc3ec8a4692d3289c1c1838701ca02340cd89ed01e2021c044887302a20f141bd896914860c9c4d28887122e233c4f3810d022a01ac50a890711de02a411688fc8f63064c1c5838906b2232c1c04993833602340458327063120c6116834b064e26d417f883104de09b43f289930fdd20564788a12944f0dec0c987c107151ff63fe8a26919b23344ff4a658e6620fa438c38701ca054443847c98f9221a246cc8b311b21fc24a3c8e9128d23364668a6490bb2174466881492b71c4c4ad494794261cb441f88f090a321444a34a2390a21c8a4d9c9b3128d256e4d98722925f1af4367493d8d7624f2429c853125d23a63a888e891e31d4447849ed822627b23dcc7b912b5296652c838a941b28341c54a33850e28ca520ca4106f91e8609487a093931e5c4e4483593fe20d24b4c3870f52243c4b449ed821e27b44164815902a288a472c17311c9262e1c4819313bd21c6438898b008a244a43bc0a710ed200e078880294bb0e0c0a58a5c91ab154c46a87b10b6a16dc4ce886704f61eca444c8d30ab62224491884514211f263e48866933b16dc4ce85b48f4b1e9c3d288188f931f243e587b28fa31f443e987b293bf0e2c13589de911322244ff480d870600ac0a880e5101a0f5c4844a1f943e1a9a4efc367136926ae4d58257014e229a3e2c5a30f89211641a88cd10891fe61c180f1023e1fe2508c5ab14211e8607a88ce90d71b040a286c294232444508886a943b196450e47c5908a1f124a7c1411361290603981791481287641d8a1c946708b451947cf8f961f3c3e9894e949703c41c24a6786fe162c133859514cd1f162d5886a91cb039408549819302229246bc65b11ad1ece3d9838311ce0e1240cc8190709279e1c187f110e21fe247ac9ff11ea14fa3fcc14f0ff1246e2a8891a943b2874332866c8fdb27243f6481f8706288440f4a1b81c624024ffc9ff1446286c4f38926948329041be486b8b160dfc488886b11ca168c4b547f9804e2542506c7f513a20e223e0c197115322a41bf497f92fe1fb2448c4cd1332248a454c8a903260904122819b0712296644788f691530dfc0cd832906320b044548a59070222441c487c10326283252cc19b065229641be88a906320b041c481d1070a1fe41bf89ef050e03340c98a0d0f8a21ec1138a4a8f8f02a44834a4b903a095403c8a4a8ff3275c0bb831c926b250c4cf485d90ba288c50d89e71265246e48d855b143623d429f893293e3214c4a1892f133e27c240ac91b102928763448a1c93b7276c49a483b93b619ca4ecc9d9126921ae2e0886a904f209c2cd49439286166a429c94310a5263e4c7883a906b263c2cb49ff93fe20d2469c9ff11a5217642e8834937b26f43fc4a4994920e2a4d7c9af0705272607989c893ef27dc1c54929857a24a23e2c7c50f8d26763e5899c949b065c5268553104e0df43d0865113be099c13585a31472172c41c886d13722184517828710ba1334404808d00f221f413a858b0b6e166453149df949a277c4a98367032628da404c04d104e099c4dc85a3070223742c580c70b3214f42d688090b86156c5088a22946f28dc1c449538aa6209c430859b12a6172c41c886d0b1625ba4efc9df048a09040cd88c1111e0e22460c389032623024efc9df149a1e8432888ed136e0b0c15f838503362264517885f0fea296c45b48998b9629342a9882712a6166c41c886d0b1625ba476c19b0f421944194831893bf1e84328836713be0a5414681f7050e0ca4476831911320b14522881703d2078c1c389fb14b621e448c830b11bd29165228215032620ca526c7a10ca22934194879c949b2934266885d11a6250c4f089530b36282c13583671335282e2e5883910da162c4b74a4d8f4219445268a0b10de0d2c49f82d3071124fe0c883c70332013449f885b139a26141c080cf131a03044ea888a94170d2c52687a10ca2053c11e8385141603c4500888d03361fd415e8a4e93e321b441c486f847a0ca44374a4f8582293a437c365057e0c62526c53f1012250c52685cb10de1e8432889f1115a0e224f8c9f113c229342e5853f1012250c1bd80c7009a29a40c9838904ce066c4da4a698b4628e441c886d14d2250c4c280b10b1616642d685c30faa288c2ad8551121628b2534ca690aa2156c51187d50b8616b42c5859890df21bc41c886d13e6162c2cc49f1949a172c29f88091286254c2cd883910da162c4b74a2d91d60e1442f87f510e628b41c349b98b36267a48dc85d11a51e861bf83850f42246c4dc8809128627c449883851372246c3d089f1149a0e2a498c931071609ac078888110be1fd43e1887e9263254c2cd8931105e267c2cb8925071609ac07889eb10bd2496492824307160d9c4fa49f19012250c50584cd10ba22044a9859b1262162c4b747a1923626e4404894310a60dfc2c58599125e24c44b7819307161e844f885530ab6288c4f98a11129a269c2e149f3870216844728a628f430e2c5268860942328443d089f3140925361b5894c923726e440489430b9628e443249b9870a03c44dc4a3990a6) (ReplayFast.packedGroup 6 0x283434f83851006288c357815510ae263c52e87c5146a281c50e894111ae289450f89a910d2247c45e8939116129760788a5d115e05bc5044a558fee295247ac19b11e922b6193823d115a08b444e836306c2277451e89950fca22d40f282870fee231449587ee91eb23d41be89c3866a267a51ac8a3146a287436086c31386253c3e248f591ea0e240c98a2691631c4445889b312b6205247ac38911ea0df40fa819303360e2c4828a5891eb257c410814b0daa14fc1bd85cb0972234c47a893510da27c41be855107020e240c9818f031a0ee40cd838b11e6194447b89d9059a04bc16a82d70d3e208c44388eb1442039448083850cca239c5298a23023a27f442c86af099a228c4cc880f106a25d44cb88bd0d6e272c40d88210d5e239c32886d50a7e0dec2d18381097222c4191832110d6201c4288a2911d21c7c50989af11e2295c2c5892114c928860cd837d066a20841bd819307160e2447b82d705aa208c51088eb110e0b3434f895f025e172c25c88d311ea27c449a886d11e619444ec83b90daa14fc38888b106460c841c2866511ce288c50489fd0d5e21644cc880f143220d44a08975132e22f435b89cb136623a450988f114ca256c40388010f9a2132490c921140528a6514894911d2284c47888b114c9257e4af81930715257e1c38389069a0b341ac8828928b22c441d8859114625844e5881b128a23a450988f114ca28a440386b7132e19944af47d792be1f5a40ac8e914ca2052529ca531456286c42747cd851e1f323dec7bd0f761ee2532c72d14c920ee32d883a91d31ccc4744a19943224f2451c8a3127921ae43588048f3f1e7c3d149d193a20e2a506c12b1419202e058880a901f0be440748ad850e22b252ec0f114b927161bd8287138920461c589ef102126be0b9814b01e225f44d788e50fe223444de4a5d945629744274979819a03c40a5807912f224344b6808f134525fe1be80cd12fd217642e88f4915b09640e68a5e938b09144e248db86f60df44b985531332133429f85cb0972162c46d492f8ff624ba4c7c4b9099a26644c7482187120dfc0c989df10420dfa3dfc2c10f7d20860c9838b0712208445683828f4b216450e87a50fa21ffc3e248358b4612e44ff84cd10ae20d44b848f391e6091c1258a5894ab0cd444e8a5493af275c4d5482183260e241c583831042064c45483850b96193c25c88d306fa154c466894310a621940c9838b07120d2c0cd882504ce209c43689d90706065c137826d13f6261c4eb8a170b461ccc0c7818d1322298406688b10daa25cc44d8a0f0b16204c35787c1117214fc332869f124e228c3e2896b1276196450e866d12c2272c40d87e1099a26641be89730aa6193c45288d50d4e224a454c3830716065c454837a8fc30df43f0803b0e3e229c4a280a511d2284c478883f0e5a28a440386b70d4e252c4e089808ff70b543fd4a6183260e2c1c4838104ce0d2c0cd8824920b091c48248218fee208453082d512ca223a4fcc7f7104227e415e89fb12cb208c4824991811a01e44c848e3900e238c4d449f994c227e4123888e94c31fec41189050fdd24a6156834f05e207a4192892914c20bfc4b282291176073c0e5887512ad25c62d58970925f0dec424899193220dea4d4c91f135122f645e892e908321043e4893892ff25f44bf47a38f461e9c46c497980f203c401c805f12f1288e0ab880293a30b344e848e5823e2392452c64f0cb222944cc88da94ab27ec52a48e580522392448c4b91121224e4b089cb103621a444986b7100e1c5451188b1128d280e38a8a22928f21444a3499f864e08f418e47c98f92200247ac8d311e9209e413899e92ef064c1c5834b033625dc5018825071125de0c9838b12ee0d341c48359059a20a24bbc977136e0e1c1bd81930716262c1c48a2706b2015c0a68385033623dc3fa87e905ae20dc50081970f82212444f8831045a0d2c19389b511960c143f58a31110e0c7413689ef13a60ccc3ee87d90fb60ad44d68847050a0a2442587e29063064c418819b070a0e244bb89b7070e05341c588f70fea0dec02b87c10706255441b87e905ae21243fe80cd13da08b419389b502c2057c44389ef0f5226bc48187df13ce044403587c68ffb0e241c5835911960e024bbc19b10620dec0c9838b071223dc16b82d502d22572418c37b106225dc0c9838b064e0d2c11683051462066c3fe826f1342065c4f1830913ee1f9c4b189ee93c7278c44287e510911ff6412838892c721244ae87d912c5278e0cb819b13c51fc648787f0901f0d5c40749b18d821b0c4e1814105ca26c43fe49779316015c1c4883106f6064c1c589770f2e1e6c0cd89c906f6064c3e0838a93930e0c0a789c90702033405980c1031e031451388f7059a1fd41c3804312aa292c48c889511c206043d787b7139e260c1c249c98716099c1a5882492ef262c02b838910620dec0c9838b144e0d640cd89f7059a1fd416b82d5070e21240a68977019a0e143e0818f031a0e0c4aa8a4b1392200c4f687ed02aa1fe41c1818f03260e2c1ac89f7059a0e1c0a687f500ae1e8448b810d022a20b4197816d110e1eac3f880450f52244c45f896711b91fb63f6896d122a030444b89d5018a231c4388951105a0cbc47d497787160e04133897710491fb63f6838492ab2554072822d0696)) (q (ReplayFast.packedGroup 5 0xe223fac7f503260e2c0cd88b9069a27441c448b991720e141c38977101a0df41bd81970336270a45cc193033622e41c1838501e225dc1be819b032e064c1c58335133e0dec015890507121abc52c824b103e19945158a2691730e1c45c83888feb064c1c587f5033623dc1c44a2792ee015c0cb819b03260df44798383144e0e2c47b82cd070e288c266891b101e29344738937029e0b5c16a89bb066a208c44289e9136e1a7c32886d506b2063c0c685510e220c9c4da88cb149228fc191832106f614fc41385cb11fe24cc436811d146a27f443589410f4a25844e588b1100e1adc4cb897514ce244248ec19706fe0e2448e819313bd247648e838903260e2c133819b1369247648e83890326289a48ec91d00b6064c4af88210712066c47b812f14460e1248ec38903260e2c48e88d3070223d452a87f7070a03344c887fb125e212451980a71056207443d87ef1186275c3df48d38b9612e446984cd1332217449a886d13e2064c1c5895f1042052c36a891d07120e0447a80cd06f614fc4b988570f8a276c3e780e5070a239c07888e50d5e066c0c783b911e623dc46d889b137e204c0aa838b11ee0b3434f818d00f203344da894513421c7c061817900e6202c4bf8a41131220f44878115022222cc4f281830f6a1ef23e7c5cb0972234c266899910ba27c449a886d0a7e215c47a837b12e61f144ed838103260e2c36a891d0712033441087110f9e24a44fc869f11b620ec1c288e71136216435788ab143225844a089cb033622c433287d6923b0e2448e8193144d2476328838911ea168c1c0895f0b9612e446988210daa064c1c5838511ce1abc48e819b077223dc166812f0d3e288c266899910ba24d44f8886d13b21994448895f1042064c1c58803070a066c1c488f7123a0b5447a838112fa25e44e28810912327f438f88591432270c2a98891111225d44cb88bd0d6e272c4bd8a29100e238c512858b136124764af8821070a1abc07888e7100603940c9838b02961b543288389070223d406685a30b9612e4469837b0a7e01e448e8a53120227fc2c5893513e22564436891113b2066c1dc88f7059a04bc4df869f144604440878a1d131e19944518a0712ea219c50f89a9123e22f4420897b14521c7c3cf89ae90070e240c9838b06b2257c410814b070223d4066834b10060a1c4aa8327115a066c1dc8829136a283416a82d713de21244ae81c9138a292c5288837070a297c03c8901022221da456c335138622b4464480383260e2c1a587110712257c41086d50ca20e0447a85a30b9612e4469837b0a7e25cc4ff858b126a27c443689d90336063c0c683b91172) (ReplayFast.packedGroup 1 0x6fe24740cd89770702064c1c5835b119525de0c9897706fa065c0cd87f511e6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000400000000000a000000008000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000400000000000a000000008000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000400000000000a000000008000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 123, 157, 159, 206, 226, 229, 231, 235] 0x8a40000400000000000a000000008000000084000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
