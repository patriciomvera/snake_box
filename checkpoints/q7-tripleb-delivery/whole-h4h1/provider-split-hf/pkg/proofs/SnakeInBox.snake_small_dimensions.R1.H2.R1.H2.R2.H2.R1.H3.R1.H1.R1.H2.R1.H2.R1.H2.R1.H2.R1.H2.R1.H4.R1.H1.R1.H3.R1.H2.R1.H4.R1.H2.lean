import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x6604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xce595242)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a233c668cb)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc638a)) (.fork (leaf 0x1ee37c6b857) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14227c1081f)) (.fork (leaf 0xfe1bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdc5b1360)) (.fork (leaf 0x1ae33c638c3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xbf57723a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf55e3258)) (.fork (leaf 0x3e8770ec1d63285506a) (leaf 0x1538f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 5 (by decide))⟩,⟨(up h 107 [111, 123, 43] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 3 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 6 (by decide))⟩,⟨(low h 117 [118, 119, 125, 101, 85, 53] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1322240c809)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4246)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb6565234)) (.fork (leaf 0x1a224446889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (.fork (leaf 0x1e63ac718a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xba16c2a853)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x103145) (leaf 0x12789e)) (.fork (leaf 0x1a233c66891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc6d8623e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfcdf225c)) (.fork (leaf 0x1ea3cc728d5) (leaf 0x1578fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 113 [117, 121, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 7 (by decide))⟩,⟨(up h 122 [121, 114, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2402803004003004)) (.fork (leaf 0xd619c31843) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd1d9c336)) (.fork (leaf 0x17a2ec5989b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb255d2b8)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe9dcc252)) (.fork (leaf 0x1be35c6789f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x720dc1a833)) (.fork (leaf 0x1e61ec39853) (leaf 0x110619430))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdf5b736c)) (.fork (leaf 0x1d63346588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc357f23c)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf95eb25a)) (.fork (leaf 0x1de3ac678af) (leaf 0x184f022aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 111 [107, 103, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 20 7 (by decide))⟩,⟨(up h 119 [117, 103, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd95ab248)) (.fork (leaf 0x17e2dc5789f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xba56d236)) (.fork (leaf 0x17627c4d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf15db256)) (.fork (leaf 0x1d239454869) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c124e)) (.fork (leaf 0x1e6354698c3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xca58d240)) (.fork (leaf 0x17a2b45282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec)) (.fork (leaf 0x5) (leaf 0x2bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,⟨(up h 116 [114, 84, 52] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,⟨(forced h 1 0 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x72064)) (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x122894)) (.fork (leaf 0x1e62ec598a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc838e)) (.fork (leaf 0x1b235c6a859) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xee19c1b827)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdd5b3364)) (.fork (leaf 0x1d633c668cb) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc157b2f4)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf75e725a)) (.fork (leaf 0x1da3ac728cd) (leaf 0x1548f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 4 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 3 (by decide))⟩,⟨(up h 118 [117, 114, 102] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xba1340e80d)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x124898)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb8569236)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b826)) (.fork (leaf 0x3d0740e51c431052064) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c440871)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe35bf24e)) (.fork (leaf 0x1a233464851) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc8589310)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (.fork (leaf 0x1ee3cc6b8b7) (leaf 0x2b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(low h 114 [113, 116, 122, 98, 82, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,⟨(up h 123 [121, 107, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12620c09803)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x106605262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x123896)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb4561234)) (.fork (leaf 0x15e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12a824)) (.fork (leaf 0x1d6394718a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xde19c27847)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe05b9370)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc4d82302)) (.fork (leaf 0x16e2bc53827) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfb5ef3dc)) (.fork (leaf 0x3e87a0f31c434859072) (leaf 0x1568fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(up h 113 [114, 117, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 13 6 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 21 4 (by decide))⟩,⟨(low h 121 [122, 125, 113, 105, 89, 57] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xee15c1b817)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdb5af24a)) (.fork (leaf 0x1ca354628c3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0xbd5732e4)) (.fork (leaf 0x1422744681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c8a8)) (.fork (leaf 0x1de3ac6586b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121812)) (.fork (leaf 0x1622bc56891) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x130830)) (leaf 0x4f01e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,⟨(up h 117 [119, 101, 53] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x6a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcf597242)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3ac678cb)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (.fork (leaf 0x1b235c6a8c9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15a29416825)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdcdb2362)) (.fork (leaf 0x1d236464889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc05792f0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12d82a)) (.fork (leaf 0x3e8770ec1d63886506a) (leaf 0x17e6f52a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 108 [107, 106, 100] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 4 5 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 53] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19222424809)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd65a5348)) (.fork (leaf 0x17a2ec5689d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x11b806)) (.fork (leaf 0x16625449883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee5d53a8)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe2dbe24e)) (.fork (leaf 0x1a233c64851) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc758730c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12f82e)) (.fork (leaf 0x1ea3cc72875) (leaf 0x18c7112ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,⟨(up h 122 [121, 114, 58] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c61cc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xd2d9e33a)) (.fork (leaf 0x1762cc5589b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb355f2bc)) (.fork (leaf 0x19e27c4788b) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xeadce252)) (.fork (leaf 0x1e63ac728e3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x20230440841)) (.fork (leaf 0x1ea1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdfdb836e)) (.fork (leaf 0x1d633c6588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc3d802fe)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfadee25c)) (.fork (leaf 0x2023c4778e9) (leaf 0x185703604))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 113 [114, 117, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 21 3 (by decide))⟩,⟨(up h 120 [119, 116, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x12581a)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbc5712e0)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf25dd256)) (.fork (leaf 0x1101e9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3544e895)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (.fork (leaf 0x1e635c698c3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcb58f240)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (.fork (leaf 0x7) (leaf 0x2bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,⟨(bitC h 51 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 105 [107, 97, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,⟨(forced h 2 0 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2102202402803004)) (.fork (leaf 0x1be17c2b84f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820c41782d) (leaf 0xd159b244)) (.fork (leaf 0x17e2dc59837) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb155b2b4)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1298a2)) (.fork (leaf 0x1b23544c859) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1622b41882d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdedb624c)) (.fork (leaf 0x19e3346584b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11e88c)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf85e925a)) (.fork (leaf 0x1da394668ad) (leaf 0x181efc2a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 108 [106, 76, 44] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 101 [102, 103, 37] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 5 (by decide))⟩,⟨(up h 118 [114, 102, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xda1341680d)) (.fork (leaf 0x1d61b435863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd85a9248)) (.fork (leaf 0x17e2ec5783f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xb956b236)) (.fork (leaf 0x1762744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf05d9256)) (.fork (leaf 0x3d0760e81ca38862064) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f44087d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe3dc024e)) (.fork (leaf 0x1ae354698c3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x120890)) (.fork (leaf 0x1d62ec5588b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfedf63ea)) (.fork (leaf 0x2023e47b8e9) (leaf 0x2b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 3 (by decide))⟩,⟨(low h 114 [113, 116, 118, 122, 98, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 105 [106, 107, 97] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,⟨(up h 124 [123, 128, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x18620c21803)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd4da2246)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb5563234)) (.fork (leaf 0x19e2bc4780f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xecdd2254)) (.fork (leaf 0x1e6394718a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbe16c2784b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe0dba372)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11f88e)) (.fork (leaf 0x1762bc568ab) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfbdf03de)) (.fork (leaf 0x3e87b0f41e638869072) (leaf 0x188f0a2ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 113 [114, 121, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 5 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 57] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da1b43584d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xdbdb035e)) (.fork (leaf 0x1ca33462845) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11d80a)) (.fork (leaf 0x14227c4d897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (.fork (leaf 0x3e8770eb1c43285506a) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3ac578ab)) (.fork (leaf 0x19224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (.fork (leaf 0x1ee3646b897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcd593242)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x101dfc260)) (leaf 0x5b036)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 12 4 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,⟨(low h 117 [119, 113, 125, 101, 85, 53] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 107 [108, 123, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x6704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xced96242)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c7250)) (.fork (leaf 0x1ee35c4b857) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x7a0d416825)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdcdb224a)) (.fork (leaf 0x1b234464889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbfd782ee)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf5de4258)) (.fork (leaf 0x3e8770ec1d63885506a) (leaf 0x17def42a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 107 [123, 75, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 4 4 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 19 7 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 85, 53] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15222414809)) (.fork (leaf 0x1d21c434867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd5da4346)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb6d66234)) (.fork (leaf 0x16228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d5254)) (.fork (leaf 0x1e63ac71863) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe25bd24e)) (.fork (leaf 0x1a233c66851) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc758723e)) (.fork (leaf 0x1762bc558a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xfcdf23e2)) (.fork (leaf 0x1ea3cc728b5) (leaf 0x18bf102ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 113 [117, 121, 49] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 21 7 (by decide))⟩,⟨(up h 122 [121, 114, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x640a813024043084)) (.fork (leaf 0xd619c31823) (leaf 0x105603262))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd259d338)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb2d5e2ba)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea5cd252)) (.fork (leaf 0x1be33c4f85f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdfdb824c)) (.fork (leaf 0x1d633c658c3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc357f2fc)) (.fork (leaf 0x1c62cc51883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12e8ac)) (.fork (leaf 0x1de33c5786f) (leaf 0x1857032aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 111 [103, 79, 47] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 21 1 (by decide))⟩,⟨(up h 119 [103, 87, 55] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a2540e815)) (.fork (leaf 0x1d61ec35863) (leaf 0x133836))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd9dac248)) (.fork (leaf 0x19631461883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xbbd702de)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf1ddc256)) (.fork (leaf 0x3d03e0780e91cc32054068) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c5788f)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe45c1380)) (.fork (leaf 0x1e635469893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcad8e240)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x140850))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xffdf825e)) (.fork (leaf 0x85) (leaf 0x2bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,⟨(low h 116 [115, 120, 124, 100, 84, 52] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 6 (by decide))⟩,⟨(forced h 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x79072)) (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x620bc16829) (leaf 0xd0d9a244)) (.fork (leaf 0x1e62ec59893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb0d5a2b2)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x129822)) (.fork (leaf 0x1b235464859) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x620bc1682b)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12689c)) (.fork (leaf 0x19e3346588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11e80c)) (.fork (leaf 0x14227c4e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf7de825a)) (.fork (leaf 0x1da3ac728ad) (leaf 0x1816fb2a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 108 [106, 100, 44] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 101 [102, 103, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 20 4 (by decide))⟩,⟨(up h 118 [117, 114, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd7da8248)) (.fork (leaf 0x17e2ec5789f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb8d6a236)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12b8a6)) (.fork (leaf 0x3b0740e51c431052064) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023e440879)) (.fork (leaf 0x104a07) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf37c)) (.fork (leaf 0x1a233448851) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x120810)) (.fork (leaf 0x1d62ec558a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf625e)) (.fork (leaf 0x1ee3cc6b877) (leaf 0x2b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(low h 114 [113, 116, 118, 98, 82, 50] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,⟨(up h 123 [121, 107, 59] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14620c11803)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd45a1246)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb4d62234)) (.fork (leaf 0x19e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a8a4)) (.fork (leaf 0x1e6394718c3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xa213c2684b)) (.fork (leaf 0xfe1dc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe0dba24c)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11f80e)) (.fork (leaf 0x1d22a452889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfbdf025c)) (.fork (leaf 0x3e87b0f41e638859072) (leaf 0x1887092ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 3 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 113 [114, 121, 97] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 5 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 89, 57] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13a26c0e81b)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xdbdb024a)) (.fork (leaf 0x1ca354668c5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbdd742e6)) (.fork (leaf 0x17a2744681d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (.fork (leaf 0x1d638c6586b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394568a5)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (.fork (leaf 0x3d06e0d81aa34862054) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121892)) (.fork (leaf 0x1622bc56831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1308b0)) (leaf 0x5702e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,⟨(up h 117 [113, 101, 53] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 42] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x6d05a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x122814)) (.fork (leaf 0x1762dc59833) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc8250)) (.fork (leaf 0x1b235c6a899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de1bc35867) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b324a)) (.fork (leaf 0x19e334658c3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc0d7a2f2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12d8aa)) (.fork (leaf 0x3e8770ec1d6388650aa) (leaf 0x154878))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 44 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 4 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(low h 117 [118, 119, 113, 125, 101, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x124818)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb7d68236)) (.fork (leaf 0x16e27c4b817) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeedd63aa)) (.fork (leaf 0x3d0760e51c431052064) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe2dbe37a)) (.fork (leaf 0x1a233c48851) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc7d8830e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f8ae)) (.fork (leaf 0x1ea3cc6a8b5) (leaf 0x18ff1862e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,⟨(low h 114 [113, 118, 122, 98, 82, 50] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,⟨(up h 122 [121, 106, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11620c05803)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x123816)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11a804)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeb5cf252)) (.fork (leaf 0x1d6394718c3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe15c27847)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe05b924c)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc4581300)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfb5ef25c)) (.fork (leaf 0x3e87b0f31c434859072) (leaf 0x15687c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 113 [114, 117, 97] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 6 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 4 (by decide))⟩,⟨(low h 121 [123, 125, 113, 105, 89, 57] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12589a)) (.fork (leaf 0x1aa334628c3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0xbcd722e2)) (.fork (leaf 0x10f19b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c828)) (.fork (leaf 0x1de3b47586b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c4f897)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcbd9031e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1005f93f0)) (.fork (leaf 0x87) (leaf 0x63e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(prev h 3 5 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(up h 117 [118, 119, 53] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 7 (by decide))⟩,⟨(forced h 2 1 (by decide)),(finish h)⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x610a212422843084)) (.fork (leaf 0x1be17c2b81f) (leaf 0x131832))) (.fork (.fork (leaf 0x620bc16811) (leaf 0xd1d9c244)) (.fork (leaf 0x1722dc5a839) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe95cb252)) (.fork (leaf 0x1ba3546685d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdf5b724c)) (.fork (leaf 0x1d6334658c3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc2d7e23c)) (.fork (leaf 0x14227c48821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf8dea25a)) (.fork (leaf 0x1da3946686d) (leaf 0x1558fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 110 [106, 102, 46] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 20 6 (by decide))⟩,⟨(up h 118 [114, 102, 54] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd8daa248)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb9d6c236)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf0dda256)) (.fork (leaf 0x1d239464869) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc4087f)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe3dc037e)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc9d8c240)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xff5f725e)) (.fork (leaf 0x110a1f) (leaf 0x2b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,⟨(up h 116 [114, 100, 52] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 14 6 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 5 (by decide))⟩,⟨(conC h 7 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x12222408809)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xb5d64234)) (.fork (leaf 0x14224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xed5d3254)) (.fork (leaf 0x1e63ac718c3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c2884f)) (.fork (leaf 0xee19c2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12781e)) (.fork (leaf 0x1de33c4784f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc658523e)) (.fork (leaf 0x1762b45588b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfc5f13e0)) (.fork (leaf 0x3e87b0f41e6388690b2) (leaf 0x15787e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 113 [117, 121, 97] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 103 [119, 71, 39] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 6 (by decide))⟩,⟨(low h 121 [122, 123, 125, 113, 105, 89] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1422741081d)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdc5b124a)) (.fork (leaf 0x1ca35462845) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11d88a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (.fork (leaf 0x3e8760eb1c43285506a) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x15226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (.fork (leaf 0x1ee3646b857) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xcdd94242)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1025fd260)) (leaf 0x5d03a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,⟨(low h 117 [118, 113, 125, 101, 85, 53] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 107 [108, 123, 43] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xefa4bbc1d3039a223a4bac3fd04be255c417c3fd105e0194447495787fa03144ab48d583b623524b9c13307f925c61df847d078925be4b484089243100c487888f007224824b6c16d042d25ae1cb8399111925a61f282550815259e08c811b1115259606f80bf021603e24b1c35306aa22324a5c94b00860fea4b0c403036a06e4217892d07f1257e1b4836b1121257648781a492b70ddc2024959874e10224abc137026120be094812f105e255609c888e92a7017c048495187160e34448494f87920d3c1df494d85e60fea4a5c045053a100a4a4c16703da079a4a3c3ff064a0ffc16e82ab06560c6a4a2c447020d250e0d98402928317fc30a493f8c9204f4325493d81520fe249dc37b0809229e3d488a70f5524e639881e90e6524de1fc8435014924d6203846103e922fe03488bf07f124ce386871c914b1d74452875e92630f441e3492f8f8624ba454c8a90f9924be45487ca925b0e4c106840292570cf4204492988020d64240835691531f1c45487c8924f0c2c184888c924b07d42034885910a2242491c33b07c20e9a490c403123e11640d9491f836e100a48ec305081524560c789149237032c10b4919820a0fea48bc385070e224248ac1871115244e05580ad111d24460ec81d71115243e0de81c1111d24363f387f690d721ac34f490b90d61a72484c86b0d35241e4358698919f233c2e14905919e1702481c8cf0b7d240646785bc91ff233c2dd48b7916e16d247ec8b70b6523ee45b85b091f322dc2d748f7916e16b245dc8bb0b2d23d645d859491e722ec2c948f191761642477c8bb0b1d23b6468858691d722f429848e9917a14ba473c8bd0a59239645e852a91c7231c2874895912a13fa470c89509f9230e46184f09173230c27748cb89c2232c45c84d291bf232c26748dd87e2057a46dc1fb080d236619f840891af0fec17b847305e923560ef888a91a705b40d7486b8d2a226434b48b582020fea457c3f90146203c05348b1873e0e8444648bf854e01ac1fe48bb8b16225c2c648b78b5216ac459c8b305b2033c1fe48b3819a0fea460c599088a166a467c5b7113e16e2434c5770aea10fc2a548c58abe026c2b048d191a215c42af8561118a234446488bd0ae221a429085310a86234445e88c70ae221a42b985570ab2152c29f852f119e147a462c535087a14da434c5610abe145c21b851891a3234443488bd0a66232429288c50a2a225428288c1116622dc45d88bf116222bc3fa87f3092922be45784a2916322c425848bf917e12ea45dc8bb099122de45b84d8916722cc27448c1918213da434c8bd1192231c44a88c30a8e152429a85370a62148429185170a32144427f84f110d222e445a84d109a61334260886b097d21a627084db09ba028443448d1917a2324463855b0aba152c46685430a62148c467c50f0a0e10cc28448cd8a9614d421d85369197232c25e8893097d232e45a84c090d30afc1fc48bd8a4e227429448c9918e231428948c7918e232445e88b9116a138c27284dd09a2134c26684c110d212fa464c8c309e5231e44a8500918b231446188c109e9231644a8502918713ac44d84ec912b13e444a84fa918322cc45e84e6916722dc45984d6916f22ec45b84c6917722fc45d84b8917f22fc46087f30fe2124a460c8af094122fe45884ae917b22cc45c84d4916722dc45984c4916f22ec45b84b6917722ec45e87f10fde124245ec8af093d22ee45884ac917322cc45a84c2916722dc45984b4916f22dc45c87ef0fda123a45cc8af093922de45884aa916b22cc25988b5116e1fac3f4848a916f22bc24c48b59162129a459c8b3116a1fb43f5848c916b22bc24d48b3895222c61fa84a4915f0fc424b48ad801211bc00548ab801211b400548a9801211ac00548a7801211a400548a58012119c00548a38012115400548a1800a1094003489f800a108c003489d800a1084003489b800a107c00348998002107400148978002106c00148958002106400148938002105c001489187ee0fcc209488f87ea0fc4208488d87e60fdc207488b87e20fd4206488987da002a443c3d5001522161a2800691070d0c00348818666000a43fc2db000d21f6169800290f70b4400148798552001a43bc2a5000521d6151800690e70a840034871853e001a437c28b000521b6144800290d70a1c0014869850a000a433c00705060012432c00705020012431c00704fe0012430c00704fa001242fc00704f6001242ec00704f2001242dc00304ee000242cc00304ea000242bc00304e6000242ac00304e20002429c00304de0002428c17f0009213e0be8004909b05ec002484b82f20012424c1770009211e0ba8004908b05cc002484382e20012420c159000120fe0ab8000907b0554000483b82a6000241cc151000120de0a78008906b0364002483381ae0012418c0d5000920be0698004905b0344002482b80f60012414c0790009209e03b8004904b01d4002482380e60012410c0710009207e0378004903b01b4002481b80ae001240cc0550009205e0298004902b01440024813809e0012408c04d0009203e0258004901b0124002480b803e0002404c01d0001201e002801b000d20160028019000d200e0028017000d20060028015000d1ffe0028013000d1ff60028011000d1fee000800f00051fe6000800d0005) (q (ReplayFast.packedGroup 6 0x260447b85ec930323fc4c085d891c70fbc1da48e784d602e247ec8fd11cd25ee47e856512f6238c2be48ff91fa23fc4558566914f229c4b44a2d8f0a1e42515c7830f2128a63c2878e944f1e0c3c74a258ede1de24bfc74712fd288e397873e94431cb439f4a1f8e5e1cf250ec72d0e79286e386871e94331bbc3804a178de21c0250ac6f10e05284e4c486de90d719b44354a118cde21aa507c6470cb52836322865a931b191c32e48f58c3a18ba4c5c98b0c1923ce4c5860a91cf159447f48fd91fa239c29e48fd8a721542486c7cf121924163e787d291bf237c2fa48c391be17ca4c5c8df131617da480c9010bb5237e46f88c3120a23f447988f50b49237e48085de930f24042ee490d8fa22432454c7c5115125a63da8968935b1ecc4d648a78f2e229a47dc79511f525fe3a8897e91431d3c45048a58e9a22944c38756914b22943b049898d562622481c6a912052656353899491471a94451486b8cf621aa485c6791215242633b8908920f19d448348b98c9a238631b89838c4223c630988f98bfa23be2f488f79302175247fc57b12f52606471898111fe23dc2ce857911dd26064c085c891c7158c455c5390a99239626688e4930b132c472490d921a261445587dc930b26143f2490d921a238c45587da91c726143f148a7914e1e9c471879e914f229c3d748fb91f61e94471879c91f7229c3d6497f92fe261c3ad497f914a1d92450c8a1130e1d62450c8a50ec526264c488a112fe1ada450c8a10d8526264c486ce9207240c47d897f0d6923ee45086c0920726243664995932a240c4bf86b29207228435f499593121b2a451c8a3132a25fc358499591421af2451c9890d9121ae43588a3132a1a1a451c8a30d25242e4858903132a1a12481c8a30d2124264848903132a1a0a481c8a30d1d241e4838903132a1a02481c8a30d192406480890311e6168447d4901930217324bdc97b120223e4478859e92f726042e548e591ca25ec4c188e11172237c4c64a0b8e96236c3a4492d925a083c1fc483581d61004076883512b926860fb840507c22682504c97907860934201491b87d20fac48d83fc940f03d422180f6926f24dc49e4a0586360ffa501c89d00f9280617b83fa93ff0bd41fd49fd91320cd24fdc3a9081127e618e83fe93ef0c641ff49f586f210124f9c35d0801225e44b80ba93e3068c20049ef912600824f6c10707f527ae0d0840093d3040c1fd49e7913601624f2c12d07f9278e09583fc93c304c41fe49df8362100a4eec1ab0801276e0d4840093b3069420049d7875610224eac3ad0811274e1ac840093a30d6c20049cf8372100a4e6c1af0805272e1ed840a93930f5c20549c7863e0ffa4e2c3a50811270e1ee840a93830f6420549bf85920fe24dec2c107f126ee16383f8936f0b0c1fc49ab858a0fe24c7c31b07fd225618b83fe915b22b413648f391e622542bf85810aee15d443480af0abe15942a7898f0a6a14dc4dcc089080d225644a855f137226ac4db898f0aa214e4472897b1306238445c898d11be132c21584cc937322542af89ab0a96153c4c789b78a6a020c29b49b58326066c445496d84be032c4b649b3811a022c44549b18bf20bec2fd4923924610224d7c3c309060ef24c6c98d09bd225644a856892d325a43de49ad92d21eea4d5c8950ad5260e4c1850a92f725ec28d49a981c6039446a481b880200bc40d81a491a306240c6818111a20ef24d3c3fd00ce051c4be49a5880a0cec1c7837693471e8412687a2934310140fc81fd08020cec1bd499f8de6070c37a499d8c920c3c325499b8e620e2439948498802068c42481a493332444203499787f60cac14982f6932b19fc474867c9327195c32c86490c9618f4229863493231bcc1b186f491970cac18b48ed835610a40d348c592960a6c1fc48cd879625e245ec10907f52326201818104122482463c3d112c60ef2468c3d1080523a61ff88e9029a0cb41fd48e9865e0fe2475c0c1028603ca45dc1b5080522de17582ed111925b6125896c919f224c14648c18de6071c37a498b9316230446788b711ea169c45d88eb11d2234446388c9117a161c2ba85890a6a233446285350aea023c28348c58a1e148c46285370a6a15dc2ba85170a32026415e83f8918b14c428f852f0a8a155c462856c91d323a429f88ed10d2154a475c8ed10d223ac2ab856f11a21622460c9810ba1262e2f185e1131623042e9498b91ea168c47e8905118726042e748f591ea230c44a856f131623ac2ac48c38b0a22542b4855f0ac2160c2bb84410ae922564c585550aa623344c7c8e70a75262e47388e90a81239e473898b131e2254461898d1195263e4c1850c931725ec28e498d931a262c1fc84db053613724c6c403131a262c1fc84dd0532136a4c6c3fb09ba011c26d498b89b6252c26e48a38d12228c34548a18d72228435d49898d8a262436286c7031a101a4c4c40113121b1420381990d8d2626201834d0d8d261e4c383f90eaa083c3a949878ea624b43aa48e391c610243cd83cf0f31238e2008799047e1e6a4b4c4090f7225a43db48ab8fae22ac3ec49858fbe22b43f048eb91d21514475897b11921482474c8e9130a260c471498592f6147a4c1c50700c214224c0c5c507fe0bbc2e3497f8d5e05bc356497d82520ff24bdc517117e14624bcc3c3090a) (ReplayFast.packedGroup 6 0x28044ff88c5048e273244dc22711352c0602e809695ff2a44121883190620882568c0cb15a12bf609d813508292bee1fe8137018a2b2257cc24314112bde20189cf085e22ea4afc6f312be1bd257aca7304560f0a579c24b0805237e33981450ce1299653288df15e217ba46fc8df0c0d2bc62fc85fb0bce113c2f24aef931a1c12576c2cd059e224244bc1190426225a4c4c39508112a2e0728a8a90430ac4159888c904b044408684149047208c4128821140522be1fc8207115d205e407881713d11fee2e988e10c06181453f85e51171236e46d840092972b0c39a873713361c8445548c5918a252c1fc498d83c2101a507ca0f131a192432586410c6a114c31947f98ff21fec46a499585620acc458490992122652461c8c30c0d299646f860895832b043bb4903920629944c486e095d7240c36e490192061b6a539c24d08060f4c539496b90b225aa54cc85b073e258c54c890113f92a2e03f8a8a94eb0d3c53a4a3786ea28da425c84b08012ba61b2897706ce25fa422c84510a2086246ec8d911b923864c388e095cf0844109888a95cb0c0c4e04aa987c2102a450c7451141209e13189c290570a5c4a648e5872a0f844e1487186de102a49ec03d127921d643a88711401282e50588e4918b231414c83fa904320744108120914b1cd4561cac30e862292412c82510560482411c823104e0482516c7710ee61e0451689a311522a5449789ad155223ea4b5c96b067227f2571c40313221002570c6f308be1bd256fc0fb085a03e256ec199031a100c1a68400909f213c4474adb8c7a194a546c54b1519255609b8954908f085c423821e94af07dc0438a5695b3102416b8958932719644c986330c792b5e20188bb08ae250a40dc8491036223a56acac10ee92b4e07188ec95a3091410b492b848a087a4e2c0c11389236646c892b08012b365668408959f00e449b48ed847623b244dca8f1136223a566c9fb08f62752565c89b03da223a476c03101e52576200818312b9212e425884f11d9229e1ff88a7138e0c14564c3fd13c210d44f24a3194620ffa563c147116928c61938a3091071b8c20186f90df6264436988a293a727cc4e9888311212b160488823012528962fc85fb022a045c447483381e620cc07a48c5808e23142014a8d91fa23fc546855e94b30acc16f829514b1229e474832713c125fe44f8890920323642004a9992562a644fe4a89880a2a244fa4a6394c6179c1fd85d314fe24042f786029417282c4bf48a5941622924c3ca63130d241e5328906932b29944ca490394ca240a509ca651425230e53188c29303298c48048df94c6237a4c2ca63130a260247fca63130a23fa47eca63130a23f247ac8f311e9268e4d188a691f7268c47d48e591ca2892450ca0b11412b0e472876a958323943b64abf855a0abc4464abd84b60904105814b04d222b255dc2ad055e22c244bc0c9112d232e46583fe957324fc32b4ab786e20dcc4464ab58c9205043254ab383d607bc20a4ab1830a062c4454aaf860a0ff2556c1d5080d2aae2bb82cb0ae9278e1fe825f0196278a554c78d0ef61df2553c90f02ca273a552c09308620252551c05d02720492550c03103fe254a54fc3ff131e271c1598926953b267c37486d10dad2a6e0ea840695330d1c1a5888c952f101c0c48a3d83f229b6231892493170f241e248f394c623cc4c58a7f0bc9262e461898a91cb1d9c52a876894c71664060859a9347268c20187a314c62392532ca6514da1002505ca0b147a100254ac7d512192a4e0b68a918486085a547c3b1075e2242546c577015e15d2545c03d13df00944f74a8988ea24ea543c023006a27ba472c3d107f525ee1e7840890d3071444748fd91fa21a44bd4985930a00cc4724a858df22a0e36b86e895031e1c1d8878894ff17e408985fa94fb1cc40f8873294f7086c22c821e94f31dcc3be495b8c3e189a53ac39f14e9254639889510e6521e649d887912b529de0b5821694eb0cdc4fe4a73849e0fea538c1970322222a537c03713d129b6350892b0d4528f63a48a3d0e9529ae2bb857514d302cc05a888e94cf1ca439c4a658d4223643514a49807e2922531c7a1049e1e8a530c6270c7921fe4ac887f13a926fe4df8477135521ce19d89d393a621cc4f949a787fa097c06589a694bf0214043888a91b323640ae840494bb100411d803113e125ce1fe8137018625ca52dc0e31115296614788ce94af00944a94a558746085420549bd91d222fc4de4a5387fa27944a48137111d291e0428a4694a302f406d8896949f0b9c1e883bc949b0ff409c806513c92466087802f140d25ce1fe89e1087225ca4a2c3fb128a2462525c2e107960f1a4a9c14312a52926012808701ba27ba523c14300b60242522c0f1089603ca521c10b021e223a466c2e1119929060a180bd01e528fe20583e1072a270251ec201071e101251dc19d033e222a51cc39b073a223251bc39b146b0d044fe4a338e721cec49c87250e1e1c52518c3ff05ba0c844e34a2f84be032410b49698e261c9a455c7130e4523de37b870691471b543734907920e228a477c64f0cc123e6327866691e3188c31c49838c4618fa470c5d70be122e62eb85ea9303260445c8662930326044708650930326044c1863a9303260447886249303260447c86169303260447786009303))) (q (ReplayFast.packedGroup 6 0x2df6447890f02ca2bda589c40104761ff43ff8b1296bb2d7444749b5936a2df24c9c86913c12dc64c383fb0bce17bc5b84ab98c4e2ae4321899291b70e3c46d484f909e10225c7cadd03022c942004b8d8426084452f4b2b82d608445954b8b912e23525c4c23b10d2248c2004b8783be225c51d49e1821e00ac497496787fa222c4b380c913c1272618289c8970b07542034945821e00ec4a24b6f8ffa1ffc40088c892d72c244b5888c9707102c1f08b8292e725cc5bd8b6e970728e44e04b81924e2702509c14314252dee0de8b7a96ff24cc50e4b7d9516222a5bdc163139d21ce439840096f30594447482392aa208c4474a0380ba280a5bbc409079a0b541ce892296eb051c1fe4843909a210a4a1c03b12852dce20483cb072a2562421c84304312396472840a938f03a44e34b7194fe2a02411c05d10452b6e3138adb11bd2dbe4178b6d8076070456b49c781ce222a4fbc9f708f2271a485c6531215286e4808a1a96d70b2c04b49f9855627e25b4c03103f2024a5b3c6fd13892d964c886d296c7042c56f4b61828623b24e9c85d12a1243620186e5133e2bca454c8a9121921e643c89d312752d7e57586ea96bb00ac503489781c6225a43ec401031221f251ac39714692d6e47e88b894371bac482c6fd166d284e01881f90121252e4b4894a92070d0453a4b4d8e561ce257ecafd039e2d32508ca11120521ae4358a12915322a448249c5938a286a500c9c50e352cde4e287189187230c59b4a6594ca2cda485c66b12152cd63028b3491af235c50049f993f20ffa5a3cb47080928d61b68a3492d7215c4b54a9990b22a62546ca8d080d27ee4fd840895eb25ec57a4a598696296253ac37114e92b3e1fc80ad159d2d6606089829313036c520491f81ba036c4454a8d830207e42328a8c91f3194c47c4b4d969a25524c1c40907920cec4ac49419282260a4c5c0f9084e03da531ca6316691fee3fd8b3496731bec59c488383aa101a51eca3d080d241e062888e91df23bc483492f81f603044ac4ac195821dfa477c8f111dd27fe37986f513fe24ba570cb3915c2220a5aacb5507fe262c4d7840893670fe4033820704be100c0b687f911aa26cc01e8197123e24da579c6e9169d262e20381dd081526be5398395135e262c173834915e52cf601580fa96a7100401881f916a62cf2565c66912152d562048b55080e2b2c2008a7316422c6c4c44b578f0e2c0c3c44b55880e2b2c56e8b3c96a7291c55849898062077c4c449f986020c8c4fc498994822ac459ec40100622cf2565c3ff14e625ec2048acb081628fc4c4839506160c2417383c512c62bce57983fa937b2bec4de4acb83ba101a540c60316692c861e08489077926264bd89890785294e0f18a5294471dc439087291446282c204871514661c94450877116422b543c38789150228b41148acb11492d4650588a10e6a2b545618a2c969f1be459c4a3d830228f25a6c1c915f92b7656e8406969725043144aef865620aa478c94111e125fe398873314fa25fa574c8a315d22bba4bfc38d12fd224637c8b390e29213e19d8aaa923f247c42781e6913b02fc4874a258bf217ec512889d11212d2639288a491bf199446f49dd93ba1002542ca85167127764ee842d13b52c36586890694db29b42034b4786760f8443c4b458f0e2a3c3c44b43880e020454b4a4b872a292a467c821111a0a544674b41933e1b4259fc8a315dd2cf620081f913e12b9620583e715c92cee4b9882e950b1b9420184010da6267c5424a35867228d24c2ca7d111e2c6639881ed0e652b2e398873314fa2b2c4a8489185fa0bfc4484897817a225a47bc26504b2270a58ec649163a192a513c3bb138124be1b28890935b26b44974a3792c628da590cb21144d28b65908a2c95df2bbc47b4a1b95de286a499caef12652c365868b19130923f658688fc92832c644a048f5963223d2479cb1911e6187431848a9964222a2497cb21125d2ce65778708966f2c6430d4b35963218624e2caef0e1524c617383c9072a0d24498487d880207e452e4a8f9606227454749bd87fa03141fe813712ae26f44f2487b90f621f44ac49fb818227ec24489c4960b2cbc5824b3387960b841df4b3192f603d2597c3e100be1012596cb0304312cae12f8ad091f323e446f4b2988160f8c5724b2788b627aa592c3c9072a0efa427c8291032213a557c25704be2abc2054b238dc62b843724b218f7e09843e04b1f82da080c4e74b1d828204fc4474b1b85d203841fd4b198c1e2c5c3084ab987fa18d43208ab8962f0ffc183811d07f92c5601789d8962700bc4ae4b1195aa1dfa52dc0e514b52c3e0a18aa2951b101c1048081124923fe58688ff15192c3629a89b90a6d2c2e48086ea96130d3c1a8888c955710241e489d491ff23fc47e8aab0ac12c1e030805f13e9256e060895892ff07b41c5897e92ef1bcc4bb86f49213237c329866495d31bcc57486f491bf237c484490791be241a485c8df1215284646f8a1090d7237c435497f92fe223a4bdc97b047e100254ac25704c2272a513c7150e56288c5058a27134622a454a892f135a23ec3c5877f15aa228439c8a33133b266c39049938cae264c4ce895a960b25bc1f1811e9607089c114888e93ff1bcc1b386f4913708a444d4869847a25ec20048c18de61bd446088689403) (q (ReplayFast.packedGroup 6 0x254c56289d7165e101443088e4932b0c14203840103f2208418a8311062626e41fe8b17153e265444c8375120e25ec55081430062254c5098b69158a01842048a3506720f8420189f511ee0604593838513b2212446e81bf121e058444f895715f6239c5768837016d2a8655084049647241459b8b230dd1241e189831506222a7c4ca8821077e25e41e18add1102101c20080311372254c202814316d229cc2018313062a0c4454f837503f20c141fe8907037a05944ed88bb12c22bdc2048b2f109a23141f082cf173624ec4db825306fa2ea2483c305060610042018407006226e40fc8143158a2da4189831506222a7c1ba83fd162e255444780bf024625bc47b890704062e5a483ca730806101c1fe8ba907060e044698889013e07944db89e50166241a410c407062a26e4185830910420fec55d88b1080200b40fc8aa5101e02b440c83f9132a231c46889d915ea2b5a597c40912a6284c2028b2f160e21fc48b48b186160c245848315164a10224efc8bb08ba277a55dc82107f6101c18a830b06120aac55d83f9118e22c45848b25081122c65b78400904300ac18a830507fa26e4203882108062b3c4ca88b1080207040fc818113b22bd45b648b186160c245848b2508112b3e1fc8209159d20862038315062226e418283fd0612208418283fd06120c2c18a80cb12c6101c4dc88b1028e0fe4155802b1206228c4bd837506822a64406881913d62c9420448b186160c244b18315073e0ef453988571162101c4dc830507fa205c40a880d05562cd41fc482190422e64457480d92062a9240ac815101a27a2481c1f903ee10044818404914f0ff44aa83f904122bec453888f12260324031888b07f2023449e4b3594e60f441fd8147019600dc45a48b19162293a4a9c1f712a52a061fe8067134e11444f14895962e23a444a48ff91fe2a0459a8af1117122d645a83fa91e323c447c47fb94fe2a02435c21102d22a425dbc24317352ee645c88f0952b18cc4784a1596e217bc59a89b10ba62d6a59bc6ff166d280637f8a00938b1bfc4e24aeb95d61bb2480c9011429238648086ec91bf195446f48c3918618aa479c8c311e52996532862a91ff23fc470498791fe261a504ca0915292a9e5538402926f24dc1ff4971832a25c2443c2e7110d27c61e489f0970721645c14b299652102a528c11914a128164dc8a04946328c42e9898114ca2ee45db865f10d52ee65dc865f10d52ede51885d3130229945db87fb11fa158447f854b14c60cc44798a0f0c5627e430f4a319462299446189870bce23f447f85610a960ffc16e82ab06560c944c74bbb87fa18d449f8a0c946323cc518862b141e197c435482b90560fea5b8c8fd130d23361ca88cc9463187c1ff865f10d62edc5dc8a3111fa23fc2b0854b065227e2518c3ff0c3e0c045188b7095e70ff431a893f15e52ee631a83fd11e624fc5064bb791e618b45074bb59186187c479862b141d2b36422884313d524de17188ca960b101c0fc818912492e5e1288924958f0fec12580cb158e051c0208b9694df0fec0a38a6e95c3236419d887c921b24345708b4e90f321fc43c4b2b96562c12409c813103224da414c829174d228e1cf897896732d3c59c8b2311452b1e1fd804104962b1a54ac979077e2b74469482f962e23a4186882e974b016c509489b87fe0b9418488ca910f2c5c4dc88ca911329cc462835f11a52186430885d10be2224443889b076522d65cb88b496831b942018a1514322d04480497195ba06044b88400906b20d407848d38806080c46948bf872a25e2580c0ab16012ece2008031047607e40c4884893630fec2f289b117652bbe57783fa942f2e7c4474a15942a285c59186ea917323fc45c4ac787f6032c5634bb38bde2a0249dc4051276236c5d94b05912e222a579c6410cad2c9e1e48b269323100c371899115e520ae1e8882a93af10244eb8b0513a926ee45b8b0916492c3630f893f1619272e18289ca909f10241f0884e93570fe44d589bb117e2e92557caaf15292c9e442897b164e10024fdc9fb159a27544bd8a44964f2c9c4f84a51818e29424a1c403121e092c4a18aa696b30484092896f16b127c64bd888513e12ebe5848ba0937f26fc1fc482d905a03f2415c82b07f5202e06e880b080200a45d7881b01e92aae5818aaa9707102c1b88b82928b2c6c539847d12892ece4fa8a8900c20242553caa7111d2c160608b0493e72b0c49c8734946b0d4c51a4a53949a1cc4399899b14a528160a28a04915b09a44564811880220444f948ad840a22b2517c16d145d2e9e0b68ba6976323644f84baf805220ca461c8c30bf229944c085d3089a17ea5d6c9b9056925ce4b98402928b25141fd4b8f832a2e3a5bdcb7b08052db65b684029757102c4e5848713812ea61ee840a9493065c52449f793ee0ffa545c19b15152e9e12f81e6948300c45204ba591d20ca44be4a479312291c4454ba3806602425d0c39512e12e7e4e78813139922be1fc8067115d2ca61ca8b28939327242054b9d94e60f0a5c0cb8108152e6e110844904392e664748147153e0fe2408c47113a127e64fc83fe917b22f440888b4972f112c4f44885879200c42004ad995b222144ea4971879225c2418c831042d2e564cd871097271cdc5614afd826e04e457e81cb03a2223a5c8c40315f6) (ReplayFast.packedGroup 6 0x292e20589c313822c5c1308a2b149927262058a2b1391272e2058a2b1395274e20583e113a6292c1858373144d28ae5158406906b25ec1e483cb110a20d250cc4010da6267c5188a189457102423f895e920b24145bf4ac1958228ac4d189ad11512ca640288010ee22d5c588487983fa07dc43c840492bf07544af48798812100419d887896932adc51f4a45828625ec4428a44950f067c0748a8696cb2d945a4491581022c02520c143080200c411d8a411066245450348358802276448780bf106620d4092492f925e0ffa441c88307fe2634594840891e323c45754b95972a2d225bfcb7f13392bae541872115d5207e0f881e7103e207404b49ad935a29e447d4aeb95d6217c5334a7b960629ec5db80c516f1279606289e4941b22cc4154a678e421c3c2028a67141a1ffc4bf4915922a206a575c70f15d62a0c387840514ce283442e895096972d6c5a5485190a2285a5a4c72112722d225a6cb4d1336283a4e9c963149529e63b88a78921b1c3c486872513a523ce46188f296972d2c5718a9511bd274e38789d2938b0774203499d94ce282c4508b10915722ac4ce89c496232c4456a8a2093a7274c4318b92921b1b8c4864a21934628845c149d38e1e101445289d317271b8c5c9840296cb2d3c5b28b3895fb255457e8b149137226c1ff47fb942a2dc43fd48fb8f1a23ea510c78b11f5268e3c989a2938b27145104b6796ce287a455c9c5143d2ce659c8716969f2d3c38b4a29942228a253bc8b314ed246648c888e95d307542024bb987f6179c5dc48f18e4224e45334bb994fe2ee2512c16d173d25a60b6824b04312e564528b9512d125de1cc897693e70bb41a883be92d325a44f94b1d92722d32403c8c5137d27b61fd810f007627b2526c7fd07fa201452684471675226e44d82e7100e232a456c2491159277e01d81c113bd21961fe825f14992df65be84028fff1c943ff8890900f0c2c4634a9d953a241430f88070ffe219458e8a2511e124364868714972722945c98a7d15d222aa486c90d13212e0e4d688a891f71e4c47d4acf87f20204567485d8e4a21744484a298dc6100c50c8b6512012b5656a8a28941f1cac39d4a218e522882506c7290e7523d647a8a0c91e723cc50749a38f62268a4d6c7b113592cb61308b2c915b0974456485790ae2e0a54eca9d164524ce4998a1e93231004368899096430d54590495f92be1012456c1491159264636b899096eb2dd4540494f872e253a441c1dd080d219e17383d116412c8e371840316be2c8a4f3c90f13ce223a4afc1dd03c228fa497c98d08122ca40ee840696632cc4497490d8db21ba44864807900e2014460485d90ba217c4af486590ca219c4af47ff8ffa1ffc4604b2b83be2caa591c90516ca2baa3fdc5ef0ff52506181840a964b0d245924a01969e280254ecb5f15392bae36b8aea96972d2c4a04aeb95d62c8a50dc99f14352cde4c683de905b02fc416499787f60be44cb48ef87fa18d449f88ee953b241454e8b3695b724fc56d4ae3927e24224cdc99b0e421c924bbc2eb077d279e087803b13cd238636b88e093ff101c52f8a969233037c11d891892bf257c4ff8401133e100a460c8c112ee2b8a4cac30b06120c544ca840116122c942044995880e0c141fe899504be220c202840907c20e5418a830b06122c5c5b782ab157e0fe41b8833900ce269c57d820715120fec4a488c7136623240648a4c96df10241ca8995062a0c4418989b9060a0c2c1848b1703be07e45b78a9f1132261c0168aa5015a203c2af8a09144625ec1e5891f1231261e441870f060a0c0c30f854b130e299457988f51776197c5658a1108120e5418a831306222c5c184830b132a2dbc54f894f0da62404499889903f20ff40ef825f080a1c844dc893f0c6a1e4c529898714ca2bcc47a8bbb15962844369890112661d041fe825f08120e543b8893f0c6a1e4c4d38afb040e0fec4c288c711a2287420186e5172e282c4cf8b0b0f622414394873911422b545168ac30e6a1c9438a8a85121218f44d8862694a7157c51180cb149a294c1fe825f118e23444694a538bce17bc3fd86270c7a242436b8aeb14a625e4466897b110a26245238143123e2ac440589ee94a71b4c36b874107fa097c3b884030dca2a1410186e914021c540ee8a530e521c943d88a1d14662d42469c4030406092c46980ff12e5288e441870f060a0c0c30f854b130e299457988f51776197c5658a1108120e5418a831306222c5c184830b132a2dbc54f894f0da6240449984050e820ff449f86350f260fec50a88c70c4e100c372863d133e2c2c48481dd120a2a143d8877b144526c647f89b10ba52dbe1fe81df04be0e541fc8067134e081c1fd88c711a22ebc2018b6f174e1fe4453884b15ea2dea4cac883132a0c2455f840906ea10141f08339080a2a2420381dd06fe23924cac31506160c244ca8b09164a102250ac5e5142926564ca83f9060a101c20081f910420c5418889b907fa0c2c1848b1708120e545468963118e25e459083fb1542221453980cb028e0dbc1f08aa5116a23dc04e897c951b10242038403151a25ec200818107f226341ca81f907fa2a844428b2707c2212441d88f7174a229c5634a8d87f210042018a8d080e26342048395077e0f0c437888d175a220415b88e308120e540fc81430062)))) (q (q (ReplayFast.packedGroup 6 0x2d8c5ab890491ab23542034a71880e0ffc53e897b07960f244428989080229c40fc8a44946f101c1ff8a7d146e0f2420089ef0302291251bc833080e208c4da840515520ffc4388ba91756265458b825f16ba29f451b89f305da10045c788bf077e27bc436890f070226f251bc833136a101441183ff15522eac4938339146e21c45d4824b019629f44ea89df1066208c554887117522eac4008b8b14fa25ac584816f128a2cb24efc40102da277a487c8330802092c06583ff121e250c4ee892d108629a44d549df9066101c12580cb13be2cb24dac1d5080d211620381d703b221144da48279066101c4388a3f10462aa44138afb10022e2c53e8209158e0b9c5d78971080227bc5be890f12722be2448c40710e228fc5c5880116122aa44118890959f101c56783f903be2a2c109821113692a2e41983f9159e090c5178a8b11aa101a5c8c407106628bc46a4acf94fa2ec45678408908b225c4194acf880e20cc1fc898d147e208c12f8b171716200457d8acf12e22b1a567c40710662b3c447816507f208244228833080e208c5ae8acf07f20b9c5d788c7080207e44878b9112722e72422c3fb0082092c0658845037524ce499881e912310241e48878903f2ec4500881f1122282c5a688a11621216e42d885914b6231a419c3ff07fa2d74204498f828a263a455ca01115526a64e284010306050c01889a9106621f25aec9c516b924164e28904921b27144864a5b938a296a59bc9c5166d24c64e28930917f271445f4add938a2b7257dc9c515f52dde4e28b76939727144e54937938a24da4e9c9c513a527264e289c8945727145154ac1938a2b025a4c9c516912dfe4e28b7e965327145944a37938a28da588c9c5162126564e28994919b271446649bb938a26ea427c9c5109d2ebe4e28bae973327145cc4b81938a2e025d5c9c517552ea64e28ba8971327145c44b8f938a2e3a5b9c9c516e523964e288e4935f27144d74ae5938a2b925a3c9c5168d29d64e28a74924727144914a3f938a28fa4d0c9c51341246e4e2891a924f2714493491d938a24725c5c9c5171521c64e288709473271451c4823938a208a554c9c5155124864e28920938327144e04801938a20024a0c9c512812ce659f8b39169e1c3c4a5493992f622144ec48ab915624e252cc61f07fa18d449f8a589437100c3728a1a96732ce45ca4a1b88021b4c50d482d905a223a5a6cb4d163a1012534c03114d2279a522c3c9148920c6110883110a321444e74b4b87f6179c53f8b4a96430bb4590487388020cec1b0887311b62042569cad313fd2916018897b148a22744ec4a7d881229f440288030ffa2ec45d084010da6220c018861f156a01740a1840703f224542af8b7114ca0fe44bb8aaf03ba101a557c82315522d743bd83fd0c6a2bcc3a08aaf14322d741fe813900ca208c5d88aa9155e215c4118bb115522abc5ae8b1710022e2c526896310cd215e51f8857138622dc47488951136278c1fd4a1988061b944cf81d514321c3c4af8b17105e29344328aa30ee20fec2f28a1511662ccc1738a610ba6242c5ad8b0b153a24245b38a83141622445a688a110922c444528b450e4a21d414989bf0e4123a640287fd149a21944748a0c92ef26e41558a129743101c1e481dd104627cc5d0834f124e257a5d0c3c9104627cc5d88aa9174225dc1fd8ab714952d765d888231552272a482c9851182241240fca01115524365d88927147d24ce56d8a8296c702fc5b14b658dc62a0c3908b6508052e563928b9492731c44202893912652b6e1fe863515b529665308908976310140ea840695bb0b9c45f48cb962e232a599c3cb166603bc4ad8add1761242632f8908928b0efc4a283c495bf050c05f810b15be2c6c52c4ad3828602f45694b65967e2d9448649ef83f2101a59ec143021e2cf24c9c7fd132528de42c885b146e102a474c32911d121e60fc8878926f0ffc49b840a904f09644134965833e25925dac5e7125e2ed2445c5e7125e187c4614b37966e102a57dcafb08152dde5bb840a94b329642054a2b9456102a5a4cb490815226e44d840a917f22fc2054b25964a102a4cac99508152336466840a937726ec205484f909e102a5d7cbaf08152e665cc840a97432e842054b899712102a5c7cb8f08152dce5b9840a935f26bc2054b47968e102a498c93108152ade55b840a94eb29d420549239246102a4d0c9a10815246e48d840a94b70e7c20549c386e6102a5c5c30b081528e61b8840a90470e54205492187c6102a400c30908152cee42a885b131a2e02474c8e906562cec1fd486790ce0fea5becb7d0ffa20044904b3787c20e5459b495d88020f34148892895fb2bf42004927924e102a49bc309126d21f6205830507fa0c0c0a18b17080221f411d81f90062236458989d912ba208c4b78a3911262e2a51cc40b06062c5c18283fd161e02f420481df0406050c1858927147222644e18a5b1116297c13089ef127606b440f4afb962e0c1457d496581ca021c4f74a87810e2a1a4c9ca430286037c4c9814301be25945ae4b6b83ee021c012814300be2dac52b49198286037c2008919017e23b248cc401176624624e4c40b072a2722408c811174529161e58a4490931dec5604a598812291445f4b7796ee296455b4ab1880207e44458ab1004e21225d1cba313a1) (q (ReplayFast.packedGroup 6 0xf245368b850676248c46d8929006623ac1ff8bb112e2101c2048aa911b6100419d8b7712ba26845a38ad891d7294411688ea945710241ff8bb11456247459b492787fe2ec4204892716912946203840912e22ec455483ff1066208c12f82450196294406f8ae1028624ac568884702de22b4434823b171227542008931069229d45818993117a0b841788b98960725c4204840717622c0c547805d10e620fc52f48ad9762102441984071552208c12f82450196211c49580df15c2050c4568b2b170e2a1c012823912aa27ec13382250446209407a80fd01822dca554c40915522ec2412c833021a290c4128065156602c45014b4387fe25c45a1893108112d0e419840712e20ffc5a183d105ce097c567840508122aa441189cb148208dc11a8231152e26e4443893711d2274c48c8ad314ee2bba520ca4112e20ffc203840907a22b3c20289d31002257a520c83312e20ffc203840910462b3c2028aa913962d0c173825f03be07e4520805d11d225dc4654b439066101c12f8acf080a0fe41038b43157a099c11b8a3f12e20ffc4988408947f10241ff898d147e272458b840710660fe40fc8081028600c4580823b03122ecc4ec8afd102620b45644acf83aa101a49fc93f10652706441861e94932a6c371497188062a6e54d84091552208c1ff8971149226344e04971880e25c4567840103f22c4a524c40710022e2c2048a4907f60b9c4118971032a0f244988b09078e29cc5124a9b95361012512c407144a2b3a4b8c40714920fec2048823159e0ffc4b88939126226bc5124939880e29241fd840910460ffc4b882e7159e10040fc81c112722be456e8b1e944b080c5124acf90661d042038771081229242f283fb07fe197c567832b10460b9c4b8877b1462250430f88c311e6213c5d88a7d16ba2aa44388a3f16ae2bcc12f8ba9162e2e2c4008995159628444638baf131e1b945a0882708021b4c585855f03f2267c3fd8adb1506207c387805f106a2be41e18203070222244de8aa6909f20cc203884f080210244118a3115361014554887104be2ea45db80c510d6050c44b803115c2297c1bf893a976f101c4278bb71766223a427c407109e0754202484f9066101c204882314622edc438884f04be29ec5c6823315592ede419816d04be101c1018407146229241fd840910460ffc4b88bb7160a2a444198407048629241fd840910460ffc4b88931139a23141e4898d146225041738acf065622cc064894d077224444c18925080a2aa443c4a9195222e3449a892511221012582c833080e29241fd840910460ffc4b88bb71462250409c805d05ce2b3c195840103f22c144438a05171a2a8c0908a91018225bc0648a5f12b220ec4f849119066101c09c805d05ce0cac0438887140a24445ac8404976f101c419840907fe208c02e824314920fec4b882e7159e0cac119822f046e2a445db88b3019220ac46b89cd108a10044cb8b611066101c117823704662edc54888b3019229241fd840910460ffc4b882e7159e0cac46b82431056273442288c5129a0edc060895915522ba25b0cb61128e284a4acc407080207e452483fb0812208c4b8895911b229724cbc1f3080d2116204884507fe2b3c52483fb06560b9c462894d076e1024411899705fe262c50380c11012248c4cc8404908b2a3c20383ff081228c4411884f080a21145678a4907f60cac0eb8a5f12ca24424c1c3ff1462211452483fb159e0cac4b289989463101c4198a4907f6102441183ff12e20b9c101816d04be2ec45548a3113060f2449880c115f2253c4a9898d12be2b945568b1704662c3c418494f8812208c52483fb07fe0b9c51883c9129e27cc4c6890c9463101c204882307fe2ec455489cb0e42197c52485e51106187c4618af315962a6c387895f162e2e2c518883304be1cc458c898503c625544f24a319462101c41983ff08121004499895f162e076c5d881f9131a28f454d81df10462aa44e5825f02da080c5678a4907f6090c119822f15ce28bc57f8a93156226a40138975111e251c5528127105128c651889c5167528c63a086d3146224043bd83ff14920fec173840910461dc453e88c716ae286c5bf4933880e1d044418a9b0e1e1b4c2008a310cbe29242f2861f1186102441183ff17622aa44e58af3159624044cf877b159e1dc41fd80811372254c2af8933138a226a499ca7d0ff61b945ab893295cf090c5738b9092a7101c0438243171a2e424b2c407004a2594155895292cb101c4b28b6b100d25064a0892117552ab62038aad08120f244118aa9067629241fd8a3f12e221ec53689a510f221dc5844933961624ca524c40710660ffc524892f111629f417380cb0496080c0ef896d04be05b42048a7114aa25a45ae8b8f15ba282442880ff026e21044b3488b880e20cc5248b2a925f101c419892f14922caa497c4091066101c497861f1116179c1ff8ac70abe1fec55c824b019629f45da89b5080a24fc5548b5d1046097c31a8a611216284451b81df12d229c452c833b155627b401d80e1141129662038741136a24bc1ff877102da080c5ae87fb04961dec53e870f0c3e1004369899f0302240452c88cd0dca2e7c5858b570cbe24ca52cc4070e821b4c20089b5125e0ffc3b8872116ba1fec3bd8a7d0e1e29240a18a5911c2235406d80bd167a) (ReplayFast.packedGroup 5 0x2d5a596cb2d120a29440ad870e94a329444668b551761241653e877b14a21d044824b2d94fa2cb2598c143119a208c5548b3093fb208c4fe498d931a21544298b211246236c53982af07fd29ce53988bf12f6223c51d8acc911f290c44788cf14de20ca467c65f07f2157c4678b4313822d2a467c8cf15060a544b84a8395062d0c5ad4a8395060aec15c8a0116ba23ba500ca01115627dc5058a49167d282e5058b17169e26ac5a68b8d11422b043a08a9b16c926ae51d89ab07fd233e1ff88cf12e1223e53e888e931b26345c04af395e6242e4858a6314c12c365868b8494c7293c4668a62970b0fec527ca4f170a216c46d898d170123e647c8a4f170a216c46d898d170123e61fd8b0d11f22a5c5928981135e2c6c532892311fe208c554895a91ff23fc4668b3c91ff249c5558a7502de29b247cc54b11f22d0c47f48f994c2242c47c8931168627045dc48f991f22d7c43883fb14d62d745ba4a6b8abe29fc2f3872115e6100436989c515061dc44608a01115629ac52488f094d7282c4508a6b14a21dec5944a6b958229ac59c8b431262220a59ccbb10e82292459c487190e228d45d588e517022e2c40088931642248c52a8a5107fe26ec2044a5594e6295445f840107f625ec4428a2b16a623344c44b5396a6291c41e88391235291e4668a47080d2d4e5a984069757208c5d5485b94a2216c4b84b2194a225c42048b2107fd293e528882307fe293c4b849c5919a29444b889c515bd2c96528840912e2271459248bf94a225c445f8408958329443bd8ac095e72bcc5148931138224fc47a4a6192622982485caf3121527ee4118143155227ea555c82314fa2aa45554885910a10225c0c8231701239620488e5176126be52883ff135e1022460ca7d118129d653a8bb0948729f452148db86aa25c2491c2ed07fd2e1617383fe94db28ec10c4b0d819620ca4c0c3c90811299617583fe95e72bcc5328b43130129964e08a6495e72d74579493196ba18d25a1c8cd0ba52d761ff8b5d08112336528840907fe23344b84a7d94a229f41ff4a5194a20fec5a1840112e20ffc498840894532a6c5144a6193822982541ca49150523be4e088ee91f324fc47c490b927e242a5afca4916bd2c2e5248b0a9107220c58688329477097c4194b8195522e041ff4bab95522eaa51ac409176228d44b84a0b8e82282a450c7411141271e0ef840697172e2c1ff487190e22ec254bcbb106761022411c823081129561e88970900320041ff4a2b83f2101a5c6c39112e12d0e5288b4307f5294652882330812101c4b88bb114a2084c1088b8d145629540ef8b75152e271c51d83f90802))) (q (ReplayFast.packedGroup 2 0x2a5e54b890b92162e145278a6311f2293c2f348f991f22bcc53f8b8495e72bcc58684010da628ac01889c516161dc4460898d12162e145868af308021dc43698b0b138a00c444c8a3514722ec251aca3508120ce45d84a35946a27f41a9897093fb27f447289fb0e4205bc4e3891f1662043c5218b2d14fa) (q (ReplayFast.packedGroup 1 0x2c365868aab170a26044854b85970a2a5c58d8b24952f2a5c0a18823119a2aa44f04aab952e2aac4854b0d961a26bc4854b0d961a29b2592cb251215) (ReplayFast.packedGroup 0 0x161a05bc4938a751215249e49389231649249e4938a651649)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084004000000000000000000000000000090008800000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084004000000000000000000000000000090008800000420200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084004000000000000000000000000000090008800000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 83, 87, 100, 103, 218, 230, 235, 250] 0x400084004000000000000000000000000000090008800000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
