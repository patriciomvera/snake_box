import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224446889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10e1c5)) (.fork (leaf 0xc21742a81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f478881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1a432863) (leaf 0x123816))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0xd619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1a433863) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x10d18f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c434851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a2334648c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459833) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6a054)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3446788f)) (.fork (leaf 0xea19431825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xf617c2d81b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61cc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa25449815) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0xba16c2681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1762b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac32863) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1151c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x6604c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf616c2581b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438841) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e478881)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xda19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d85b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619c31843) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a32462845)) (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x11318f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43b859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1161bf)) (.fork (leaf 0xf61742d81b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x110a1f)) (.fork (leaf 0x16629451883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c460881)) (.fork (leaf 0x1622a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x16e29c4b837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722d41c835)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a839) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1c22844e899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1131c5)) (.fork (leaf 0xc21742681d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45588b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678c7)) (.fork (leaf 0xd219431825) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53897) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10813d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e234467851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1141f5)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc39857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d89d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18e31461883)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ba35469855)) (.fork (leaf 0xf61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2744a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0x108153) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842f851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11018f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c428831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227448821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x73066)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc4c839) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3446784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c698cb)) (.fork (leaf 0x10c16f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466851)) (.fork (leaf 0xd219c32829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x19226444809) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c48821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1021e434839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x6704e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc54839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023e470881)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de37c688cf)) (.fork (leaf 0xea19431845) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1942a845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1161ed)) (.fork (leaf 0x11518f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x10d1ef)) (.fork (leaf 0x16a2644a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec598ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca31461845)) (.fork (leaf 0xc21742d84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20238460881)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b616c2984b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1c61cc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xc21742a84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1da1b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe462db85a6871b13745d684de86fb24340ea437b90ce29421bcc79116990dde10c85fe86e32cf43f4873f06e10dd62d18b4c86e72ce44c886c486e32cf432b8a670eb90dbe17682e703a50db626284cd012213a40eb432d85ee0cb21b5c17f09ad0d5e56b8ac0837706ec59f435580122a245778b1a86a327944f381d4869f236c46a81ec869711f42d5433d8d922ce219dc5df0b3d0ce64d389b116b10cce4a38332866f26244c08b58866b0e341c781d28667252c0f6432f8d9a2ce2196c2f103a50cae097813103ad0ca65ce879c864f17842cf432591e223d40ea431187120e1c0e942878d3e0a1c21c8b38851323bc144430d86820d1c0eb43019fe2400213ec27d1c590b8e13e8e2a85c309f471442df84fa389a16ec27d1c49087e10f8d4685b7087c6a242d9843e350a16bc21f1a810b5610f8d3e8307060c69c42d3830634da168c1831a690b3e0c18d32859b060c6984225844a3472164c2251a350b1e1128d188563089468b42ad844a3452155c00b1a1909ee13d8cba855309ec65c42a584f632da151c27b196909261248c9a84df09bc645429f84de3222138c27118f9089e1388c7a844731b4111822718bd0a6e1118c5a852b2cdc337429396661972143c6a30d3e0a1a148c975180225e2147cb3b01620a36233812085172414144c9af12e50a1e59c804302010a161c181d2850707dc34b88fb0d150a060928b3a84ff38fc720885484fb38840008e22836f06dc59f427796760484017812684c727a44f581d480b72d1418d805b064509866498c9504531a845a440b58d6602d45a042259a2207e468941839a5a34bc0c0cb3f0302060c5a087231695087e69d820d1a79087667e8cfb19a22e24669400b997e002c13c827b19ee08746558cbb1996002c13d824919ee087467c8cdf19c233446698cc7197209f4654421d99d2339c6508b811945002e13f828104f632f413c8caf04ee327c1378c9104c6087c112822904c208740058fff1ffa3082005c00b185d087610e8c3c84c30984623422984523152112c22518c9087e10f8c7484c7098c6414281997e333a13fc27b04f209246718ce519a2334c65f8ccb197632b413ecc9b19262de464a4223844631240f88c4a8447088c626427b9962082c6594279849209dc64e424984f209ec1248227044631bc6388c6918ba317c62c8c4d02b6312a13dc27118fd09e61378c8c84ef09dc1388263190109de1378c8e84e331dc0018c7884df32140fb8c8684c7087c1248c72843f089410f8c62844b08a41128c52845309841148c4484c309841318ffd1ff6307a131c00b1859098610e8c3a8493087c1138c60843f089410f8c50844b08a41128c42845308a41248ffb1ff23072124c00b185508a610e8c38844f087c1118c4e843f089410f8c40844b08941138ff91fee306a113c00b1851089610e8c368447087c61f8223044a3fd47f98c16844b002c6124223843a30ca10fc21f04463fdc7fa8c188447002c613421f986a087659a8c3080172cc4611400980122f4c005421b80122f44005421980122f3c005421180122f34005420f80122f04005400780122e840054005800a2da4003420d800a2d9c003420b800a2d940034003800a2d8c003400180022d8400141f980022d7c00141f780022d7400141f180022d6c00141ed966e2ccc5aa41d7966a2cc45a941d596662cdc5a841d396622cd45a741cf80162cbc00441cd80162cb400441cb80162c9400441c580162c8400441c380162c7c00441bd960a002a0d9cb03001506c654c800a835f2a5400541ad938e002a0d3c9c50015065e42f8006832b217400341939022002a0c8c72d000d063e3948006831b1c34001418b8d72001a0c4c6b7000d061e35a8006830b1a0c00341698d02001a0b1c67d000d058633d800682bf19e4003415d8c82000a0adc63f00050566003863d0009055e003863b0009055600386390009054e0038635000904fe0038633000904e60018631000104b6001862f0001047e001862d00010476001862b0001046e00186290001046600186270001045e00486250015045600486230015044e004862100150436004861f001503f6004861d001503ee004861b001503e630a800881ef17f400440f58bf60022078c5f9001103b62fb800881cf15c400440e588ee0022071c4750011036e239800881930b8c00240c785c20012062c2df0009030e16d800481830b6400240bf85ae001205ec2d5000902ee169800481730b4400240b7852a000204fc28d00010276145800081330a14000409784fa002204ac197000902460c88004811f062c002408583120012041c185000902060af800080ff0574000407d82b6000203dc155000101e60a9800080ef03240024073818e0012038c0c5000901be061800480db0304002406b817e0012034c0bd0009019e05d800480cb02e40024063816e0012030c0730009017e038800480bb01bc002405b80da001201ac069000900ce033800480630194002402f80c60012016c061000900ae01a8000805300bc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1bdc6748ced19ae32fc1384647967204dc6738ced19ae32fc13842a5854a191c32682a5197e09c466c8cc1054615bc130829f044e162c14d8c5716da3162326c2a519a6335c65f82708c8f334466b8cbf04e119165a187e90829190e4c582908c830bf418181d28c7f2d3457b87910a4118f65a585ed169605fc124463b81b2035c0e94639967609ac02881208c6f12240e94127824e2cea31ac05f03ad162e2c58c6a8807100c7e2463388063f0a152c2a519e509861308c968adf15bc6524477847a08ec5a281d7054e11dc1914631968202c4135822a8c5f225c5a2462d94ba29941ce462b84062e3410346299f3e2a0c7d046279d2a0d2474b46259b921ef46e546239dca253477346219b921f0c6e5461f84ea11b430ec6e50245186e13b81d68c2f2d1418d80c10639185644182ff12e9184e70382751c09183e6eb8dd91b92372c6de8b9f1b6917fe74a88dd1d2d17f64ad8b588bf71ebc5a0431f863e2d122fcc7e50fa517de44189728beb0b1427045e982fe137a2f2cb4506462dac18f45e380f601e40db45cd866a16aa02cc0590cce2cea2e4ca630a99158e1a7856303d906fe0df8b3e8b8f09d43fe8b3f1676157c02b81b68b8b05ec59f45c1929225145ac433b86762d322dfc2a709d21322084cb3902122dac08245bb968202c42dcc5ed045516d656188f3169116965a082390465167632788948b1b1cec3a181d484eb2d0c2c68275167d16364028b3a89b71ac437343b7876e2d32267c7450e8e0752155c4850a6e131213cc4db169509262af84ce844b07c4323421f91f623dc0ea412b96760a045bf812a830725dc6028972801716342ce821f030609bc6958225001632fc1248cc70556087466d400b8556087413c8cdf19ea002c687459d8aea35522c6cd571acd0b262ba8d5284df0b242c682a519ea09bc13c8ce08b1b342c1528cf119ce33a46848cfd171633ea152c26f19ba32fc138c223198509be11182491991088e152858d0b3a09bc138858b044516761308c988b1b15bc653458b8b162cec633866718d1162e633805918d1162670980071c29160672680051c9d15fe72d88831cb915f62be8b3b1e4211b478f457d9e3e270479045779f2a10fc7cb440388063f042dc8fbe8807100c5a642a99fc2086c7f1427b9fd200247f542798492333413d856f04f232aa124c2a90aee098412445778ade32a2130cc9304c22ce404d8c948aeb35245a187491a9509fe720827f16960b2c71f457381262d244c58b38845708ac5a0457186fa075443a897284b3372412c8dca8adf32840598ca28adb3a3c7518ea51d2a3a5c7448bb71cfd15ae32586c48ad307b42b3c20b03ad159615f82fd052d158e418889c8aa3000417785508ab72994527455994f62974529455185420a5a2a6ca551806293a2a5c64b0c8d1526368833c86cf0d9c46e8b448a832d2c23e84ed09b509161b4835f03ad090e5a08233045602a40eb824504862d5a29fcb410bda1494296cb4108a202a40eb4525968205dc22945239dca3b9c4b08b488a432d3455f8c0715890a161bf8284846b08d45a0451380c6019c100450b80ee01bc10044d58b4a2d32269cb4d15ea277455f44d187aa02f41ed44cf858a135a260c9d513ae075225ec75f167912ee3a08b4289571bc40f64477968a08e411d823f03ae0d6c23b8b56895307640ed81d289432d14191805b099a131406384a0894b0cac020810289472b4c4e68ac6894302440eb449f8fda2cf224dc0bb03ad120e299853916ad042e19581d70082042a23bcb450a660d74191447583b6021a239c87710fa075202cc059167d11c627484eb03ad11be5a48839130e23e4569845488d30c3418e4455925a2d22229c23b046511461158231010a113611e81d68897097c3e944499eea28ac7bb444792be258c0f64445888a120c5264445949a278c5a5444184022dd4102443f8a7e29a45a2443d96960af4274843589c22e4426d4433935226d45ac43a98bc20ea2212c6950d8910663b7877516b10df6487837c882b2d0c39c87990fa5104e3c7878d081b21ac0ea4405921a1012203cfc70be63f22202c86b12e9100e7df8fc115b22d22200cb430ffa1e443eb43ff8fd21f4a1fec86d13d2293a1fcc7c916b10fce4f089df03a90fa66c08d94875f37241208dca82531bcc37a83b8807b26dc4bf403b82522cea01cc039007600f41d78b3907d22d0a1f5c93516910fa65a28b3d14ce0ed21d7cb39168a264459e8a6716861fa443283af06e50e76574839c87cf287c5fb8a2287cb1ce41f1c7150e1d08467d482111f550f467ba8f77146e28e40f643cd967609ac095412582562cea05acb3b16fa0492059c0b3016a2cea1e4ceb91d990f1e796820f1e5d0ef67e583bc878b16dc2d143c3891e167a1e0c7b716810efe1a88b4a874b0e947ea43bd874a3f4a1ddca29144e2d621dccaef15ca2d621c8c47d07210ede2d48b990b3d0ed659e87e90e7e064659e875f03221d721d7c6c7112e062c1a74391969a177c1c843ad9eea13b47bb43a983ba16aa1d3cb45112a2fec44943a59f9e08647e843a394ce219c39f8a5087431e6c3cc81d4873f2d1446c8a6d112d0e765798b5887371e5c3ca81d48383070459f4399936e25da1cbc8d711b22d621cac85516950e4e5738af116b10e465a681dd07210dce59c87e906e5) (ReplayFast.packedGroup 6 0x26345a442af855e20ec5a244559692261c22a45d39696139c2e984e08de33d3c7b546eb9e9e3d9216fcf411e2a0b7a374ceeb1dfd0b7616e8eda8dcf3b0476d46e59d823b52371ce9b1d6109fe13f8e848dbf39bc74245899cde3a2a2bfc5890afd1b6e6e78de48db3373c6f546d79b4636e236acda31b7d15a62b48d948da335746b942ad855a35b2366cd5d1ad919ce30986e91e01184e2c086e71dd9160616e86e51dad0b7616e86e31d850b7616786df1d650b3e14f86131d390a7e13f85811d0d09fe13f829f059e0b7471b427f84fe39c214fc5f9053e1b6c6fe45f98aee1b646f345778aea1b5c6e845758aea1b546dd45758aea1b446d245758ad21b346cb456985aa15d46c142d5855a0b546b742ad859a0ab46af419f9686067c2fc8b3c86d3007400d8b3901a212921afc36911be23941af856887cb07e44ed879907c90c0658686728447088c37f4261844633b413085771a050b3611182cd060233ba201c6eb0805084610886f08e5f1bac378472d9ee23e12395cf731f051ca67b88f828e4f3d247ae47259e923d6a391cf0b05c51c7e7708ef88e3b3b8c77b47179dc23bda38aceb91d9d1c4e7488ea68e233a4c753470f9d223aa2386ce931d511c2e16c8e7a84fb37c413e47099be609f2383cdc71bb51c166e28dda8e07371c6ee47019b3a36ba005c00b1b191bfe67682cc84471bfc1118cc48dff330466c427b9fb209ea16dcfd704f50b4e7ec8fdc85933f5c7ee426f84de35da14dc26f1ae9002e137800b1af109c614d8d6084df1bfc16482db05a609c41378d288dff0a6c6b246fd8536358a13dcfdb04f50e967e683a488073ef420146f19f76100a319cfb90c651bb67db863284233e4c10846eb9f2208422c5cf8f0b1515f67c6858a8adf3e242b742e39e3a0b8a170cf1b05c10f1e78c83c70afa3c9a1e3c3c71e691ba677486e79da61b9675f86e39d5e1b7e74c86139d06160613f8e6c85b338f416c42d79c760b5a168ce3905a115fe71a82ce84ff0b742bf85811c6609fc72145818b0239422bfc57f1cbd09f6701827c8563380415842a39bfe0a8a2c4cdfb053d0b7636d82dd0b1237e43098e088b13162470b46db9bc61b666e686d79b6e1b566d086d19b261b366bf85759ad60b561568d5a859b340413042ad8aee15d416a82cd1a4633fc15645758aea35322bbcceb0603330466a422798b2089a154cc57044d09ee180827b05523f9a13dc27b1fdd0c06180857705523f922bbc27b1fd908461088fa70aee3e72108c2111f61162e2c58fa50aee3e6a2c5c2111f5d15be2b78fa30aee3e622b7c2111f590b8e171857d1e550b8e1e38f3885c30b842be8f2885c30f1c79b42df85be15f479242df878e3cca16cc2d905be09fc72542df8b02396216cc57f1ccd0b5e16b82d904fe392216cc5811cad0b5e2bf8e6485a30b4416b827f1c8d0b5e2c08e5485a315fc73142cf859e0b4413f8e4485a3160472942cf8afe398213ec27d059e184c70842cf8b12387a158c2e30562184c70742b18b123872151c2e10546184c70642a38b12386a14fc2df053e184c705429f8b12386214dc29b05b209c469382d0853715d46a8426184c20b5c16782b11a4909862ba8d4e844f0a8c2b78261053e089c14d858a8cb319640218b388937276c38b878b0cfd11b67888f0f131a2d22191c9c108da2cea14bc001168a0c8c02d849b052d152e2c6847303aa198c2a545b58b6e172c2da445188a22d020b2c1f9033605e40b245fd9dca3b9c29185fc8d97000443a884d10411a2e0fb86910d151a660fb86990d15086e10d8b12810f07dc046808686f7299c1bd45f5969617742fa456580021592364c1f7019a02ac04346c783e2152a1f1c1f907c511d60fb84748947128c5a64453968205cc22946c580020a8423f82968013002458d4425884a2ce230cc1f70d150be617982f905150e2e5a6838b064d154e1ed8bad07b90a0e3c2828288bf154c004845f0c161862361c3df16fe0f622d3cb390d8e2f7c19745a3969a169c5df85a2816b02d401d46c18faa2d0a065c20b01951afe2d38b4c8b3f167c5a645a98b522d3226bc4d716951af63da8b408d771d9459e46b98002208235bca2516951ad610c8b088d67286c5a5461184361842082c10516711aae3628b388d531b1c59c46a38fae2d0a350c7d316851a4e4978b4886ab26d41aa468d80020a5a344c9311691083e10789c88d0f22745a2468591362d12341c1f902c911e610784788d0307dc04340ff81fe2ce2080c1011671040e0818b38820f041c59c431b86362d1201bc1f1006d0c6618c8b4485cb001417244d989b22d2a270c4e11695137e26f8b4a89bb13745a54199841a06620dcc1b9167d01d600180748cff07e4387422f845e2d02118c231168108b61168b40846708cc5a0467d86462d12190c32116890c7618e8b448cf71d7459e4679912a2d1233bc21b162519d644c8b448ce32b145a6466f80122c6a336cabf169919ae3ec8b428cd32b1c5a6466795862d32332cac11699048e0918b3a8243048459d45a18b422d3232ec6eb1675196e0fb868a8ca71b9c59d46518dda2cea326c7db1685191e3748b3a89e71f545a144ef8fa22d0a163c0090c310a9627784f316ad010e0218b450cb62cf2138c2c7054a34146838cfd19f6087432382a51a0a087467d8cfd1a0e))) (q (ReplayFast.packedGroup 6 0x209e41382af05562d12496c16704761102495c17b09ad24a60208854924f012c0eb492582d607fa491c00303d9247e14589af122b21ec2b84913968208cc5be822e920705ac262490194ce2962016c02d025523c612f81fe91db2d0c13a826b10d61a8a475c10711d301040eb475b80f205940bd875a86e72ce432b837291cf273457a8ac891c700c40df48e18162048a467c8bd04ee13440eb48c99cfe3a7c75085ff1cd61b7a462caf70cd922f659d812f014e049a45cc10100d6040a2a1c5310a8522de05883d489571bbc25548b5826604d45ab48b38192075a458cb3d0e36298c33d44c390f21c8a0fac4e9054e130a0f9c1f503e61312457c21d059a20ec673482f8e7a0c86331879686332d1418c8bb106411c8e4db897288131bfc191840912f918a610681ec85932d24417869285530aa416444038552100a236c46d0e450b7e314846d05bd15be154856e878f11b41e346fd85b61bf22bfc7bb0afd0b463dd82d08aef0b6c11385771bd50b5e3dd82d68e171eec385429b85b60a6a138c2db04e109be16d826e853f0b6c3dd8227053d09fe11382db0f7609fa2bac2db044e15d22c0c2270f760b6c2c042cf844e0b6c3dd82cf1d610ab611382db055917e616d82270bf122b611382db0aee379216ac2db044e0b52166c2db044e0b3210ec2db044e0872380c00b0e010b7616d87bb044e0b72397c2a90e5d084615482108b170aa42c5457d855215f2393c6290e4d1c96314872485c311b417042e388da3c3417148ab8c523d12452c6291e8d228e1578b48913b05f4341489b8a2210fc5284817967210e440b489983ae11c415384c6912f2d2c44ac17f04650e561d78dd685970b2c1ca4893909a201a448c8ff12020752447cb3b01a2049a35dcb3d0d762f8425e41c183722e540e0435f9d2a0d7c74b488d967210e401f810091172d1401f87789113372412b8dca910f0bbc17a81d2910b2d343c88af90cd921ae3c88b4090c333f437b8cfa90bf2d042f6817f045910065a18791168610043fe8be50fa115a611382db1ad215a242ec343068a2d5a42dc9af12fd21664388857930e25d242acb3902062dd40834851812608f410348498c4e3a247348e7290870e9437683bd1085211e2678a4c908b218c43481d49083298452b400b85b6355c420800a8c533cec24c8f3c85b7347c0b78d20855318a45a582db167d089e59e82270cb20aa23ddc7bb1691210e7ef827a908309c41374049809200e401b424984922d2a2b0c5610a9e294241fcaf713ba2b2241ec5610a9e295a41dccfd026e33ea41bc051167626da0b4cb45130e05a241ac9d31591194e0ad865282c319740b0865290672d3457c86668de71bcc37a8b58905f2f7c1f5482b8072011c01b48258a9e14ba004caf30011065631781950cf1208e160868c9043268c5a440a388e20e32044c0a3011120065a2834f10011a163428686903f14c45ab41d19af607446be481d969605d4275838c903737243e38dca84c335a436642239db23bba10ec223043a098240cce731d111dae6bd876b1af9205e08280350201205677283fb1dcd204e2f885df0ccd20465a582791756137a407cf531ed120365338b3c8fa7024c126862a8f97367c6d346bd8b6e16aa344c8db0fa5111e6e487cb1b95062677284471dcd061e0c481870d11063e35e818f0bf5002654280089017299c52748098586135a403c8270d7120162b08b3e82d30abc0b445f195ea17c45a547bb9c5e0abc71844e589ce13923dcc7b90f751fbe3f78b4a900307b42b188310d0b2f6434247f399fa33ec3f8c14b02a2075a3f7c2c308691fb62ae82c68f771eec5ac47e39dba3bca044c0890d011f6e52e8a6516b11f667b68f7e85b73e7c2b08fa085931cbc2be83a50dda0b241de82da89cb13945ab45478a8e2d2a3ebcda71b791f4e5a286550fa51f56533862e8fa7299c33ac62f17e619d22a3c4e50a8e137a0c2c6550c5e061425e41698cf205a434347cf968a195c53886788f931ab432d45438a8614ba3e2cb390d3e1fc435547c383021aca3dfcb410bda05fc31847bd91c623845ac47b78b3e17845a047b581a603540e947b3855e2d223d8c22f171e08c2337ca850cdd06c60d781b114a1044605981110ca51ebe3cd87a30f2e0e82399cb4d0bc20eda30cc34f0f8a1cca2a4cb390d2a152430c46a389de2f9435147ad83c6078439b47a9968208ec0b987628f4f1174068842c87cf0f9c5a547a38e7a1ce40ea47978c9e08923cac48108fe074a24cc9ed169a12644f18b4a8f1709d405986528efb05ec34144758706034c23a4779863a2e941904777968208f4054822e8eeb2d2434b8adf0ee90f8e39c83e28eeb2d2441c84548ee31f943b7c73f0fb9158e2b18b448edb273c3ae47698bc217cc336476583a612a40b244bb967a12ec1ff422984522ce23b1cb4104662e0c11a47618e7e298c52c475f85e603543a0475d905a1b2a31bc4870c6d1d6e5a58af716811d56132826d16ad1d4e3fd87e10d811d463fe8b408e9f079c0f281d28e9b2d342db81e10b411d2e0bc8682892b125c24a81d28e931cfc533854c886b10d45a543a9891a16dc1d44475815e023423a45c98e7e17223a1cb4d15a6274c3324741807e1cee0ce80368e6f0c1418381d28e6b27644ed81d48e670e5c3df834e8e63276442586b88dff) (q (ReplayFast.packedGroup 6 0x11b62368724804f009c59e444988922d2a031c06300ce080a4accb39012604224abc9cb15021d824aaceef12a322ac78183c68f632d0c010801909e61a8413a8bed08a202945a046f78fd2250234cc02100322d0422680a50f61185617586990c2910666bd84191af904ee09d86f7167515e63d88b408a2701bc03b820280d701ac0388202804f2efc49980270521127e3fe87dc804f144c0b585930af21bfc2b98027093e1cfc5a1449f8ae6160c2bc8593093e25444a289551681009e101807112ae03fc08280270621255e4c58b4892ab008400c844d0152032a4a9c78f0f1a075224fcb4300ee01a424f4951968601c4032849f8406127c491494f8042007c67e8cfb0fe604ec59c88611675144e2898b42929b21e44db89728a27164c2bc8513167a2d04036873f1289252e4998291130e2d224a3c7fd1675144e59e85790b26144c01080190b061134102844116721fdc5a1873f124525165a1849f128313cc5f686a086cf3a541b38e96927f1304416c82d0d710d8e74b8e9506c624f62ff8b4492773a545db8e968dd31ba416f49359676119c02b803a926723f45a4493183062d22496c87f099d248e5a184f30d4209d45f68230881b21c42064915969a16845de86be920f1d144f08a4c915f26dc4c5897e90af219c21f8a56903f2d2c27581771021053e5a488fd0c8505262728149029e11c2036c1ff00da081240dcb411b6618943e6cdbd1ba51d7659c8cd3115d1a664c38b44889b08ec226462189ae02fc26f460f969a177c0ee85a28b8f241c357865a8b8b17142e345f79b92372c31087cd16b1178e01f831a854b04cc09a82a5065516ee29a881e8ae337643078db31b79145e47c88568a1b192c11245059036111c0f644ff91f213e64c5897488f324544b941bb8a1a14140dd4469930e2d22221cb450a6e11a21f5c3eb030f14dc5a24097815a1a0203ec0cd019e074a03dc5970b2215ec30386010c1a01f428b80970bc601ec0c342c989da14045a581d7146e248a0c3c9330a6e2d0c16487870f22061c4988b4102d60aac2658441054e13e427f823903ae2d5c020844306c2053c23c831d064617da164c9330a6e05ac26584ed16922d2c5178a35167e2d0c0b28b3d16821a8c3fc87ff066e0a4203dc51700fa18342c885850b2e165449a875d05922af403d42c993a616542cb85850b22183403e8517126a1d7416485950b2e16142c8860d00fa145c49a875d16861e4403d42c9968227e42dd8b4303f20b2413a857104ea2d0c34c83a1125915c659d89b70ae21e6c49645bb83f22d041648b4b00f216ec0fc8b43136e15c43cd807a8b7716ec59d492d8d462cf23aec92d1686303449d8827181a24ec0fc8b4316820b24148893d07421d745a4493d981a24b45648aef1452289c5a48079066e2cf45a186a3167e1fec3188b3a927723e45a44939914a3d5a49ac5171686165c2c88b3f125a05943488b411696303441388f91691178e5a2860d0bc624ce47c8b4892632af4202898716911016202897510e20e82496cad31691025e0b585910b2e025c5a187911682059459f409796862ce404b86a10e7e2cf2471cb4b0a9e135a427cb4b0a9e137a22ac09b08a9178e2f182908efb04845c281228d23066c3be45e3930e2d2228bc16b0a2d01ee59f807900f62d0c5a5854f09be135c04880bf03ae2cf4351827511c6178a28bc51703362cfa28bc6910b22165c28b89dd1695212e57c8ac88d3b0b2c361469990ea1ae4425884f0d851a462c8859702d61a440cd8b3e8d231a0c28b818112660f9a1ecc3db17520f6225cc8750e45061e3c38791030d12de5a187a307fd11de08e811912622d0a1f8c6ff12e90fae23b8b448593046448f887b12e61c8c1918b3b055f02c41ed407d8b2e16440b5807d055e066c59f42af8d06145c5a58181167e1d6c4ee83e6832f02cc34c404d809a02d20c3c92d168103de0588b3a812f1fa459e407d8c1a12dc03e8abb0b2e16442bd86070c022a940b5809703362cfa04bcb3d169223e40fc8b430d06145c5a58c0d059214c429b8b4510b2261c0ea8097055e065c26380c91472061c0478934812f2d244c3845507d6026c34b81ff040203dc04b83f085932d2426284cb01860abc0478a39146e075c00181ed12c61a4c164869d01361a4459c84b903fd24d649181d6830f2d240c3868a87e30fc45ab44b98f46112a114c7e70d3e1aaa03ecb3d169223e45a1857b0b22165c25c807900fa145c5a58229130e26244c08b45126a2d0c3c88b4102f22cfa49ac6a3126a2cfa114c60d169223e4148409b813608a249bc631167d11de3bc804108ed24d603c81650eb62d0456487f90ffe2b4c5668b590a6e28bc26549338eb62cfa498c7e50f461a82497c78715ae2b2225cc5910b2e05ac341819b167d12de5a485910b0a165c25b887f0971209e3c88af71591146600183f503ad12e6416811d025a1cd447c86b90972066c59f44b98a3201e425c882d023a04b439a88f90d9512e625c8279109d146608e812d0e6a1a0c36585c51695145e2e28682896f2d242bd85910b2e209c25b89e5169605ac497819b167d12de43f860d169223e42bd85910b0a165c4ba86b90dfe261c25b86cb169605ec59f44b7968a14dc365884f09ae09e428c85170d0612dc250492f8b8a1a0a413c16b104d11a65a282eb08d1) (ReplayFast.packedGroup 6 0x1602167ccbf13da1e4c16742ad997e0ab22fcccbf0f2617e2456ccbf0f2622b216accbf05a9087665f821c87d31e4c1f447018f261c02005c793001636746d842dd93da1e4c65f89f505b90e9620383a4877b101c1de4b1393da3ad2588c7931b352c3e3c98d98961b27b475b4b0b8b9616dc3324b098cfa016c063844c960f1e643cd8473160b133c52c4acf90f22b3a581c9bf0cc6231a2d6cb4d0b5a173c2d446b790a61ada57dc045006d2bbe5a685a917361682571c98b12e92b86052812295b3208418d4acf9316216a14fc79313da32fc14f86e3153a0b3a421c4070422210a3c5c49913ba20945a54525875e36ca117cb4102ee2d0411d85250f1608ba565cb4d076e07841884ac59baa367c36b4ac394c61cfc5274ac195a62d2255fcb4d11f21d0a55cc5ed140d2016402854f14992ade4db887912ed093e1278b568db31b641514ab5936e286a558c9dd0c7d2ab63d18796955310fc5274aa78ffa1dec3b8446588ca0b1a54fcb4d11f2267a54ece7f1275101e2038a9d16963f1c5808fc8880f101c5a04a9d9f8e17bc7e445719b8615c212bc33d17ae0cba129c25704a6075a3c9cd8f03be36421cacb411b6a37041ca41df96861e4c0ef8b4095372d341c085e114d72d34535859e899313345c684c8953305040914a97854218ea54ac5e114e92a4e49c8f6c952321d443d81d4951f1b6c2bf4443968a075c0208442951b196459e42479b92091c6e54a8b9b3e0ebc6d387cc951332fc59d8ce910760b523aec5e10c6105960b58164846b113411a42cd997e0b343ae4a1d9b5236f450e4a87930e087c4ba4a838fee3a32436c86d10e6075253bc0af07a929d6242860d07021af2535cbc709a929a63c1878503a921862428706849b0c34126885c859b0b3410e886119d1297e3f484f292571ac44a1449596961254162892a9377066c0ce833480bf00d402f831e92bf0a9c2df8b8d099910be21789ba8c530fd44af8628916f17b445b42459d2a091474b4a5b8546374c6f44a539d2a1a4474b4a4b864625ca522c07103ad0a8e4fa82a285b327d416c457f93ea15fa158c9f505611c264fa870884fb27d413e429f93ea0a7a13fc9f504fd0b3e4fa82ce8c5318a40eb4a43856a1a3251fc6370a6e14ba465c05900aa20dc46544d781b2014401b408f96960b142fa808f09ad28f61888374882721c4209484b920a212a51dc17f09c528de1ef806907a928ce59c899d0cae1aaa1abcb4d11f20d5a518cb4d120a19b2043c1e3071202b40434a2d82da13ac26547cb8c463b42312cdd70ae218943e54a2b93ae1722512c3810b51288e59d8057025519d65a2834f0ac6195433a4a21887e27bc24c84c4943f1bfc21c897511f22d223b9cd7b0ee635f2472ce9511ca3a5a50ec3af1ba516ce2d986109437261c432897c93cf3dd47bb8a3913cd284e3f087eb16b1284608d8119123d283e00281ec941701ac4ac4a09855614dc04884cc91cf0e844734a07969605fc4714a05847e08e45ab49cf93c62a044e74a0390de261c4ba4a01968208ec0bb891293ff2ce409789588cff1c8433f49fd90de145a3c0c781107d27ee43c828893f32d344e0866c93ef02c422e83d493eb37dc12f8df484df09bc6b48d7093db3ab475588fd1691279e7ba82c91eed278e4028a8116951bee37c86fb03d90586358816093b710b421d843116ad276615b868c93ab2d1429b82a10635273e5a585df06d52726035851300c6032a124ca5717ce29320dccb3b08ba09da02ecb4b0492157c1628bc309b100be017805d0371271e76e8f6d1de6260c49c44f9843e13e24e2c93309f22d223b7c7fd0edd270e7778ef10c463b4437249c191f22d22363c11d0d8d26ee21b8b569363224444b419583160652363c58d0d8d269e6e482531b9525ee3fe84ee8e0f2d342db89148e071c1c3818dc91b9637046da8b9f1b6525964c388f912fd062e354818b0d5524fe0088017050a0afc22c83d4914b2d343328bef0cd11c9e44f864f16791c9659d828508ba134430d42e385c61c9a168c2e30e490a8e15182d085370a6c6c4426f84de362a393c8a50e4d19ce4528f58878f0f1c7758f0485b30b7c3dd822705b619ca16bc2d70f760b6473e48ab85ae39e23fbc2d71ced0f1e1e388aa85c33c24170425f967a097c3fb8b388f131e2439f87e50d41208e00a8822912f04b449f47b3827227a423987b30d711f2647786970f911d6e37f897a829f0e040a7407f80fe1d6a2f8caf916822bd42f888969127218c44949098a6e10fc59e873f0a991ede3c38b4d0f121dec3db473192121cc23a9c7850d2e196a3a0c75316850bde17b87408bd32d2c2ef85e88d23237c12288e50c510b2628182c88927124c34841c183822cfa33ac67516891a9623f837f05861542351c6a316851a3e3c286a50d1e196a3bcc77916891db647b876c8da31bf4368477f8efe25924d2c88110fe07524d1caf50cd1268629e853b16ad267e56b8666932f2be433349938f0e19924c7c68d03a525ee4c3898b12f62d124c2c8391689260e78382e092f72ce401f810690471254411483390662d324b8c9d315a619a2419c8f315ae1e04419496f8cae196418d4195832a07b24b6c9dd169925ae26384cd02de10fc33d4967891612340e949658d2e171a4b0c46108591f3e41c87ce92bb2cec0938b6f0075)))) (q (q (ReplayFast.packedGroup 6 0x25ec5a14ab98e7e2b7254acb891699035e06b8b3a8fa31f445a14a1d91f223324e8ca811645225e55c8b4a90d3077454a46c782321b1a417c11d112d208e00888228f6704b43d94087819a021a1c6c38d16950206434882e80ff020403f47218f1a274439083e29037287440d485b930e216a32fcb3b116a197c5ab4ba1899e21b4528488f967622d4447404d967604c402642a99de63bbc1544b9f83c602340ff4b9d811a1b22002ccfd19f600143f94b1784ea0a02309c6131eed22b62db85a085670acc346475d86560a02055c0ab024102865a08b3b08ba02c405086390e9d028659d845d16822cec13580b1162e1d72045c0a1011515fe456857e97372d042f0823096632cc47ba4ae1967604ec5704b9990f229325cac22b00ce08ca5b3cdd30db115de5b3844c854715dc151422984522ce23b1c8530ec510462148410972326cc56d4b8b87d21b525c4cad10cd1088e11182e094af295c5b74b139d422c4a52bca610e8a1d1c4368a56970f09d43354b85865625725c1cb4d04c6264a5bec49908fa264a52ace7316f90f5623383d48df3047c27c4691930226a44be42cf9cd62d1437182cf1d2a3a5c67e8cfb129e1be434848078e8a133c43688068df72c0457b86db969a0e04535428f851e2cea2b3c9cb14a9140636d857e87a33dd47bb83d10a0614042b34005800a1bea5c0c77d16752c6658c8b3a8efb02c4135877c96ff21e45b747d18ffa1f4249dc6731ed90a5602c82948db718cc36d45659d2a3a5c47285648b9f173c1ba42c994720b22464cb13127623225bece8916d5251e27780d1128d2dee40d83af1ba52de62cb857b03fd295e2608a5696ef261c437897496e726dc4b249f5969a17744fa414d829a05222d2c43f099109965a082650b4928066f682b0845f28041174b719b0a2c3a5b7ca51181e29321eac38907a929de1c48a7696db009c1864b6b9d3e2c4a147c26b051d1a9e049830c878b07742f083c48d171a9c3454b69930e0a421f8cb0307e20c6a5b3c35b14092d960f081e303a50f66033807707b12cd6191841b12f9164e0f0859316690226069808887ab02b41ea484190ce21025b1cb9704592d860bc863096632cc47bb4b5f8c76025a5aec3e91b512ac605485788c670fa436b46299dca3b9c40a86288adf2ac45a643bd8ade18cc1de47d98bc21f625adc6df14a61b8a5aace751d1118a64b1862896a71b5c5474b519db22d3e74f8b131d892b1612980050a09206e6d48db3103636f45624b479db22552459cde90545022e045868087bf0f7c51b88b2966f02c431c4b3583c6163c15f81d2878b12644ee83c496672d3409486f3159a19a215fc2bf0d191046208831a8fb3259c35e45f98bf215fa06bc0d7015a0482154c2d105c21ca449c87d905512cc6280850303ad21064e58a8110812cbe4e98760965b26dc56d4b2b814e2572594c051019e0bda593c1d5164b198c1124b2393ba2c7a590c9df11252c7e39f89008e3320e453087188cbf09a414043018602197a16fc2df03a51e0656b8780963302c43be4b09807e00da2d9c9af10f225f2227c25d089e16ca56ec1df09dd240e2db890295b7261c437897e8ea72b7456d8b588d5b0754313c6ad0ea518463138e68887710ec308492f93ba2bd449747198e322832583c6df0dc52c0e5a2843906352b663be8b3a93272d3456b899290ef0cdc219476388e62c0a2a2c65909ad017e4c5805e8a3f2d0c39f87870d4114763d4852c8a372b94334405f967a017c3f48b428a2b05ac34144ff934a13fa283cacd0ccd10be74a87bd1d2d06d61c084390f4d017e58c81b5167a2c7c58c88f900bd06d647c829080bf141c28a8b3f10ee132428e851f0a3620945a585550a8a2c643c58b3d13c606d45a1873f11da2404217805f0ede278c28f851b0a0e14743c5873f120214544128b4b0aaa15145a08763152a060433686b30f361e644268b0680bf017c3c886a0836b233459d405f88ba2d043b180b1036a048409180d900be2b62583cb0703a910be57b8b41016217cc21785789203219c480442f847e08e42178b448edf1e443b74b0783e2152a3b1cb410ec608fc584487796322cf453185070a3a147c28d878b13c62d0c39f876110ee2c1c3504b09968a2d043b18239085f10bc5844b1f83be2d0c39f86a0963b2cf432b8a6703210c9e1c08326895712ac2d34b19967a2c643f48b4296332c640ef8b3d16372d0c39f86a09633145428d8706938b0e044e240c583be1a8205dc0bb01892c5e0da812088a3134422846ab93161aaa421c58b10852c5640a81d707eb3b941fa8ee695f729844338a58959f23bc5674433886625fa28ccee51dce205428c8188818b03141eb46b9909a1ae256ccb4104d61ea40c08179050a18ec34682cb056a1acc2f9852c946b17cc2ef866884a737241298dca945f26cc4bf49f587020eda105c20b03d927b60bb8198919b21e445747bb8b4e2a3412bc25715b20cf23c9c03915f51bb613f86e28c2728bc51a8b588ad323345ed88d08acb237c0f64227844e3aea16fc3110ac90b6e37683bc85b327b465f879305b1089e4f68cbf0f2627d416f87bb044e0b6c3098efe880f1e4c65f85688553101c15446e393da1b8a2bbccbf0f2615da38ac9ed0e290f264f683c884ff32fc3c9827e8aeb32fc3c985748b0327b43c98cbf13ea) (q (ReplayFast.packedGroup 6 0x80e5ab8a0504b6080a192c09103f904865c38120862f1fa43604315967619ac3428275015a2b62189c8a301320a840b8430b94ba296212ac40d03062a1c3708796834b26dc5488182809f075c186804f067d05c65a28987062d03ce4d986a103061e0c4d240df864a1ab203ac0750fd216dc24280f30e7e1a842798bed1682053c5f24075890a03cc03a86410a521c1a03acbeb16762ce403a80cf01a22ffc5a0808708ce16dc24280570aae03040d282a10e7e1a1403e8b65128a07e428a816b02e2037c39f898710de2ddc4bb821f11861e5a06fc25504ea2fb456c86a1014e1f9406f88f084ab13bc279877b11e201b406f41a597d62cec59c807501a2119c02b88a30aae2d144c38317013201f453381f90b3a0a4206fc0df088501d624280f300ea1904294870680eb2fac59d8b39010e119c24280570aae030418a82a116521a145b281d30a2a05c43ae832b034a24d412a830b014e110c0eb831300e90c5659c8b4510de155c5a28beb1676021c451805708ce03cc18a860d130e0c5c04c868514ce19e432c803703a607e42ce8b768d0b06745374317968a0cfc43288dd061d0c5604384670b6e121402b8557122a0c545948a3e862b228c2ab8b45130e21bc5338bf50cf2026432c873a861f1a145a2430b86160c3c42a4255862a0c5c42a425184aa09440eb4c018e7e25125f1cb4104d62f8a130cd5704c1023e5a585dd011d2ffe59d805704d612725facbf51689059e0b3876497fb284c5fdc7f90cd52fe60ba884e8e7707840f1873b03a50d9e0e481c0849f0d9c1274bf78e4207525fac33f10ca23743434bf3934a25fa326c1df0c99015602a81b69393024c4e44beb890a2faa5f8c87912ad2fae5f5860d01e62f9a5f5c48517d516765a28c0511f6087c206859c97d7130c07988fd11ee23ec3d189b70b6e2f945a081830fa21e344d24be7947a1c1a5f2c1dd0bc20dd2232c5d908c919060f081e30c812f8e5a085df02fe08aa5f0c5df147522565a085df11292f7e3f28a690d4128f60ef81dd0ea21a8a3e6cda70f9a22ca29cc78d10b2104c543444f8a72113a130c6d104c22c02514c1dd0b6e05944dc44db8ffa136a4dcc5e1147903ce39f80f28ebb2cec060875c82f7066c0f0817b0a2912565a585dd0929030605c80c1067d03ce0798be101e62f7c4dc89fd168a23e430a8a2897c32ce43f486450d421e6c27f4a2996762ca42ab8087147d289e59d808703a601ec09780a7126920465a5817509d62042425c7910e6a212a472c23b11c926e65ef80f3167623b451387910d421fa459c88f91676015c233808715b2029c03d8291130e26e2513c0f3167623b447c8b41144e2cec02b849c944f2ce432149b9968a0a8459481d2893b2cec2338b188777289c5148979135626e41dd8a1309392f7e0798bdd91f2130a079c0f316721cfc3f4886916821e44350493f9676015c2f0828f016224fc31d40ab967606740cd81d30c7602aa51fc2a1147e29be0cd81d28b332d1432b8a6710da19e224eca6f0ced03ce0798b4508720bfc3068bdd013a166424e87b508b210b25eec38101e62d1421c82ff0c1a258459d83590aae2e94150852f033610040e98475168123960b6844086b301543af40f3870212144348b410f22261c17f860d1146155c39f8a6710de251c4728459085a0c5434389d1169620742fa82c50bba0f7c0278359067d03b602b846111ba0cfa075cb3b0b561104076865f04e60a0407980eb03fd2c163c387e50d41279653089cb1609239643388f310b5224e4f2889291bf199c60a8664919f2cec0688b3b04d602c422e88ce8e1f1f9c35045059cfe1c4c3878e951d2e239474688df0fee14145d4cdd30561173e24c8a4c8b5f16bc2e74ba193d227ac5d043018fee2ea214ac30105292f6e0a081d68ca72cec3fe865288773b6473a843a95132ce46698a88964b010c5924bd99d461c525ebcebb0dc92f565a6847d0bba0dd2371c5ff1cd50b3e37185ff059d26164c2867897a720e444f42fb85f60afa5e8ce7f0bfe2c1a5e7c2f303692f3609f81889793022c0e9443b9d122d3a169c5c3087509ee169827a978f21bc528403b814e00ea5e2c5e1062216aa5e0c351104d2eee0ef87870b3d093e1278a8e97730b2c42989f6976f3bbc1704bb586460aba4b0c0d112c12ece4558e8c97633bc417046c983ce1b225d7cad316f52d860c581ec855f178415741e5968217840f28b6091cf28444734b239676033459146b796962bd435b4a778bc229da425cad31095194e59d86b1137e194c5934bad979216825d5c21d0d992ea67468ba79d462c3a4c7c335131d2e8e13a822a94ab295476242a99dbe1b9c1544b89810e0b7a5bdc9cd104d2dce4d78a1a964702b401d4b0d9b3e369c36a8b7a95fb3b7c77949b1809611c2337c45d0c7302c44ae460f8c7618e22bfc47d0b6e183a2bbcd9f0aea2a3c292857e84b32bf4337424d940a0d842bb424b849a092c42e424f9b92372c12c824e892b004c00784948edf047409c89b08e131fa43b746f982321be216bc70905ad09f613e82d68e171c2438543a584fa1c2a169c3a505a51c56586871496232c347654b0f961a3b2214dc29b162109be1378b10856337bc1584b019b0e2c3a2f7c5ef16962c042f98b4095bb21945b947d983ba1f623ddc7bb1671239e48288e692f7) (ReplayFast.packedGroup 6 0x15c5c48b6502d603aa0ffc09d16761214006819d03362e2204ec09d0fca2c6a04ec09d0d461ff45a08485001a16dc51e81ff130e083c47e84aa841f2d044c38be511f212aa0ffc2550e7e112a04ec485013a2f9c0c3c4850aae23e40c3409d8e7e1f444348b4080ff2cec02b8b870501015639f80550fca1a8202ac485001a015403f86070c0216ac59c809d1676083c03f85ab013a2ce402a860d001a1a8c4e58275090a155c5a5817b03fe2dda107cb451652272c04741ff96962cec47e882300fa288c40e85dd087a0caa04ec07f0c1a16ac59c80550b6e121400686a10fa2097c51e8b4104aa18f44e68be5129501fe02a89f313e227bc2db8485001a155c03f8b3b013a01fc59d8485001a06740cd85ab17122ce204ec52f13a6272c52389d7095e14dc25f809d168a167459c844b16ee261c22a81ff130a15145b28b4b041e0b042c384e080ff01544e983e280ab298c350807f0c02181c02a8b3b0b6e003412f87e9167217d43f48b3900fe01541dd807f0c1a1fa459c805506b117d65a285371652164c16f45ab8fd21a821ddcb3b165218043038485001a023c5f843599072261c59d855717fe0d645a082c516961c842ce8b6885bf2d142f2824b088218ac0b686a680ff015459d80570b6e1214006855707762b4c47c8ac900fe23e456980570b6e1214006855704be1fa459c85f515a62b242f785b7090a06740cd82df062216aa2fac52f0a6e12fc5a28839130e21bc22a898503fe19640f0803705bd01fe2fa852f0a6e2d1441c898710de19e44c28b390cb200dc3358275036e01fc5c443bb87761a822facad3159217bc0ce819b05be0c442d542df83c60b7a1ddc0551676015c2db84850aae097c3f48b39077612140ce819b0e0e003424281e305bd0eee2978537097e2d145cf898710de261432c80370e0e121400681e105bd00de067803680ab16dc242800d00aa17d430686a10fa2097c3f487e1168228f459c82551072261c31e8a0311f211541dd8b7902de28322fac055090a155c1f188f9159217d40c34a038c1a00342db86a104be1fa459c8a3d0fa22d0412a848517ca252a0c3c187147a16dc242819d033610045e28b40830f14bc50181868beb28f42f78a7487c712145f340558d422b4c2db8485001a097c3f48b3907c618343e88a3d09de2d040b28255130e015447d84aa87c72b4c2428be684ab23945a285370bca0d1c1a080c080ab09d42ab825507c626e40c0819d00a9023e5a58b3b00ae155c23385f5011e125416f82a516450d9e0b983668be32d34332866903be17c2519c3a10cc90bee1bf82fa9393096c5ab49ab83ba36ca4cdc8f9175d24661e48716919b26bc548897e915b077c35045338a660d142f2444f8c02113a35ccb4103ba174435c47cf864611840c146b9847e08c2125c341068e092a356c273058d1a561a2824c84a31ff412844ab8c1a21bc4ba435980ae119c5fa43578fd61ab2128c78f0d45092e128824a830b06145a2420f969a208c06b41af8692083a0c8c91712320c3a06bcb65115902765a2899d0f9e2d1203acb390fd2064459c87e90955003603a8b4d001a220c17f82eb0a2e2d12006c075169a003424c80d7013a23e423d8b4b0c7e2d045ff8b390c85027606b800d013a01d40b8cb3b00ae126423d8489169618ec31f828f1681059e5a6878706ad035e03a80d7169a23e426140d780ea035c5a688f91672233206bc00d0912035c5a0809d00ea2d344228b4515b9035e006849900ea18fc23d8b4a801b01d45a68171001a23e406b8bff1672190a076cb4d0f0e2b5c46f40d7801a01d45a688f90985030622689c903ad00360b88459001a2ffc59d8057051e09ac06b80b102462ce43f48075169a19140608165152d036659d8ae117b5030659d80d90aae015c0608b3904d6228c5a28a33133a195c34a86a901da2b840a0809903ae059c31d400d933601d45a6835902e206bc0b282a1108a2ce43cd87990c7a228c4ee89ab001a11cc35c854a9357074c0f883a1109a1eca4cdc35900ea05c45a681af0f361e6447f8891054205940f888451672152a39dc5ed14750d6603a81710c7a2d340d78b450e762d1403a8b4d035e1e6444888ff0f36198c43687ae835f1cfc0b881650d421fa459c8475035e0a841ac41af82e201d431e899b0d421f844518b4514ce2d3446f8ad113ba06bc29043b99236250a0b2c1d902c906be5a2898715b621bc4d5868714b206bc1dc4a3b858a28ea51fc0930195267e0e984a902c9266e03a88f91699211623a835986b2074a2e2cb4d13ba18fa0b8c73f02e10e9e4ce8657074d05c603a8b4d168221144cd817113ba18fa189c7e90d4105c62ab8b3b08ce015c0608075169a1e444518b4b058a05c459d80570aae119c0608075169a1e4440e831316761e44195894711da288a189cb390fd21a820b8c64316722074189832b16461a140b88b2903a61714277499b80ea2d345a087910fa1211603a88f9169903b65a280ed108a0c3a4cbc26b168125c65a68791132d213e54888ae84031104100809b146508865a5817f109d085e1108217088107260e481d6862f09d418b48178d42112c3f4862b102e1132356c99b0d5924d65a68787133d1d764a88b511ddd1cee0408893074119e65a2865714ce21bc33c46ad95a219da2cccb45133a1662320c9711699))) (q (ReplayFast.packedGroup 6 0x18ea0b8c48702e104ce09880570aae2d2c23d82c508e220742e984e1067e0cac2f3834d116904a6432885a81d716f41bb407581d62ce43f48075006e2d3400685c5168204cc0ef87990f3604a45a285370e7e1d0418b84f30f52200c0c385f3182a2b9422f818b0b4e1bd40cd4187801a01d40758b390fd204a45a28537006e2d3439f84f302661d043cd879911f2200c59c8b4d0e7e1fa44ee8a950cd2061a0cdc7db08e62a0452c418b968a2d0432c896f063e10dc18686951561061e5a68acd13ba2d1459c84731502296452e87db166626644d686a90f76196448d81af063d04a601b8b4d026601d40758b390fd2195c4ce85a7025200dc03a813301d62ce43f486570b4e061c0c54129954230543cd87990fd21cfc533821b10da296453c8128831b2d040bf85b883172d343cd87990e7e27745338a9510da19a452c8acd14f229fc3794187969a1e6c3cc87e911fe22443d184f30da621cc3d7413381d62ce43f4873f0d4103ae03a803701d6126424384890c7e2d040998037169a01d44e84133908a2d12075c075006e00342e28b4102ca03ac5a282fb108903ae01b8075169a274206cc08103a902ae47280c080eb2d2c23d863d00e901fe29a860504ba0b4a03ac037169a10045a04037806e01fc59c80750f0602ac01b80750ef62d043c381df0c1a2a6a055c98b0f8a192c534887f09f101d603f8b390fd212142db807513161cfc4a08b410522027647e88f917c901d603f8b390fd200dc24285570c1a1cfc07584850c1a01d459d84610e7e16dc02b807f16721fa401b81df001a06740cd89bb0b9a16844a08aab157a1e643cd8abb11da2d0451a893f0156000415983a10c96169c570809d14ce12f433d836702de03641008215024502765a28537026614dc5a58b390fd220840c58a810d6e11cc4ab809c8267128414b83670d7503ae297843f0a6e2d1432b899d163a0dc4212818d0b3221b4418818516c1027616484c880eb01fc59c807513162ada03ac07f16721fa401b84850aae183439f807500fe1214306873f0b6e2ce43f4803703be06740cd89410b9a17845a040758a5e10fc29b8b450cae26741b8842500ea0634418859880ff00dc03f809d0ef62ffc5a0409d80fe02745ff8b40813b01fc59d85b7013a00dc0ef8485001a155c09980370826261c3c7878d01d625dc4ba88f7043e1e8c3cb88c282672d1429b8b29089e17942978607049611040b58b8881e705ac22040eb80fe027424285570c1a14bc29b8b45130e21bc075860d090a16dc01b81df0f222452075cb4102ca24fc47789af12fd01fe04e803703be1214006855700fe23f41c080eb0fca1dec3c18785168203cc5a285330a6e1cfc2f2852f134a0d0c1a383410c0e18042c183f109e600fc13a8133062103ae03f809d006e077c242800d0aae16dc07585b70aae01fc1c088fd013a00dc0ef8485001a14e45a28537089e1cfc2978607128a0b7a075cb4111ca03ac5a285370bca2db4297413382f2090a079c987081a25d2075c38111fa2dda03fc03703be1214006807f0fca1dec3c1878503fe2d043db860d0c0203ac2068a8703e21cf409940eb968a14cc29b873f0bca03cc2798343068e0d0413a85e1048605cc18680a907b208c203fc09d006e077c242800d0aae16dc0c385b7006e12144c3807f01d600dc03f85390f1a087c04040eb968203ac5f24187968a061c29b844f04b61cfc2f2852f128a18343038b4110ba17445ee837483ff1dec5a086070bb62eea0c3cb45089e16dc29b81df090a0b7c12a860716821e442d0409d83360674188809c826725045a08987090a01fc0758a28821f23bc51740eb957a101204ec19b033a1214006809d006e01fc29585b7006e077c24281870b4102765c48b3a80ff16dc0ef84850c1a16843c88869168100de01b8b390fd21cfc3504037806e1f9458d4055826604d4195804982da131426384fd0b7500de02a8485001a155c2db80eb006e012401b88fd00fe2da2024cb450a6e282429785e5004e0c3201bc09d16760154242800d062a03ac04e8b3b00fe0154242800d130e043c0ff8865057e0b0405980a7006e01f4148818303f223dc47d88c3155a087a01bc865130e155c2428a67167616dc02b820f00920bdc01b86590c5e237419f82b903ae05b428784c4862b2d1429b8b2912062e22045c08b03a5083e24282bf17fe180430385b71676015c5c48593144e083c48185150b5e17bc2988181116a2c5c2fd42c19676015c56c82750d45083e15f8a270b260dd20ffc10f130e155c075848514ce01fc04e8b3b00ae003439f85430a5e21bc29b853503fe083c15f89fd1676015c06b83b70b5a00dc2ec83cf0cbe196419f83530c5d083e06789fd057e035a0ffcad904ea13ba090c8ef16e5043e04e8467167503d627e80f501e213ec1958a3f03ad03ae04e8b3b090a00340ce819b1711023e0cd819d0d0a022e5b2807d011501fe04e8b3b00ae1cfc23080d101d61f9403f808f013a2cec39f846101d61f942428057001a0bec18a408f8242043c1c084850c1a155c2978537168a14d42a18b3b026603442308057001a2584077803708ca276c04785ad13a103ae1c0860d0aae07fc242852f0a6a150c04e8b3b01a2118439f8057001a258407584d701de0a0413a84ee81d7121417d84310b6e2cec06884610c1a) (q (ReplayFast.packedGroup 6 0x1565e5860d0c0e18042cb85850af6165459e8413169201a45a183e316722ca403c806f00c6026c5a086c903a6015447684530d320004148892105d6239c3618099056a0c6203ccb49082618345e58b3d168601a42ca857b0b0a165c300860700f201ec1618b4b1336015203dcb490c1a01a41f18b39165216542c283d900f621e40c1407b864626bc1ed40799692183403485950b0a27ec361406f968209ac2c2859700f605e41ef406380d218345a18b4917962cf420985950af616142cb86010c0e01bc03c805516922b4c306846f167a01bc178800100d22d0c5e584130b2a16142cb860711da0a4437f8063023e196c059808b15a62dec22f83151695022e5a086990d72114c5f18579169608e447386c307b6026422b8483052d018e306841317962cf45a18b490b2e16141f18b3900de15ec23782910dfe1a8c476849d000201a42ca87a30896018c08d8a1108f21b0c19182c3055e0eec5a5406395a60bc4000873503aa2b241f281810f4a0f9c5a084531696238c15b80990376030202ac3e316720a8429b84cd05e21a3405f805505561154148849d0bca1bfc250805b0126018c0f780a70195018e07380630fa603d45ab80db13f60f6a03cc79b0f321e4448f8479176a2d02037c60d16922f2c1f18b391652165403780bd00de18345a18b4917962cf41f18b39165201e403484130b2a16142cb80cd15462a94568808b011e1a640fc817b0a2a0d540c082910d46117c4c087f90d3a06f2066c60d16920f8c59c806f165201e420985850b2e20fc34c40bd969605ec045406f8c1a01ec5a483e316722ca404381d280d318345a483e316722ca4034806f00f60334150860d082602f437f8290817b01a43068b4316922f2c59e83e316722dd42ca82f10d1a02f403784130af616142cb86010c0e23b422a80e10c1a0f8c59c82f101ba2752070c0e301e2114c25281d6819b02340e940698c1a2d0c5a48bcb167a0f8c59c84130b2a15ec2c285970c02181c476845505221bfc066820905e2127403482a10d1a02f418182f10a2603844ea430386322824078845280d32d0c14886ff08aa23b41f18b3901c62b4c03480c301320c0c5bd8b4b11c610d40ba82a518020422181cb390d3212aa034c2f116860f8c59c82910dfe23b434680bd06060f8c59c812f00d21a6420083ab12b90c0e07884aa841318345a48bcb07c62ce45948079082615ec2c285970c0e074c03d83fb07de0fdc03b80690af22ce459e8b43095e11dc56b816b092608245a5825b13362f04241869706061312257c16b0a150c66178860d08262cf45a482910dfe115447683e31672075c0ddc0410096016c18c8061037512ae229832b11d503c6178868d15a62dec1618b4a81c70bc459c82ab0a6e0a840b68297099a17944ff80f101ce038c4e4449d80022d0c3c387e508ee2b5c351841503aa1a5c141832902de1c6c155432981660ca43ce879f0af10aae15082aa819b033404b40798c1a2d0c5a48bcb07c62ce42ca85970f2201e45a08b9d0ec912465a581d708e22fe2232cef112a1117e2e3891e88ab261c14844438dfe0a4203ccb430f222d042ca85850b2e2e740e9807b00f208f448943e7933624da0decb4b07ce1acc0de8a7d16b1104e47c8b4886cb2cec03e81d300a204aa126c23b047a09341ae836503ad10160bf826b046d0fc61a881d506fa1b2a1f1c8f90c850f7e052822a87b3029c05683d880772cec097803a85ef2d2c15e82f687b301ec0e943558ffe0d521ddc99b16810dde432896480eb01d45a6409d91f202745a643719826293a1b3cb4510ca19d21acc07300ca0f6a1a9cda7072a370c312433d96721a7c4c5833c869b26bc43c8853118d0cc612f81df0d410c5616186c28607228c34942ff8bda0f8217ec47103ae11344f642fb88e62c9a17bc3df08690bae5a582c30922225a16fc2c3116d0b4e5a688f90cc90b2623a82a885832cec0978b2a8577184c7ba42b99d8e0742159c1d30e6e135a156cb3b19d220ec15642a98c6e267a151c7c10c310a3e7348bd085032d2447d877483a32c3c38e82a8839335ec6be8b3f03a20722119cb4103a612a40be823284ff2d040b9863084d32d343c888c484ab02c4268424b8f2219b2121cb4d120a134a10acb4d15ea28c2107cb4b0f2a10d209ecb3b08e213940258269027a0a02100cd9f168236d41d7827e83ff334c59c8b3b19d220ec2bb41af9b3e2d046da83af16a5066e16686fd1ae22dc436683e9161a367c2ba82a30a4a1b620c5c1df0d45003600682eb168a0bfc4418517169a121400682fd06060bac5a282ff1106145c5a6861511fa14a406b4133968a29c44c240758bbe0dd201bc47105761382006c037169a01d447c81331676015c476800d093211ec5a5818b0c7e12745a0418b9672190a006c037169a01d40068b390e7e16ac322879b09fd00360068037169a04cc59d88ed00ae1272006c037169a2d0400689dd0c7d00360c58b450a6e00dc5a68133167623b402b807511f200342ab82910c861bfc59c867d06820cc456c881d014e110a0c5c037169a01d428b8864830f05b427584c682e30e843b4413380ea00dc5a688f9098501d639f80751676015c01b800d02e200dc5a68075167623b42308bff00fe034445e8b41144604cc4ee863e82e32ce43f4817105f625045a0828f02ca) (ReplayFast.packedGroup 6 0x116e4e98ad50401098e1318b4c88af2d2c23d854f103a2cec21e849106561156025812a81b72d0405880da81472d2c23d80a2888f10fc29b80e6882719243308224860724144d7887b060625fa1f7c0d110a90c0e1f7830288172774202ca8114990fbe08e81190b1a2cf2181c303168a21ec5a183ef05f2046c08c891f0dfe214c4d7890513ba2a0452c843f029201643318b3b167a101459d8b3f11da046c08c891f08ba2c6459c898b169110165a081af110a1fa430681b516710fee5b1822a82932d1446388d3044a0d240a443ef823a04644ee8a81108d0fa60ef859b0cd90f9e13a80f0860721ec1818b4887cb1cf43cb43e1969a2eb426a43df96761784058826b09a2048c1ac81d687b320c444f43bb967a1e8c33d43b584c603321d9c00d16790eae4db837687532d34247860d13e90b1e30582c6865f2a34197439586fa2d32163c45b058d0dee59c807d13fd0db65168ba5030d0d5e1d7844716810c6634d899d0dde195c3f486ce862b16dc2da8b4c862709bc6ab827085272ce40218292815f24b405742ff94522d3212bc25716710bee26782fa81c3038459c42b38d0a0aca0c2c1851679035e06b8b4c85eb0c4c5a142ef93722d32151cadf0e3106fe08c81be8387070c15142cf8abe1cea128c25116850ae62d58b42825323bc09442af97ca2d3214dc4db167508de3878b4282f7125c0bd422f91e624ba100cb4d0ce2302c33240f181e22d0a0e8cac7169906de539835682cb12240b241af92822d0a0cbc8ff112506362bf8b4c82e323d4313415193462d32064c01d0032072205bc023003e0722015c65303a900a6213802b00522a6a057c747099e1d1410f882c813f09d43fe822a80570c64441809f005617bc2f085ed16962a044ee8a4d1686241c3a3837d02e200f456386cb123a2d22015c319005604d459e402b813e10a459f802900562d1417a8b4b168605fc4db840b015e12644f489eb06e22cf439f80c90c6202dc39f8b04816f1ddc05b873f06261e6c2a540b796722d2447c80b70f360db40cb8816816f098c17d8663151a08bc42a81d702a2191c3288275057102be4418319168602bc06e8b3c815f2cfc0c6826b19ce08741308ddf1e9600ac5a282e91106107c213831900520bd404f8b4b16860eb40bf8f611cfe39ac7c38d69075e02dc59f826b04ea027c5a5817f00562d144db82f50052102c21480b3015e02a432e88870f2a14540b58371167a068439f831705fa2ce40a88928816f02dc3ca80c90fb20dc42bc87771f662cf46ab81c916923aec11d873f0492156c2ac83170e822a1459c8cd30bfa1fcc0b38db5043a1bf4137800b1b5a1c0c1d28d9f06a628043fb8e8d0e1a2a2c1e488b31ce6080414f856d1d120aba0c6cf4b00562d141748883083e109c59f831905ea027c5a58b43075a3d8473f8e6b1f0e35a40c680af016202a444387950192339c1b88db5043a2cf46ab81c904c21b3439f8249053636b41ca83e905fe002c381870b10360ecc1588ddf160a3b943fb81af1166367c7468e750b121b7c1d783a90e1a15b45898fb316923aec1e48ec5143a074466982ce831b2cfc014809f031a03262008b3c816f11d45a48a1d1671027e5a18429082e2cfc1d580290632109c20f8883016e06dc04f8319026a2cf204fc09f09320dc4226409f967e2cec0588b4b036e0eac0bf809f0e7e2cf204fc805013e113205bc5ed169604d459e409f96960af426c80c907c100ae4418b3f063200a40158429082e027c5a18b3b0756083c05b8b3c836f2cec13580b10af208dc202818116962a045dc89dd0df61aca05bc0b1026a1cfc066837b169612644f185ed0629027e0148427153501ce21f80e6805700a42138a9b11062d244c388f9007900a618c8427083e220c039802b00520bd45a2809f150202dc24c8249167902de39981351679027e59f8b4b168605fc0ef83b5036e09d43518b3c80e7109c20f84a9016e1ccc18c84a9013e0bbc5a28417083e10a45a18072876b278c1d18b3c86d72cdc59d42ff93c62a045a585ed06d501ce59f82ff002a2cfc5a488f9165a2cec1d580b100e61d2459e42ff841e26dc1bb8b48841f18e459d407393ba2d2c2f682ff041e01cc238431996860c1c18284a906310eae59d826b03710dce5408afa86e32d2c2f6843c86330c1c1828b3f0632004c154436d84a22e8c351417186fa05c218cc2f3168a107c214873708ea02bc340809b06e62cf218ac43d080a2074522430391de216a0dccb3b016206e2125c24b16990b865a1873f17bd0ae6059818c856b270c17042af96260ae214cca331699099646f8b4c84731fd433b423596861e8c5ef42099ef63ecc42141ef969613845c984dc829b2cf4533865707690526546831c828f05240a6814708e106fe5408762837b23bc5c841bb9682077413241799502272c124413593ba02f2018c1bf006206da07ac9b7030503c62798be909dd039e1b88a5081c70b0c36240e18f6a22340e940dd93a62b0a06dc2351681033639f880a817b2a0443c8248811f0c8c22e8976811709d41358b4310d613ba041c73f167901ee59d813508ae049a02ac60d00aa2cec20984c2806f2d2c01b81d680ab015459f4079968211340eb84410106244a037c29913b101a60eb82a706d9018e59c80410262040a02ac4130c1a2d2402a84551689))))) (q (q (q (ReplayFast.packedGroup 6 0x1322368cb4101621efc5cb885e8d9f11cc12446cd83be09d427742cd859a2c046b4857e89ab172c56a84d48d971cfc59e46c980821de2363cb4313a11b1654781c90c650e6e57b839a8d872e2c52d86610d7b0ebc34c46bb9aae087235ccd570c011ade59d826b11c11ace56988f9104d04ce0998b4487ab177416283d48d531aa45a144d7967a29c426b456b8fd215aa355c21f0c851aa63d185b88d4f0c442e8469d8c1a060a26bc64f09ad0a3602b828c83871fac0e1469b9072261c34346999b6618ca265cb450cae264431744c789962e9426346959b7a2ea202ec05d16951a4e5b2840c8cfb23e45a685b70139087610e8b011ad22eaa13ec70104f9178e2f18b448cf73a9458746799d4a2c4233bcea50e29161645585848ceb22ac74746718fee1612332c7f71d1d0ac66ea82b08cc337544594313862636aa137c26f1b55197e1378dac801709bc0054407880e1b52300c4070dad159e2038da8859b0b343684507859a1bf210ec21d0da103ee31d860081d703ec07544bf86de12fa182c50716990436182810c89bb2a042b34327864e2d32173c1d909b90afe17382be8a7310e429c465d93ba209a206c86116990dce4e583728237046c206426984d22d32249c4931685164e5a685e103ce0e242c940138706004a32cc593169908e6532899504710fa624c83e880db003c03646538c1a2f3a26bcb3d0fca135a328c45d0ef9165e2e5881284fb1c0c2cb827c84c321f41304649843a1bf2323c9d30b91098633186c6845b377c1d283130016191c32487031b56367c130822d16790986674821d04c106565a08db5075e065202ec17f00b919266da8b4100160ebc3824647801636b4381426993ba09a227fc79909fd06fe0df847315020fcc52641d18b9616dc0e84645810e221a28fcb4b0bba115a147c28f1689124e3f2851e828f051c59f8b4104da05fc249806508e102ee5a282a701760c7a31ec1dd11c912362468902852f0a8414b4639866e0ce44be4441812a11021e6c04b0799178e1c48311065a178a05ac381119d011659d81d70656011405a463583ba1af2318c2750d450e2e47c838a8c4f273c59f462587020d2a30cc3af151d18563bd87df0a890fbe1f78b388c2723245b54605968a21b43ea4601850a2f221accb3b014e0d644ae402d806a00b203acb4d0b6e11f40ee80748bf72dac5898a9d0dbd17d654785f381921dcc56245db8072074a2e8cb4d0b6e2f522e6cb430e7e16e22e2caff125516ee5a189530fa114be179860d0a5d004e00a801316bd16e637b8b428b6b2d2c0bb84eb04f10e6e1cd866c87772cf408e811914e2193c1dd45af948e25d22d6cb3b08ba251c16042418f8e09045a045ab9dca256c77345a193c6153c5b7459d969a23cc49a459b8b6e0aba2ccc21f12fd026604c89f68a0f2ba4283459786a628022cac0290369164e26a8bcb06e904ae59d84e909d60cac22e812b117a26c22abc7b90aae09622c3c323136e2b621f0cb4d07c216845a58499090a10122c2c70d0e222a7474645839bae26ac6e0457f859a1b322bdc8a309890fe6301860916ad070e46c88d703860fe430c457586560a9415e84348adb35c45b8455b843e286a2accddf14010c9e30683268aaf1ffc3dc455191fa0e044ba446f8206185c237454b8d562ce2086cb4508722752075c10d140a03aa133c267111d15264af844c892b2d2c2af8494830b2d144378b3d168a299c0c241959b82375a0c2cb39168a264432b8b1d030a06521edc06700ee0f6a2a2c7f90fb9082e3b9820a8a87262c34f86ce8a732d2437f88f912f114d6186833e8a67060c4c58881043e25e2298c86f13c90f0e1e18b4c8a53167c5a488fd143514963f4873f0fb9144e24c85091551143e38d876688b7116c5a6450b95022e62205c879081513f65668a1289572cec0258a98865f299c2554257865e095a02fc53700be14ba14ec29d148505465a689dd02a113e62db892489eb21e407a44f19102089226ec16b11390a9615284f109ea22d21ffcb430e7e0ffa26dc8091695135e38d83ba89a705dc26f4425842a2d2a0e5c88305e61c8a023cb4903962d2447c81df168a011c21c86ff16722cf42698645025a213a023cb3d169226dc47c8425168a14dc0ec81db065a011c0e982a10cfa18dc5a18b3f169200344db81df0d461fec40188f903ba25a44c484d7159a1ef419b82eb14fa234416582850aa1135e0ef826505d5109643c897e839723e44a64047967e2d0c5a481df0d461fec40188f9168a14dc0ec81db065a07740ce8425063a185c26b89891316260459c875f01aa011c42a84db03962b3433282650cce12643c585ef0726106c21083590921136e4c489690f7a0cdc53d88ca89af2d244db88f910f225fa269c6a316862ce43f48549096d109647c8b43151a00fc59c898b0c8a1fa4212884e899b03444b9406d82d6005c5b285b700d912fe4b381d306220afe15082be869717741a544bd843e2da21e1c5dd07850e9e1d38b448267193c09944af8b9616dc5a488f904c9103608c840d07c912ae43784a4845b2d0c3bd822c894b1cfc073449f969a1824512449d96761ac44d987fd0cb908b65a180718e7e1f42032c06500e208b2105c76b04160722249cb3f0aba05fc01744838f22127a237c8b90c6a1de219dc1df0f0e0cea22fc4c10ec1) (q (ReplayFast.packedGroup 6 0xf6e1ed81d6851b0a3459d41638ed61dcc0b143db81520f6c2bc4261864611640c14255969a180c2d885a8846f0e0427a8b48811f023c5a4423193961722047cb3d0462023c1188b3d046e2d2a047c73f0fca13cc350808f0f061e1423986cf0a1a0fca11bc73f0fca138411b852d0f0a2cec4278261043d08c659c823108b6135c5a5818d09ea2cec59e87e50e7e14b45a54231967a1cfc22d8b4d15021f9426b88791636142c22281df0f0a1dec27983f304ea07c411883810b3508c62f084f503062cec19180b103ca09fc5c082310622012c1ed825503ad14c61f981e503e20c42296c0c5035e1efa287cb3b0162117430744e18f061d1411b44db8e7e2994073434b8b6e0d2c03444d796822cf43bd84d58fca2c6a260cb4d07021a945b285d0896b39fc5d9829281432cec06880a089371e5426d445f90f21a42009c01303a50e161c083851149116e2498b3c878739d47448612815b074c056888e871716dc1b6434b8b6e28b2194c6e30dd90c963ef8bfa859f2d2c15e84e909b109066e582411b910a8e01180210489056609f81530ac9055e0ab81590ac90a5600c801b04890a4e5d386e308c10a0e5a6878708b50a0634d8b4482c7283c0e4415f851e1b9202fcb3d0fca017c0ef8b1a815f197c2c1855880bf017c0b1815f05022cf202fcb4915be017c59e87e50e361cfc5f888b11696056c0578aa71682177c14184c10b92123c11a838b0a590a0e3f287850d2e0a0c194877082c3058459d428194c60a8a002c0b700090576669857f0c661862057c15b052a0a4a02fc05f16962d243b68281150214c202fc05f16920b3c530886f0bba05741408a570bae130445d80ae82bb21bc0ae8859149e126419242cf80be2d2459e87e50e360eec43283c3143622fc140845e85471f9439f850e80bf298459c80590bba0e0443384d508fa0d2c5358bbb096a2d244e988f90dee20f402f83810bba29ac4e98a61107a2d2447c834b096a11f435b84e109be0b2c0c0876f0502201c24d84d703a9017e5a083df0bd20b3c50b8a15143215a4151805f0d1e0d3a297c54f0a6e14ba267cb3d1aae1dac37743df8ca22cea1b9c5fb1d89017e420837300be133a0d2cdb50cca2d0209dcb4505d20d1c36440f18e7e03c209bc08f167a1cfc078408f811e15ec3c38b4d0ef62d043c2878303be2d2409b860d153504de02c8643034a262c548821f167625dc0ad80b1026e187a047c57b03be1dec04787bf16761b8436987850f061f9c5a489a50a86262c0ad8598811f2d2c2bd877b16821e1c5a686fd0bc21e143c181df04ea1f9c02c8b3d011e0e0436783f302b6198c5a48b3b0b1202c413f845d07be169a047cb3d169615ec3bd8b410f0e2d342f087850f06077c3f38059134a271436783f302b6198c5a48543167614cc4c5825504fe0c8c09d808f03ad1bf65678b4881872cec06880c28df72dac33c46ad8e7e299c52845d794c21304527430b8e7e0c2a01bc811006d118e2eb84630d591a065d9868088c339cc23046cf95021b3a06fc66301bd19965ae86648d2b2d745c544ab9b4e1a5202ecb4b0bda01721efc4ab07bd1ade47c87808b53177423e85a888c319d4230457b967a1f9c58d433d94f62974528430f8af60c3a13cca81120d08a6499897e826f262c3f38137045104ee59d8275014e2b6430f813b0679065e45088a912ed05063fe8b94811f01643698b3b011e050435b41778ffe1fe43a94125969613ac23e81770bbe09e2061cb3b014a04bc09240b98172030c0cb452d90f21db44178b4b0596123c50344538bde114c29643cd803a006c59d832b01a20f322cdc59b16991bce43186f28a131264284843f0a991a4e3498b4c8dab11c436a46b3939a1aca37bc8f9159114065a08db5075e140209bc1370a851bd62db80aa8d032e9c424867a8cff0ebc3e646659b7a178e1d78a5a8b3f2c1c4b18a528b132cec22e8b188aeb0fc45a5434986921de2212c49908f61092268c6231da23b62022cb3b019e0112051cb4b0a9e028a1a6ca81069903de19189b7135e03dc268425589ea27ec0c18b3b0646095225dcb4b08fa10f220bc021003e006412f87e50fd2030459c43dd929e07221ebc745149d07ce4418323082e25ca0f3c55f167d06d67398664832f0f5c5de83dc825b0754267867e823b15d45a540a1967611745c2405f823a017c0cb88691681017e59e805f168a27445a1405f9676047402a82f3036a2d0c426811d167e04b42c4890d0f660004050811d090a213402a890d0f660bcc3c884bb00be2d22050cb3b168209ac24285370162028434289bb03ce1a040f98b9a814314dc24280a10a5d06d60da8b388b132cec08e80d116862ce42c4879107fe2cf22c4cb3b023a2cfc00081e50c750df673a8588832f100459e412d8eda2d2208ec59f023a04b409c83f111460df459f805505221bfc2f084850bc6065c5a445e3968a14dc31a8165029e178c59c459f823a04b409c83f116820df45a18bc1052224745a4432591fa23e42cf41618ffa058204ac09506491bce4148730848b091449e46c988721b22377cbab0c651b7e105863288c32e9c33d8a9d1d11013659d846100991b6674b88a684ef2cec0588276878723e449983c287d71e6c17a424d87d609345a246d7969a07742064549847a11c42a44455967604c422a46d588f6) (ReplayFast.packedGroup 6 0x16c052808f00b62d244778b4b16fa02845a0805f025502965a581df0f0e1dec5a68b410c1a177c19d82a50d7d028602d8b49011e23bc5be805f1065027e3ff825880bf067c094852f1689016e59e8b49011e017c4d9805b030621fc4408a690469016e02d8b49011e017c0de8b4505d22cf404f84390e7e06f443c8853150209e406f850a813f2d24047805f037a016c09d8b3d014223bc5a58b7d02fe027c06182831679027e5a583490bbe00da02dcb3d0e7e2d24047805f02e221e402d8279037d016e02f8b3d01422d2c0bf805b0186029202dcb3d01422d2c0bf8b49011e23bc5be805f037a2d1421c80f103be1e1c5a685df0b46027c1b8802907a6049421a81d7095a12c402d40f18e7e1f9435040c383be1e1c5a685df028203c2052c7710bda1e240a0409f813e03c2050c05f16822a9c59e405f96922cec02f80a100ae030c052826b15b21f3c43f888105c22cf2061cb3d0fca2d043bd8b1a8143023c02f8b49167a1cfc050834d00b20f9c4fd810b01862d02050cb3d0e7e21e419e8b3b011e2d2447789af099a017c0978b4b03f602840bb80a504d605fc2ef812704560fea0bbcb49011e2cec02f887911de26bc2668b3d169602842d989890e7e0cf422f8b410aae1dec5be87e50cd60c943ff81770c72170457686b509da0b041b3847684572d2c0fd817f011e23bc2d9898910f2117c39f87e5135e155c3bd8b4b0bbe23bc33583250ffe1eac0bb83cb0c7217042a086b483f7124c5a640a19692023c4778b4b16fa017c00f80a1167a1cfc02f8b410ef616b202fc05f169a1e1c2968b3c82df09d4335405f80be2ffc5a08b3d0fca1cfc0d7404d96760344026405f967a023c5a4887900be0d3402c828902160f7c5a0405f9692023c02f89fa82171cfc3f281ae80bf2cf459d805f079a2d14085822b0b29042e3bd873f0fca1a8202fcb3b011e2d2426f8b4516821dec02f88ef16962df443c89af099a2cf439f833d0fca1dc44bf86150ffe26044c485c1066e155c0bb8aed0d6a13b418a8439098e05bc3ce844b06da07ec143810b054e25aa26fc08f169223bc4d78ada879b2d2c2ef817f1692023c4778b7d10f22cf439f8b3b14ce158426f847101620f32307cb4d0f0e090a304c49908fa2212301c43f0ac1056676c8159169d175e6ab821c8b631cb42c485a9875a3d7a2c1cf530b05166673f87130dc619c21e3ceef078d165e3758f7c8b1f19cc7b7458992721caa2c1c9391edd15ee76f8ef48ad73b7438f45699dba3bd22b3c7010e09002e00587028acb1c04381455b9f661cba108cfb304210b6e7d982da8a873ed439745339f6a0842287cfb505b5069e4b981a712e9137619182750c390e6e04d865a825b0fcc09640fd87362d32075c0fd01d509b62f5826c85070a0c5a143258ef60c9226ac0110a1d118e3048462884b121421244b394be2d0a203c6c916890fae1f58b4287f70fec5a042218442101a173c48105cd11ce34084b484430b342b3412b969611ec59d80d1011e16742f7812b04410d265a6808f11e60d221c7cb4b09be165c26343499696023c2ce8b7d0bde00da06fc9df02e211cc4df8b4505f6037c021834911a50a961c78b4b0bbe11f411089bb095a0a9223bc3cb0869028659d80b106e20282152c4b3104a1d2c39b40379696157c01b42838fca1cfc350414184ea0502115c6090c062cec0688b4b0bbe11743df82a506d6163c3f7874e826f0f2438e405f80be2cf409b84990b9104de59e805f14c61cfc26e8b3d00be1cfc0478283026e28ac1158b3d0e7e1f943bd86a0845711dc3c2847316de189c5a5817f0bbe077c04787e509e609d41e9822a88ef2cf439f87e50d4104de5a08b3d0ef6135202fc05f0506023a02fc47710d211dc047805f0c1a0a0a02fcb4900be003459e405f811e2d045a483bb026e2cec4df805f05350eee5a68af90b3904de047813700be0eec4298867150226bc46343bb88ee194c5a2413796822d242998b3d0e361f941dd808f0efe212c09b453388ee194c5a2452d8fca2c6a09bcb4b091e27d423b405f826e017a294c7fd0d4511de04789fb169108d623b87c904690ce619c8bf2888b23e445741858e7e061213fc537087e09fa163cb4514ce09fa152cb3b04d602c4068845d054a049a136c26d058d04ae59d826b02550c067348b451cfe17fc18043678bde177454f408f811e124c59e427f968a261c1b3423787b62a3a114ce6b1031023e5a6808f090a09fc1148445046e1eda222cb3d0fca2c6a13fcb49011e2d34114860d09e908a60478229169a111459d8b29090a0bfc13f8b4089c31ce42ad43db967620ec67486b884ff138459e422987b609fc5a28b3d011e2d345a484850fca21944c389b704521edc58d43db8a5a111413f8b4d168a023c24283db167a1f9458d43db967602c41358b4d0bc2023c0ef877b0f6e0c9c29481e5062220dc2c3427f968a2d34047827f0c1a219407a8b4884ff2d242968b3b016209ac5a6808f0c1a2d1443285e1088a14cc0ef877b04fe060c0f283230b0e20dc025831101ee0f6a299cb3d0fca2c6a296cb410ef62cf43f28b1a8a1b1b7c54744e18ef61f9458d44d786460b7a22dc60d10ca03d222cc9970da111162228b4d09262cf2222cb39029e2cf45a4898b0d3e15ac222808f090a18343db83fe888b190c47d88f70469))) (q (ReplayFast.packedGroup 6 0x9ea0dcca0103711356104880e82ab3aec1418ed902a912ce16d84111ef608242cb443b94b617cc259429390f226d40c141b9896a06e414943638fc615a4172843a841308247a5424f8df60d8c12744b38d2a178c34c866089630a8c14a8252849f1bec12784888937260c24d41559d760552256c5e10162248a24dc2e3086d124e73f835d0732122e3718818891339fc5aa8326845308a437d41498e52260c24440db9396036c0a4448995260f8c20184878a1e09ea235cf5f07d60eb40bb4437886e11aa23bc37d06e511ae7a5844a857f122c1c382be88c7260c22543d386b21f2c1e9445f9cfe3aec5a48bb717623b9440a859f0dc9114e7bd85a90b2d042e5498589021507ee75d82831db215a44c1844b02ab114c0aa81fa8897160c2d883e3089609ea1b3c9e706cd0a0e73f828282170f7c201810a88a73aec5a48955179a07ee73f81fa8897143c20180df075a3d7c40743278df61b8c19d432186421b8c19344499ef6104221bc93b0e5a0f8c13d850f0412100a21ace6b14a9038e1c380e286cf100c287427386ce2d0a02fc2730bce017a108cf81042110b67c0853281bf3e0406f44119f02162a202cf7f0a65100e7bf80de87ff3d547b443eb9ea61bc21f3ce750ce90ef67c383bc87c73e1c2a143df9f0e156a1eccf8708050f5e5ec856a87a719dc2b543c9879215aa1cccbd90e2d0d7633b871686b319dc38e434996ba15c219dc5fb0cf10c9e2fd8ec686432dac763431f84be1a82096c95302590c663378b3a862f0f4c5a642cf86922d0a143c327169909de4388320822714a45a140eb822603aa136c3d91685003e00784d484af1574231424785ae166211cca0104fa1662110cd570441036637980d88293298c0a441ed8f3613fa0bac01f00362d2c0ba80a2813f26f404f41b9848e296a0c9c40119d106167738b4682c72d343368c110ccd05364eb83d6828b22240b14139803204e20a1cd9f1aae36cc3008b41167a17d42bb401380262cf209ccb4100421ddc5c7851c80272ce40098b430fd2077c58d40fb86922d0a009c013169a16dc07d8b39029e2f5207dc013169a2d2c07d81391682050c5df83c501f6004c5a681430c1a2d2c5408b430e7e2e620a1c1391682004c54d80fa8273173459c40fb9696004c5a68b3f167203ec5a08b4902722a0443c898b16820e6412486f9167614c41e24139969a16dc242809d0c8503ee59c83491685004e59c8013143a2d2206dc1390d9d025e2aa826c80272cfc59d801308b22cf42e68b3880272cf45a58135002612640f68b4b16722d0c59e87e9167605340c28b3f0a6e0bcc2428487091218ec04b8013090a12645a58b4316722bd41ef8b4911e614843cc8286812f11745a4863f168209ac26a820f037202c431b8285095203ec22880970f52075c2f585d5013609dc2a58257151a25bc0a28143063e10dc1ae8b5680272d2c59e813503da2cfc5a18185167a053459c853705e62d242e68b4102ca21a426a828516762d040588b390e7e0fac0458b4b1502277422e87e9131623e443c82390966105419d8bf3064e0c2c3d489a9136a2d6413b81930b4e095c546864b0136104406d801284ef2cec22e82a1054e18ec07d861a83db2ce41f18b4881fb1fe421940db967600041508a430d1a03f41658b4104ee036c22987c2829b2ce41ac8b3f167a1b1c5a1814d0e121cfc18b8b4106762d2c0bf886714ce1cfc2b086570bda0b3c28e80031692267418c81ec86b32cfc5a1835887bf1e6c485866c86b32ce459e87e916760d644e88b3c86b32d2c22c87910e7e1a82052cd9f168236d41d780a485872cec22e8359146e0b0c31d43dd91ee1aa2052c0a5151d0f663cc87450d410f4e306848515dd05ce1fd81730e4906160c28b42879b2d042f6877687973d8454943c3858a177427143bb8a6e1b520c2cb39167a1fa40c2421b95a2086a11ccad104710e9e53c830a8723367c6ab82cd1b4e2cf411082d514b622246cf86c314b6058e1ab816286cf1e443e8435b9db20a545a743498fd21cfc0d7433b83be0ffa194c6a716990c9e566851a864b0e445a642e59b3e20541fa86c50482269c28c42e1839217e2149ce7f14022a0c1498ba714b609041af42b1969a17840ee85b7029e1962152cba90d7a0ac2143c98b11990a0e1e18ec484b317bc2f0852083db0d3c1ec81ec846b2d1441c8a71074d05de7bf8176845f3d542c7422b9cfe0ca414f4209875a11220fdc95508ca20545ad86e483972a4c0e5419f969a2be40cf41cb9efe3d4c7b48176837b2d2c24d81d2833f23cc33341778b12082202dc05b168505c675d830082cf0d6c17241498b1a1532095c58d1201049e59d845d0581049659d8ce910760882003c0071341042e16d827a81e305d427584e281db21544ac88e881bf3e1c2be40c390f21012052c63307ba1ae2050cb4510ce1a22047c439110e10b202fc46b0fd9016e5a4808f014205c44d9805b11de029402f8b3c814b2d340b383bb075612645a080ed0b3a2d142f78537039614e450382cb10f22e0c5248a410cc6052202fcb49014213d4050808f00be016c2428b49018608bc3c4832680bf016c5a480a109ea2d2c242808f014a017a061caa7168102865a480a1011e27ea050cb3b0142023c02d860f169204a43298b4481432d2404789fb1692023c4778b4b16fa) (q (ReplayFast.packedGroup 6 0xea47af85ff056a2d346ef8b430c1a355c1388d9f04de2cf424283170e9a10341db8b411b66077c3d681e3031617bc0898275167633a46b4883b01a2099c32987a7043a2eac09384551cfe39a407783530fae08e421d8b3116923aec1638a01103223bc47b88fb06022d3c09f817106b63b4425b8ed90c52334c5db814305c62f4439486e5078e0fac5f88f4a82572d2459682b5169a183424283b70bde0c1c0ee8b4103c2078c3d681df1692261c59e8b4310ca2cec32987a701de0b1c3458b210256299c56d83f307ca193c454862e81df2cec068812708ba08341df80ef06560a7415943bf92ba02cc0c7827508aa0d9414e81d6860f2d34306840c856b0e045a641d987422d3201dc5ef0bda0efc0e84025889a2cec47280f303ae0cac0e9803b004a2152079c1d901e504c60988928854b1b9c15a4267854a2d2208bc06306da0c1a08ac117022a099a09ec0d50279030600c801f004203021d9c04716990b865a689d30495055e6cf8156840f2b4c02f82e080ef33a42eb40678026024c103807700ce154a0b8cb450bfe39fc7348ed115060f5c0b8416787da059a1cecb450872074c443803f0c2d059e1538166870b10fc533895f16890c7e4828b4c860f14dc03442e58bde017c09c42e18f2220d2161c029131d0a961d98b42812302440b684c684972d3402f824a84932d34487879b0cd906765a083af1b6a367c324826f032a067211bcba70cf62a74245422986a608e20b1cb4d0f22017c47c81628437016c00941cd81060c7a045c08b167907163ee87f9066d042e204810a833b087425540df92761cb41ef80df04f5064e5a587950879047608e801282f709041ab8800828b29c446d82e0819b11945eb408b9b3e2ea40a282a480bf2cf475d819d15ee004c59f805b1b3e377c1898b43011605ec13e835314022fbc0898b3b107617346698ce90722161457c8b4b10f21cfc77d805f1da23d845798ae907922d2455f88f90d223d2c06683ad08da07340e2833d14f610bc006830b1cfe16bc4c38e6b0d4620640c98b4f160e3b6425986e5130611940e5419d9692004c5f78b430116044c59d883b0b9a334c59f805b1bbe33a41c888790e7e367c189817b06a628045798ae911f21a4406681cd038a0cf453d842f001a0c2c73f85af1766261c11440cd96861cfc5798ae917de086a045c5cd10f22d0c045873f067a092457b801300b6367c6ef831302f609f41a98a01046e2cec41d8cd319d20e442c28af91da23aec1e48b49019a191c7a5805f15e62ba45f7819d08ee3b6425982d102162edc2d5821b94260b0c1ce862d066e086a124cddf0026016c6cf831302f60d4c5008237167620ec6698ce9072203340da84731d7503367358e6910ce2bdc00984391686022c5f7873f128e2cfc2f783a3019a278c24c881d087a0bd44bd8b3b024e0cac0eb804107dd08de5f78112833b2d0c39f8bef0572334c08980131bbe1a8c0c9c05b1b3e1eac3d08db31b9608da0bdc1930d75022e0458bef02262cea09ec307033a20aa045cb3f15ee004c0688b430bde1cfc20081270116115a082ca13035d023e049812f0209017e43c8af70026017c0bd8b3f16860b941248b4515462abc1c28b4b011e2fbc0898b3c811f2cec093808708ba023c59e873f0b9204f40458454811f004c5a58591092e023a172c01302f62fbc0688b4316761ff43518b3c849305ec02f8b450026194c59d8401167905ee5598723167e2bdc5a582490026017c59d8087168a2ca4071c17b01c6074a124caaf15662bcc5748bef167a092453d8b430e7e15345a486910c5a0b0e5fe8b42827b24241a5405f8026017c09e8b3b01a2145c5a4413d88022cf202fcb4916862abc02f87491679017e57b8b4b00aa110400985ef15f229d43d681e103c601fc5518aaf070a11f41d58b3b08ba1e9c21882c300322cfc258805f02790b0e53a81e1169611f459f8b4b087a0b0c248413d827a1fba0afced112aa1194172815e88832acc4c389748123024422043178b6e0c5a1f5ca9307d5116e22d83ab081910165aa840488e711cc54e8ba6880b1bec308833a87d7101440783ea889310141f5c44909d50d7e73f8f751eee28e4281851906be2c1c1f5445396963d841d6848687d73b644aa85830b621b9437483eb085a114c13d44eb8a1e09ea0a9c8191da2054a26ac98d08720a42204c409176d016e02d8b3e8447088c08544d3976e042a06fc2db0806135406f445f969613ac269440988be3b9a081c4090205138e1c382a11045056648c846108da1f8c271415382b2054c1ad44e39306042e5a58f61075a042a03dc0b100f5137e02189d4890f203c2028449090d118e76c8f4b079215ec236846282933bec389847307921f8c0a443679db23aec5a48efb079215ec236898309362a4c4aa872d1dca3b9c40a83e312c60d9c13d44d19e960eb4267ced11d763bec239881907920d6c0a4c46d02910d6e7688ebb16921f8c2b4835b0c51038e17880e285c319545e94189969e0dcc15182e082b33aec23088191d762d243f1856902b20622259cafd09a215ea1a8c30306a100166738d571756133c6738b3b0c66001435c44538a1e114c20843639d760d8c5a4446b8b0611ac25944b18bb60aca249ce7f1766124a0abc2e50eba0a8c0ab84b10a1904ae540812a89670ffc39682110966) (ReplayFast.packedGroup 6 0x9ec1de8f7b101e055200ac02500222d045a18791167e004c47c820710f202a45a5847d00922cec2db8b45130e27f456d80d106460b042ee843d002a083440e8a2d030e278c406885702d2158c3458ba0802b2cec00981d708aa23b459e401181522d2c024807f0b6e004c31e85df00aa004404188f910f2012459d801508ba292a00ac0a9169601fc2db8025002618f443c847d1686012400a81d708e20af459e86270e7e03741c28a5080ab2d144fe8129016a2cfa00bc9e30bd22cfa00acb3b00262cfc0258b80802302a45a585df00fe077443c847d1686012459d88f90b6e004c1c386350022261c094807880232d1426a82a1002221e44c58acf00f1004602a80170022005415b806f058607cc4fd82de80ab01543c881cd0156018c1b480ba80ab13542db863d06560154020813107de02ee26689fb09ad01562ef81dd0b6e015203ccb3505bd015602a807880af009402b8b4511f22b6c4378b43167a1ab4460405781522d2c0248b3b00ae0ba41768b3f13f60f5424a84be80af02a45a581e701de02a45a584e301060c3405d804916762cfc02b82c5067d020e0548b4b1686012459d807f0026006402a8791039a01b41678b3c80ab00845a185b71682177c041805481df02a45a5847d168623e403f85b7002618f41c58207168102ee0248467167501b6036837a815300944ee8b3d017901265a18049004a2cf43234049804a01fc1d58b4500262cfc59e873f0b6e012459e873f04e501265a081dd0c7a13d443c840b169611f40bf85df0376151c02480a901de201455d8631112a08fc05d40ef804a0eac0098b3f167a1cfc2058b4b0bbe11f40bf85470bd2139c05dc1dd168a16dc0148625080e0d841fc40a99696075c03486030c41012620b81410d810096012804916862d0459d879102262cf2024c0491691028e02581228093004c59f80251682012443c80a30a2e2d12051cb3f004a2d0402488f910f21a440438b2901c62cf45a58b4306aa1e444ee865d15022c6c18584fc81332554311815e812f0794191858700960144188845080ab077403c809716790096012886910f20a2a012c01301521784242805510d2021c31a894b168a00941968165167d00962428055014621a42f0863512962d1429b8b4913820a4437f84f5029e01fc0548013010e16dc0ee809910f224c4191802502ca2cfa012cb4501621784009831100fa00fc3c980bb004902a659d8869169213d2051c5e1090a015431a838707121a1459f409980aa005400883870fb1025e5a184170f6101fe02d801280f7123c29b834a80b327fc08b403b80e22cf40248b41005201ec0ef809900922d045a1807100f61e643cd8a9103be025c23a8029167a26dc5a488f90756213c01e8b450dfe028c03f8165049a14dc05483a1007600042bc82a90f6a0e7409e803f0ebe215428e805904ea044204ccb3b11da1ea4007c00f08ea18dc04c40a9968607c439e8663044a137c16440a3843601245a08b4300e201ec3cc879b15222d2447c803d0dfe0eac5a281df00522cf40b288e50a6e028c0248b41168601c403d87990f362a445a488f9007a1bfc1d58b4503be11d401481f1002204f401f839d03ae0c6c09c88a30bda15d2051c2c9000227541d087a3164901ee0248b4108ea2cf431880a300e2086c0248b41167a18c403d847500522d2447c82650b96059405489dd00e102a62908259042a03bc1d58047168a23941728537022a004409e813e81472d2c175854f02fe17b434283fb015200c4051413f873a075a08acb450a6e10e40b28475050a0b2431b829681df2d0459d800f01a202c40938172808f0eac02340ad8762032a04cc165001e0264142829d0591026659d80d106560c6203dc04910d22d02024cb4300e2012459e879102250126038804916762d0c59e88ed01a2049c5a481630d66147a024c07104362cf403f80ad10d205940148475012e2d0c3c8863102262cec00780d108ba02c414282a90c6e0c6403d8115027e0bac14e832b095e05b40248217013102b60c78b3b01a22cf403888ed08aa2d0c3c8883b01de36cc02f80ad083e10841c1837f13f22d24342878b0a6e2d140948160815b36cc59e8b3b168601c406888ed08aa20ec077813f032203bc59e8b3b168601c43c880d111da1154093845d00fe017c1798439169214dc59487a711f2148430586670932172c133829d054e1314264816b09ee13ec056426783ae09a40ba419182c22d220c7c07108022cf20b0cddf0436367c6ab8ce9043a1f5c59e87910d4635a45d5843b04e209bc1a98a011cd206d45a288650bfe3b4413e85850ff21ffc7a5805f11f200344b28987036e199c73f817113522b3440c8b5908320e5c37d839f14da132c0c8865519a607fc7738ebb02a62b1414f858106e60b6416886e7054a0f1c235413f9676034459e807111da11545a18791024e017c48289af110a0c542128971027e01c44d7890511060bcc4bf8b45130e2d2209fc13f02522d2209fcb4508722d2429b84a1054e075c0ba885306a21abc1dc85c681df2cf40388b430f22044c59d8653168a1a8c13a80d108ba22f44e8851e80e32cf45a6860d16860ad40778b450ca62cec18b840d1682077c038412b91de2bfc42989af1676058414d86630b8a1ac43fe833312a6063a077c0ef07522d2a077c12b0436)))) (q (q (ReplayFast.packedGroup 6 0x3bc0b0805516760c0c567808d1cfe0a540948e6b045a1c4c00e801b0fe6339c66985d7167a003c6cf80c91aae377c08982d5033a06940528b411b6a35a4541881905f20ebc06b8032811b0234069810081af04f408682a880c33d2c73f85d70606367c6da87d70c9209bc1a98b41075e2ea4541860116ce206437d82d51bbe02946b4803280ab21e40b08329169100c659e801300aa10e40188b41005e007400d89af0e7e0b3c1b48b3b167e0a6c24e87d104a201c433187f10f1a16ec00a81bf000210ac21180d5169611f406b405593f62d22018c03113f62d22018c1dd00aa26bc43c833316922d2c1088b3c805f004c4d7887904be0ce427981af066a2d0459d87fb10062cfc59e802f00c20cf41998b49169623bc0878337069a214c4a48aeb0dba250a017cb3d005e003c5a4402f8026010412f833909e609d40d78b41066a2cec35082f5167a21e40b0826d015200c47a580ef1cfe377c0648ce70c9235a42b68d57175606940ce8bb31b3e140417c8b5505be08a45ba83af1b6a007400d87f3052a2d2c0768b3f02fe01040b2854f169200bc5678129020e04343da40ed806639ac13b81ec81b327ec5a4406180e227ec5a440339cfe2c1c1908b490c462b3c1e984b319a60b4416e84d280632cfc43c81f301b208e45f889e301da2d2c0bf80310a220c74030803303810ce639f8b3c866b004c00e801b00820cac5ba8b49135e21e44778acf09aa13340834333831a24c2194cacf06d227ea192c9af10f225ca00bcb4b00f60d2c238843f002e294218dc1dd0ea2193218cce7f02910ad64a98112842307742db8a8110f227ec39f85cf0bc2045a104c3ff056a0844104859708210c5e0388012852f2fdc5a0427b8fae10ea11bc6fb046e206475e800d1cfd084613d829704210a2e13d828b07bd031606284ac802b005459c431394c60e12052c21b01490bfe242801105fd0c2e2ef8813169902460488012826304c459c408f811e2ce2184c3c512d9037e06f8011086d09561c0801104a90c1e2ec8011093d022e10d808a8607016c00942f9880a122217ac05b00250bbe254862a85d71d6427842e990ce299c52842e595260b26394828b080609ee164827a85bf086c6cf831285b7016c00942d980b6004a164c2db0022143a02ac01100a9003e0078b4c858f0ff45a64071802201c2161c01107d5011e0238b4c80bf017c5a642c18022114a15ac01108910ace0088462856300441b3414980220522157c011099d0a7e00884d0853b004424d4297802210b2145c01107c507ee00881fa850f004422540d981b22d32136c26d16990a16008832884e70044158426980220c92133c38f169909962228b4c84b3004426042498022166a11fc0110dad08e63238b4c844b004434942198022164a10bc0110ba101d60088074842b00441f0420d87562d32103c3e9169907fe008840c83e72cbc5a641ed876a2d320f3c483169907961d58b4c83a30c0c5a64135826a2d320e7c377169906de0db8b4c81af004406b41cb80220aba0ddc01105dd0636008818c832300444fa418f80221b6a0c4ca1d1699061e4e88b4c82e72b045a6416980222b2a0b0ca1f1699057e4fe8b4c828325945a6413f80221c1a091c7b3169900260048b4c822f00442d1411587262d32088cae7169904264f48b4c81df0a2c5a640ed85f22d3206ecacd169902ee5688b4c816b2bc45a640a98f362d32041c8f9169901e64e98b4c80c700441ba405793d62d3202acb4d0c1a1032007c8f913a22d1402a800f001a2cfa007c00f15ea3b442f78011002639ac116856f168227744c983af1b3e0a1c03180551b6a1cfc6ef8e7f150221e45f8830b14b23d2c5328877039e1d043f08419167633a458d841509e620ec058864903be1e6c13a892304de1ec459f8d6904760654122803b0d7628043898efb08f207b43eb8a830b0e334c52d804b055a206458a85010df60d646ab8155160e054c2368ebb0312089c152846a801f39ac008856f168227744c983af1b3e0a1c03180551b6a1cfc6ef80130a422a54251866904921e647a589a5074e003c76880571cfe21dc0e787410fc233a427984191676192413a80b104de2cfc6b481950076116435d8a011df611e40f689751ebe1f5c11c858719a6245c75d891d14b6012c1568ee7096a24641f8850102a611b4209815513060f440e54057801a2cfa007c9dd002209242908799134a0e9c0ef856f1682264c00981d111ca2a5402a828700c61cfc17c80570e822cfc00789fa80c701540098b3f00760a4a02bc337067101564ee80bc8093377c5a18b3d1aae1cfc17a897b03fd00965a585dd097500460088b48802b10e4076401181522d2c23e8b4300922cec47c85b7004a004c43c80111682081c3c881cd167e005407784d5167a1cfc2dc833d0d461fe43ff805513f626bc068825706d225fc047889906960cdc0eb816b0a7614f410c88b507de042401f8309011a074c19a806e80ab377c03f8d9f009233a4324826f004a00445a08b430f221aec1a98a0100ae39fc59f8013002a2cf439f85b919a62cec41d8391176636cc1ed8b1b0fd61a8c3ff87f910f20cf447c84d501de08e40e682071e9602a45a583ad08fa3d8476885dd087a17f4249832b01da03444fe8efb034e39ac23685f710321ca4547833b0fc6260c549840307b2) (q (ReplayFast.packedGroup 6 0x36d443c8b4516922cec1328cd3010600f44c486a50d9639ac1168ed1167a08e419e8f4b167e35a402e86bb1cfe1f5c5d48671150600545a0805d1cfe0ebc673864904de06546da86bb0fae2ea454182391e962d2c2f68b3b04be0cc42798ddf0e82001409c82751006296c54785fd0f5220642448493048a1f8c58382d10642088a00ac015083a03543da84231bbe064c254816b00ce296c6ab81c91032057475d867b08ee0f4c0a98ed905a2042a00acb41167e00bc43c8013168a05840188007167600a459e823916920994365801516962d0459f817f002600bc5a282d90d9621e40b08031000e2cec0148b3d067a11d42f68b4904ca020c01e84991786144c2e78795100a2a140f8803f09b22c0c23782cb094e048c47287410532081c0d98336802b0dc459f8b4108ea2d2c2f68b450d4a005400d801f02da117c11d82fd034606ac0d48b09046500565a58b41167e05fc2f68b450d4a0054019843f0a7a15840a3838c80670b645a2846f006a03a401f854905dd001e0188b4b000e011c0098b491316020c365805f06f20c1433380bb167a00cc43c833d01fa1492023c459167d001e018801301a22d2c0178b451692020c365887902c204c4023805f06f2058c4a283050496199c4ff84990b9602ec238836d00b201a40eb8b3d087e0af40b3833d14a22cfc4f18a85087a174c43b85e7000d011e5a58459167d00ce01d8b3e80632d2c5a4808309862cec01881df06f21efc59f4031805e0b646cf802b00262d145a48083098633a4324826f167620ec43c8ae319a6175c1a9829113120a4c0d38efb169639ac1168ed10e862cfc6b4822108b22cf4156808b00be0c14338866708323aec48b8ee71e9624642368cd316960eb47b08d57033611840ac87e3001a260c549804902ee0554407402f967a00bc0098b3f0076057c5a4402f805e08345a4402f8e7e061c5a58a67058e2cfc017874905d22a1402b8879067a2cec22c803107ca22fc0a08b4880630e545a481cf130e06dc18289a90866284c2a2402f86f2076422c8277167500ae0158129169100ae43c80ef168a00ac0178031000207640e886a5169500c659f802b06f22cf4019803103122d22018c87901de004c5a282d900aa00ac1bc8b4103be0c7c0238b3d009a00ac1bc81df006101365a5800f1691011e0eb88e50b9605445a58175008d00ce59d8b49001e11645a5402f90f203bc0098b45005e1b2c02a802b06f22d0459e80a903be0084153804d169611c41dd805b00c200cc0b58481113a05f42df889b13c60e32030c4750025016e5a5847f056e07bc18989e314a101360078b48808f21e40778013168a0154238802b06f22d040bf80a905ea077c4d7831f12fe1bfc023887901de004c59e813500560de45a080a9009a12041b8404d88ea00ca023c1d7089a23940b681990b9616f42e181c7008e11d45a04047808e120428a81a10a7d011e5a287b503a6221c0f8803f1116098c42a80e50eaa17c2019cb45073a074c48481f104c500be59e887901de004c11c803b167d00ae052824310f203bc00981cd135e0c7c4bf8b3d05b61cfc01585cb171a2c2c18a89711692126403c8111016a2d040948981168a0154046806101a22c6c023885080570c7c0158b3d0e7e0b6c0528243169621e40778013039a26bc18f897f169204a455f8b4500aa00bc06b850900c215cc026402b96820b8459e873f04862d2c43c80ef002607344d7831f12fe1bfc5a0809f12e2092c304894700ae04240158129169100ae5a28b4900662b3c4c083050056016419e8a130389013611e81fc805f05ac16d8243169621e40778013039a013401780d10846035421480d30f6a2cec5a487950252037403783b3015500be5a4804d167a1cfc0528243169607345678abf01ba11ec29b806912b221e40098b4900b62b3c1218b4b039a26bc18f897f0dfe0084505808f02961b3424e8b41167e05fc01785ef00c9037618f80dd10f226bc4bf8981167a1cfc052824316960cf40768a85016a173c528802f09d20c4a076ca131635037606e81110ccd035e0fa81d7089a15cc0fe40a5814a1cfc59e40a590f226bc18f897f048603b45a080a5040212645a5830b103e117c4f185b5059623440d680d70ccd029643c89af063e25fc2e5846902e602945a240ed84862d2c18f82e100be182418a836d168a11a206bcb3d0486035c0ba8b3e81af02d408881b114262c6a052c879135e0c7c4bf8b491302090c5a5836d093211ec1698a3101ba02d459e873f067a284c58d408d8e7e21e44d7831f12fe2d244c0801300b62b3c12181cd009a1bfc2e58b8d16160c540cf8499022202d45a08061011e214458d80479676284c023833c80c31cfc5a5847103ae257c189853714a2278c59f817f04cd013643c80ef002601540948b48805f090c5a5887901de004c0e6831f062a0b6c030802f00aa01340f28b4880c321e44d7897f089a075c05580f30ae6076c5a48acf0d4a038202ac13b005d00ce5a083790b8e24845a44031968205fc1e6402f967e2d240188033002601040178879006203bc0b0805516762b3c04689af063e25fc4c48981167a003c094873f19ce0de459f806103e6190453d8741022901860098d57168239fc14a8e6b045a1c4c669801d00361fcc02080c901ae0182019cabf1e96004c020802f10f2) (ReplayFast.packedGroup 6 0x17401d89fb169100ee59e8b3f1bbe01fc6cf8b4909ea33a4324826f00261cfc0ef82b919a6175c1a98a01045207746d98b4110f20cf47358b451cfe3bec01e83db0076136c0c18293135217dc02a405d969227ec10b814f1e960eb459e8ddf00fe367c5a484f519d219241378013167620ec66985d706a628041148ebb1da239ac5a28e7f1df6355c1c88a89103212d40a983c913060b44143858903f6055c1458db3080601441e5403b9da22d1423e838b1e96377c2ee8e6b075a3d8421e803b00060a7a01dce6b045a3bec58a8253151e00ea02dce7f00fe367c5a48f6108fa0eb47a585ff0bba2c540908ed11686377c27a8057167633a459f82df03ba116421e803d0d7636cc129835304fa1f5c5d481491d7500ee33881b510320cec1ae803a80b33b4414783211db2033202bc94b042d014601a8bf1090a0924028894b1689014602b8035090a19f4321801308860a444c3807f0b6e121422781dd039604fc01383870c0e005403d813100fa03cc1738527049900d603f83af002600cc77d8d9f1cfe0cbc06d80bd10f213d45a28e6b1e9612640c1828919d208b433e8293001226a476886491aae190c064829504de2a2410e87131bbe3aec34a834900a206e440c83c9169e11b476c82b303f625542808523000d00ce02b811f02321aac59c8879030600cc0048035167d00ce019811f023212f45a288790e7e0cf41498231001e1aac02b84f51cd623ec148898113122d046d985f700fe367c669850704de2ce441d8ce90bae0d4c3eb822d0a0a27ec14988791df61ae40188044806b012c01a40459cfe01fc6cf850704de175c1a987d717522a0c7688f4b1bbe001c02240559cfe01fc6cf850704de175c1a987d717522a0c7688f4b1bbe001c022ca8f0a46124c244846d03f500ce00784f519d223ec14889811312047c08c84bd168a1aac6698b39088607dc02b8efb00fe367c43c8bf113f61cfc1498183088e0c8c24285b700aa01fc2db8485168a07740048033047e18f400c8045002a14ac17381ba80ab2d046d981af167e35a43f08b2901c60ab41ed82bb1ebe016473f8e6b1bbe2ce441d8cd300fe0e4440c8d9f0a0e09bc2eb835314022a0c1148f4b168a113c303824f07a6054c23689830e520b0c73f8e6b1032377c7688b4500fe015475d815680b307fc112816905e20a841c38a4305562824250868d065607ac0f480a70159015e27a8b3a80ab3b440aa40518c86334c6ab82cd167a2ce46ef807f1b3e296c02881250972016200acb430026005400e8008802b01fc5a18bcb04920e1c2db82190026005459e805500ae059459f405783a607c415a805680b32d0c07a887b0569015e2db821903ba239459d832b00ae059459f405796762cfc1358364802b01fc6cf8057169201643218cd30a0e09bc75d80131da23d7c5a581dd1bbe3bec00088750eda12e47a58b3b19d216dc472883b010e175c114835314020e4425a83c908da005403f8013179601542db81dd01e605ac109852b0d0500560e9807d002a2dd402e8e7f003a0084151805a80bb0cac3ad8b35041e2cfa00ac07f0eda16dc0ee88e51e9621d40008efb1cfe03041228015003a016e1fa8b310fc61ca44c182c312aa3b645908434802b16dc0ee80c111ca005459d832b03a601f401c8103008901665a48bcb0cf9015e5a488ef064901565a489fb00fe3aec6cf83af1b6a159c5a184f519d2192413781951bbe28041238b3b10f22d2c5e58efb1da2004c41d8b3d1aae255c10e8f4b00a209cc33e84b519a60f2435c846d151e0a0c259898316ee00467af8a930e5a3aec1418b4b1df62d147358155058600441af4051968236d433f404d9aae2cf4166857f04f500ee236803a808f09f42ff8712807b377c0ef807f00262cf4089873f05722cec6748cd310760e42011c983004500ee4e382c8806b0c8c4db8b80801300245a44029854a008e16882e48013001400b801f09ea002424c81dd0b6e178408b4009967e005c00f89b710f2001403f800906722d2c061831703062d2200bc005167e2d240118029135e04a40388035168a01c443c8021093200ec3658b3d0422005a01ac879000a1b2c19980c31695008e59f80050bc200d41c08023000a00d42f081dd0836063a011c03d0046126418482f6807b01c436580c3004900ee24c89cb1696177c0bf86210b421cfc59e4035800a17847688b4907ea0b7c59f8879054601fc1d781dd1b3e3bec0c184f5064603dc59d8ce917fe2e044a5814f071220ec058826b0d7639fc0288e6b1d76334c05c803506a60c4411682210a0a2ea448c8a83174e1f8c4c182e305fe00ec73f8ed105460ebc6ef8a5b10322d3c76c895501be3d7c365896709d20af42d08be0807712343658073004900d64d78096806714dc0028485054e132405f85b7091a008425082f3065a036453b40319bbe296a017c4a5087e298c153848c805729445b785cf0b4900a64fd8b48803f0ce4002807f089a2cec00a825f018900260ee85b704d201d44728008802b077437a4009804e075a003c73f067a0412002cb49000a003c59e400580262d2404186cb10f200c40038b3b136e00f44c0800506f20c143fe81e700122cf459f8a1300760cf2002c0310026001401d8b3e800b00ac0098031005e0b645a08475169617b41d78d9f000e339c324826f032a))) (q (q (ReplayFast.packedGroup 6 0x2d144328b49130e16dc6e4824106ae07a413f834f061d006e00189b70102138418d4019968a0004006812102e1005e5a1800300a200cc32183dd1681003e10d8d9f0099000e5a180030001001e39682088007004c0388b3e800300045a580030009000659e800f0b6e02f424c8007167a0b646cf8d5704e209bc6b48001019215b41a980bd13be21e426d84a504f21cfc19e801f001e000c7af8b3f00260084735822d1e962d2475d801700261cfc4a2887900422d1421c81af0b9a1d641b48b3b04a22c9a00bc4f5052627ec0c18b3b19d23b4419189a900962eac5c085f70d2a022c6d980310ce218cc23082b108ee377c5474007968207740138b3f001e2d2400e8034800321e459e873f00422d14540844709b60cf400f800f00063d7c16c8d690002001c12280131cd608b46cf8d5704e209bc7a58b4903ae2cc400b83f5054e00bc5a08db3005600643eb80c706a6179475d801b168202f44ef800f00422d145a4801313f61914095401b9da2006c27a829303062cec67489a9010e2eac2fb836f011600c418c401b90f216dc4438381084e078c10a4007967a008c0168b3d05b2007c0b68023001e16dc009863d16821cfc4a28b9f004239ac5a2822d134e367c6ab827104de02dc6b4856d06a636cc3eb8ba90ce2000c7af8b3f0002006c5988f4b169221e405e82790932277c5108091098e0a840ef803d000e078436688ad012a3aec0e987d10092377c0da8cd30eae026c23081f1167633a41be812d0b8e0f4c10f883b00fa0e6c01480b3051900a61f3837d064e2d2473f822b02a60c84014402d894a21e2011cb4b00060012010c02d000a000c5a5401f967a21e4002817900062d2a00bc0010026005c0eb40199aae2cf416685cd19a500060028d5704e20004674821d0cbe2cec59e873f129e2d24009801f0436367c4448353000600645a58db3005a1f5c5a28e6b175208b43388031004221e44a280371df627ec0c182931352008c2dc8cd30c02011201bc12f01a216e44ac40239676086c15f85b9128a01b2010cb3d000a000c5a58230803f2d0400cc0010042006400f80128003001400080031695000659e80230e7e00040ef87d08003000459e80230ffa003c16c85b70026024c39f88f109e500060118b3d0e7e00040ef87d0800305ac01187fd001e00b416c85b70026024c01b8b4508722cf439f8381011203ec01c806b01c203fc2778001008609443c682fa80731cfc4a24023801e008c59f4037969213d2007cb49001e2cf2016c32f1679009e2f0811680472d040ee85e1027100765a4801309ea2ffa004c3c90f9604da001cb3d000606345a085b71686004c23e873f0b9a002421c8879167e007459d80d10262095c2ee825504b2049c08b803f08e20fbc011873f1289008e08081eb098e2fc42d0881d023900765a187fd0316177408b400980062d0c39f8b4514ce2f1c4f1832f1692261c437818d168217342db801308fa17740c8830704aa045c00e841b0856103c0ef81e303c22cec5428b3f024e10f440e811d12ba075c42a80b3007200b402181bd04ea05bc317818103860f02001cb430012000c59e8b49168a261c43783a3118225da00ecb490aa21f440ef80628013177400182c500fe11f415f8023001200740ef81dd03c607845b28b4316820dbc36587d11676119c0368053167e157c0788534803b2cf400e873f168500760018037003a006c03f8217126600245a48013004e0a140fc84f9167e12545a18879017a13d407389df167609840c1832b08b2230c0d782eb0b7607544a984ef07362cfc13a80b30145009e59f800305da00dc00e801b08fa04fc10b8027058a2d242af804f10f2098201bc07f0b6e002423e813f042e009c0018471006e05b410280850786157c59f403788fa04fc10b802703ae11c459e83130006177459f8037168621e4252402780fe009a004c47d00122d0c365825f1159002609f82171266004c03f825d04b62dd42ee80030b6e00245a186cb04be22b2004c00906820d141a18347007614fc5a080f90c7a080c272830d07ee03aa004cb430d96097c0d7801300062d04004888306662cfc5ff89b680132d040098b43169221e45bb89750dfe1de4020800880772d0c365825f035d008e0038217029d001e5a186cb03be0ae459e40039692001c4c3887916861b2c0018a61107205345bf84bd0306229c3934003967a00ec03f847d07163d2c5a180130d96367c5a484f519d219241378b3b1076001c0908e7f1df60eb4197805700b63d8459f8d6903be07746ef800308b21aec15c8047007a0d4c66985591766050c5aa832707a60d6c011403b80fe367c5a48b4309ea33a4324826f0aca2cec0038121130e21e473f83ad1cd201546ac832f014205ec01d8f61167e3d2c02b84590d7602bc01e835305ae19c415740559cd201fc6cf8b49168613d4674864904de159459d8007024217fc73f83ad043a0d4c3858713167a0cbc0508f61167e116401d8f4b00ae156401e82ae80770e8c533887916920a044538182800f2d0c0098e6b045a21e473f807f1b3e3bec5a484f50d962cec674883b0c9209bc01d8b6f167e2a045428a7b167a1aec7b0835313f63b4422c81830b9a26a436c8ddf035e334c003871314021fac1108523150617dc52d839910321bec3f1829d12aa3b645a78eba8077) (ReplayFast.packedGroup 4 0xbfc6d98b41107639fc75d8f4b1df6005c0198cd315120e4425a800908da21e454086cb002a3b44149869d035e26a43f087eb05761ca4008898716ee17fc533890106c60fcc4c1811b058635a445481430e4e0a0c488818480233d7c3948ed11d7612d473f8b491e96000c03f8efb1cd620640a989830586055c008401b83fe21e4112816905560e1c15082f114861a341d8816d03d607a419583cf0196060c55c892709b900560018288801f2d2400184f480172d0c5a28b490002002c00a800d167d002e0018b4909ea00747688ebb168a007c2ff800f1cd239fc40c8b4f1db2006c6698507000601fc6cf826f0016377c1d287131b662d244c38f4b1df601dc1a98a01060205c40a9846d130600840018ddf16923aec03f8efb0132355c54440218b0616c41608a8100662c7c1f989e10236056c0cb8604802b000c11f81dd00ae005200fc0011692003459f401d80062d145a481208037000413985cd1681003e5a28b49003a003c6698b4300021fa400d845a801f00745a28b49000616dc0078b430002121404e8ab4801f36cc5a08ddf1ad2003a00ec01f16862d2400e800d167d00760098b3b107633a45a28b49000601fc6ef801d00ae2d2c00b8cd30721007e0008b42803b377c674807f1b3e07746d9801d14b61aec3eb401d890a)) (q (ReplayFast.packedGroup 3 0x377c6b4800b0012004411a8b3b107633a403f8cd30722367c16f86bb06a6280473f8e69168a04842ff8a83046e054c4c1822900320b8c40c8879130e05140bd8db307b62a3c02c800714e220e434388d51da204cc00780250416355c1134011968600040058b3b001200445f88b4a801f00243b6800e80232cfc594808701c5003e59f800300020034004803300a20a5a005c00309e9001e004822f000e2fc47b04009967a00240008b4280132cfc5a1848500162d2400185b70026003c59d8b290036377c001807f1b3e003c674864904de002c0098b3b1652355c10e835314022d245a1800d0452021c0718f5f1696) (ReplayFast.packedGroup 1 0x168600145a48013167a2d0c000848500162cec59f887900222d144c380030cfa08fc17f8b35019e0daa001c0031686000459f800d1df6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040000400000000000020009000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040000400000000000020009000000420100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040000400000000000020009000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 101, 154, 174, 207, 219, 235, 250] 0x400080008008000000040000400000000000020009000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
