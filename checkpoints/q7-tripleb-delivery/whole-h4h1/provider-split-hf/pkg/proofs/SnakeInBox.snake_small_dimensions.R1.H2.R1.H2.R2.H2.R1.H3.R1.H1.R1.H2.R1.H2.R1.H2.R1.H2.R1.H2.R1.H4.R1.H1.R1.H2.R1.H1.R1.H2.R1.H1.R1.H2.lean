import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6789f)) (.fork (leaf 0x104a07) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbbd702de)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1622a452889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c828)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128820)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcad8e240)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6604c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101f7)) (.fork (leaf 0x1171a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xeb5cf252)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd259d338)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdcdb224a)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbfd782ee)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12d8aa)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xced96242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x420740c815)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12789e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xeedd63aa)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd5da4346)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdbdb024a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbdd742e6)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da39462865)) (.fork (leaf 0x10e18d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe65c5388)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1025fd260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe05b9370)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f80e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x73066)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xfc5f13e0)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd45a1246)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x106a0b) (leaf 0x132834)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12681c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11e80c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10f1a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe95cb252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4581b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd0d9a244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1318b2)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba354668c5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x120810)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023f4768bd)) (.fork (leaf 0x15229c52889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf0dda256)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d418)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12589a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbcd722e2)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf3de0258)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe5dc4250)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdfdb836e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc4581300)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x6d05a)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11018f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102151) (leaf 0x11a804)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12a8a4)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1181ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123816)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x620bc1682b)) (.fork (leaf 0x1722d452895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdd5b324a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xf7de825a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x129822)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122814)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x103e00260)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc7d8830e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8ed)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12b8a6)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1be2844f89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x124818)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdc5b124a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11d88a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11218d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe6dc638a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x19626c45883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc658523e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb5d64234)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xee5d5254)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdedb624c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c718c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1131a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xea5cd252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c244)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x115623444))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1141b9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb9d6c236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf1ddc256)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd8daa248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e41a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x114a27)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142854))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12581a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbc5712e0)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1288a0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc54839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb355f2bc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12a824)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc05792f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x1762b45588b) (leaf 0x14a864))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf75e725a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac728e3)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc838e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xcf597242)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1035ff3fc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc758730c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12b826)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d88f) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd65a5348)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f861) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdbdb035e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da39452865)) (.fork (leaf 0x10f18d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f88e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x79072)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14224447889) (leaf 0x139842))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb5563234)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeddd4254)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12689c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5a034)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xf95eb25a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb155b2b4)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1111a5) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe9dcc252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd159b244)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x105603262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1101b9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x120890)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf15db256)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd85a9248)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e264)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdb5af24a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbd5732e4)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf45e1258)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1da3ac668cb)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe65c5250)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x101dfc260)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x72064)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xfbdf03de)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11318f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x109151) (leaf 0xb4561234)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xecdd2254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x123896)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xf85e925a)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1298a2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122894)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc8589310)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1101a7) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf05d9256)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x124898)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 6 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdc5b1360)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbf57723a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11518d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe75c738c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xce595242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x1962ac45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12781e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x114197) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12f82e)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x14224446889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb6565234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xee5d53a8)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdf5b724c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xfadee25c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1161a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xeadce252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3946686d)) (.fork (leaf 0x13a2544681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c336)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xda19416825)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe45c124e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf25dd256)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd95ab248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x102a03) (leaf 0x133836)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4035892d134511ce4ce89530c0d11c6154854b0a8911be4cc856b0b8911b6154854b0b221512234c4690d1511ae14a829104c9054e0a9899888d318ac231c6290895114e3318669136d113e39d8a410e7d1136418883304c5112e3a5874504cd11262748994886f1f1421b4447934a0b64160444588521e9c21bc7c904cd10ce276899480d701ac2f6418f933a0f8c03e818e885f0f8c1dd442d8ece1dac131442b85b22652214c9a30f4608643d3442780d2031a1cac9a504120e52125c24b04a20992212ce351c890e0e1c18c7688470e0c63a4421870631ca20fc38318e110761c18c6e85c70b8c5c6441b85c62e2a20cc2e31711105e1718b86882b0b8c5c242f785ee2dfa209c2f716f9104617b8b7a881f0bdc5bc440d85ee2dda17ec2fd16c1102e17e8b5e880f0bf45ae440585fa2d6a200c2fd16b10fc60058b5087df0dcc57f43ed86e62bf21f5c37315f50fa61b98af887c30bec56e431186222b321d7c31115950d061a08abe86f30d0455e42f5955e0de417a8aa0874f0de454e43a3931e155a1cfc99308c507964c881e481ff263407f439b85b626921ccc9a9129e0e5e3638870872b0b4416043938a5214ac4db4391934e1aac4418852870b32243648c8a870731ac0008c6c829f053c4cc438180d201921bac835106e098a1a7cad515ae0bfe24a899a80ff12ac03f899c85fb2d541548b5685ef2dcc5ba8109821215c44d44109933204244ce857313510b9e5b189e116c90b8e5c082ad17050b86269899e85932d0c5a08b1913ba2c6a005c00b165e2cfa005c38105c60dcc580836515e60d3c571831115a60bfc17082e705ee0bf4164800b1c863904531400b801629c2164c2c914fd0bf617e8a8885ef0bdc54b42e785ce2a9a170c2e1156d0bfe17f8ac485c70dcc1b282fb06220d0458a8b17160a2bfc5778af115ce2b7c5668abf06ea0bd41718a9f15422a6c54780f515190dd6557837515550e061b9836505f62cac5968b1916360dec5888aff15e22b7456a89d515ad0dee58d8b191606276c582437986f22a2c1378a8c86f30b8c547437589fe265a1b9caf505562bda1b2c2fb069e2b8217dc36506e60bec17a82e315622acc5558a9f15422a6c54780f115190dce1a08ac086cb0c44567434f869e0d0417f8ac2869f0c4456843419572000c55d4311958e0a0456442ff85c20bec55a42e185ce0b8455242e785ee0b9c54a42f785fa0bdc54342fd85fa0bfc7208e3f14c10bfe0058a6e85fb0b2453e42fb85c20bd455142e185ce0b8454942e785ee0b9c54242f785ee0bec71f8e3d14bd0bee0058a6c85ef0b2453d42f585c20b8c54842e185ce0b8454142e785ce0bd471e8e3b14b90bd60058a6a85cf0b2453c42e385c22a0417182e71c7238dc52c42e78016299a171c2c914e90b8617082e31c7638e452d42e3801629a2170ca7705932644539400b931a2992004c009141e002a15ec009141a002a15ac0091416002a159c0091412002a157c009140a002a003c00913e2002a002c005138e001a156c005138a001a155c0051386001a001c0051382001a000c001137e000a154c001137a000a140c0011376000a137c0011372000a133c993131e26ca132c991131a26c2131c98f132626ba12fc98d132226b212dc00b13120022127c00b130e0022126c00b130a0022124c00b13060022123c00b1302002211dc97d001508de4b5800a846b25a4005423392ca002a118c90b001508b6483800a845324140054227901e002a112c80b0015088e404800a8443201c005421f8db6001a10ec6d9000d086e36b800684331b54003420d8d9e001a0fec6cd000d07ee365800683f31a6400141f78d2e000a0fac695000507ce349800283e31a3c00141ef8d0e002a0f6c685001507ae341800a83d3162400341dd8b0a001a0ecc583000d075e2c08006837b15fc00341bb8afa001a0dcc57b000d06de2bc80068367150c00141ad8a82000a0d5c53f0005067e2618006833313040034197897e001a0c8c4bd000d062625d8006830312e4003417f896e001a0bdc4b5000d05362598006829312c4003414788fe000a0a2c47d000504d623d8002826711e4003412d88ee001a08bc475000d04562398006822711c4003411188de001a087c46b000d04362348006821710ac00140f5884e000a078c425000503be0038423000903b60038421000903ae003841f000903a6003841d0009039e003841b0009039600384190009038e00184170001038600184150001037e0018413000103160018411000102ae001840f00010256001840d0001024e202800881230fbc004408f87da0022046c3eb0011022e1cd800881130e640044087872e0022042c2ff0011020e0fd8004810307dc002407583ea0012039c1ef000901c60f6800480c706f40004061836e000202fc11500090176089800480b3043c002405781e2000202ac0ed0001014e075800080a30394000404f81260012026c0910009012e04680048077021c002402f810a0012016c05d000100ae02c80048053015c002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x144c4cb450d8a1a265a324c64f133d143e2878996881319244cf44078c8a267a1f5c00908110d0620383eb16962d34164876307d62d2c1648b4116862d342908b31166a2c7c1a08b0305c22c123b1c995165e2cd458f83410ec32c0c582809b813626921f5cb2f07d51d7e4cf8647146e192a3adc9ab12a218f23acc9950cb2124c2244757933204140ad81588ba32f0c2e88bc488f711ec4d34755860e097a3a8c7d70fba26da3a7c8f30e7f22fc52388b68dab1b5455643eb87d62ce21e8c3d11c111ce61e88e06869f0d3c56c46c98d922ba22eec1630bba266239ac9a30d5e1fb43d14431916e22ec2d587070861171e2e389988e63266c30b85f08e5f268c16f86af0f551cae6f188f51bc9094e66e825319bd1ca615584910fc21312393cc150c36305a392cd2d0f9634ba391c5db02e6099c377c00504c91bb662883e1189d1b6e6118c25182a305c60489ef18011b6666e874d19bd1b5e3ec89b68d6b01fc03e86078c0e267215fc9a5057e2764163467d8cf21912304c8ff1351118623089968b43268c23589a305a209e22ccc44b0d6a099a0abc157133113c64938923136d136e16189fd057d11ce47c8625116d0bbe4d282cb05de0b1a1f8c99d095211ca1f6c38d023e0da21f0c99f0cfa265a1bdc9990ade17121b9c5a50b4e098a1b2c26f08610bf62d0859904c50bee37088cd0e410bde4cd85f5145e17c2173c99b125615342f6406380ae018c12f42e3933a159c30a8608851f0a4c14789b480170b9c36b82e305ee0c445b882fd07da0f8400582fb06ca0dcc5a88b5306f60fc45828b0316862d0456a8ad7013a136c4ca43f195ba2bc41f88b0516862b9c278899687e32bfc5768afd16262c9c5978b3a87c30f8458683f105922c8a1f6c3f105920fb45938b3d00162d4a36bc5a917350b9e5d68bab0dae0b9c5ce46d786222db4209841b081716a45cc431188161b5c1f58b3d06220fb459446d7969e0fac5978b3887d70c445928b2306f60d0617a8b0886230bd41f08b0e85eb0fac36b86d906220d0436a82f48db30d3c56d46d78d922baa36ac9971552118455546d398ba001c62f46d1992e001464c46cf994a1b9465346cd932e359c4018d68896b376446b8dda87a30f4470286371c050f464d384b51c0a0f4470144b5896a26aa365ce25057a389a1f7ce2d001238ba1f6c3e116260fbc364836515dd0f861f686cb069e0f82365c6c915d90d3e56a899b15ae0d3c03789948b532e3c4cf85a917210e161c289a88d932b9403f8ae68d73335c6758ced19ba337c6688a0319911ade15582648d6b1aa439046a18fd21f8c4db469f87a2243c1e146998c2e185422546978002081c34b46918e6e1d0422a869104ce1d444db46918e9e1a4234bc1c9037d1a5645f8a49117116462f9899a85b7265416d82d10b221122349cdb9067a36ea348c75504cd1a3e3b7848909011a3627c84488d131b8446688bc8d0f266447c846f0d121b0c34346898c4a1cda343c46f04c51a164cd892d0bdd04ce4cc85c9037204cc13346839346199452687a88d03269c4298a3d10a919de4cb817f03321432334c2610c56125a332c7a1134506e64cc85c503721722130c62f0c66112a12cc26104b20992331c07b04c918fe6968d2f0ac21f7c4d1463d9356245c526891c87a30f4431b89a687830f044d5463b9356253c414891680e70a1403982888c7320844118262836f26640db81d70b8d18de49f899a8c5b265c287861d0c4f146c13344eb89d62652312c6eb0dda098a311c30f061a097a310c803132d187e4d187a7147a1ea230ec9970a1e053428546118f46268a307c3cf06060f12301c84f134d18066dc88871b7517fe3ed87e104cd022600181710112016a2fec8cd0dce22e22e2c5c5133117ee60a81a3182d17e670583e71c1912d67018e05096a24bc4d145eb8ade26a22f3c99f0cea192a2efc9e302a916d6265864a8b6726a435f84d3111222344db45af8956245a2d5c82d1056098a2c8c48f134516365e48bdc8b1314742c3c51f0a55161624e860a8b07285c28a4581933e162c327457f8f56268a2bec6c711fa11f22bdc1f103ee1c621a1c343136915e643a8a4110f115763af855c8ae737b41598dee89b3099c35f84d908f915c618183c28ac334b414b8d2e8abf36e46dd8893112a099a2aec51f1029156e13386a90f55155e15f89a48a87163445e407f80fe265a2a0ccff1a2914fe6ba82af1aed14f647c88c28a67383c299453b857e269229cc60f133914de18183bc896712cc70c45338966385a25bc4b7134514be440887f136d14ae4a68947136d14a61e783c289db21dc4d444d985e226920edc1db09b113a630a860e89bb253433d897e89b31acc4d344d3935221cc52b88768987131c24044c1879e0efa25fc54f04cd12f63fa84bb8582269225cc303134d12de13a89f704ed08660c88218896b380c1eb8e048967384c15a8e1489571dcc25544b18ada26a224ac49513290e664d48829073112ae3b8826282b305644cc449f832e0764133449b857e269224bc7470e9226da24ac4e5144a138a23fc6c91351086610c8266833730540cd8c1688fb1ce4522873688f71abc494884e88f3267c2ca864c888b11144d1447791aa163447c84758dc222ea1f9c2b507e508161df89aa83ff08140ff825e80df01bc24b89a280d7) (ReplayFast.packedGroup 6 0x267c2c586570c9903264ca80cf13a60322364cdbd0d9120466cb8daa883f36246ae841e901f34cc6a3480d9a12348a405cd091a3920266718cf6900f0e14666480599723332369ccb919a51b3e36986ce9007306c61747f7983630d23f8c55d18091f765f78c048e5f2fbc6054415882a2f72200c40117751bb65d08bba8da310045da46cd97422ed2365c6cd0d96204c6c546cd8d9a3662365c6cb083e20446af46cb8c8a203c6a446458c8a203469a4645883a202c68f441d883a2024685441d881e201c67c440f875e1bb467243af870a1b446674385870a0ebc207841d19010e161c28cba875f19141d78805188d19162d48803186116a62bb87f7183915de2ae87f1180d15762ae87dd17e1157620a872f17bd105620685a9179510362008415176d0e061408380880310342008ba2855f1f9c157855c8ae7267c2cd867909ae19122a2c597103a0aa42b5854d0a89130e3b984870502129426144679206119a25ac97312c111964b9857687ff25cc232410187fe040217ac2f5108d0de617a8b3506f21b2c5a4440d85ea10342b98b3687a312d41e84841896a210241ec83d108123266db8dc8916336d46e448ad9b6e371a453cdb51b8d22366c88da4911336446d148879aa6108a43dcd2b1a8121e66948d4090ef34ac69f48759a5234fa439ccff1a2d21c666c8cee90d3336c677486799b633c242ec41919890e0e61d838290af30f41c148559826309a429cc11184d21466098c28909f2f945fd484d97ce2ff2005c00b17ad21260058bd4908f2cd420642f5908e0bd45854847960e2c821f7ce1d07dd106e70d83ee88273874710440b9c363882188c311177d0e9e1888bbc80170c440058bc086830e9c5d24311908e102c20d841306820c445b74847874e2ea2422c3a7174d0fbe70f83ee8967384425943d19c020f42420cdff07a11ce66fe8738907f37ec39c44b59bae12d241ecdd509691b566e986d49067374436a46c99b9e1b2240acdcd0d911b364098d868847359421144219ac6108229fcd610a7e1b346b7453f8a7e35f2409c8111026356c3668d6a902714fc6bc48119a8a203e698880d9a36202e683880999ea201e67086ed99961b461c28cb68833321c20c4417990a105a208cc8308211b3e63f840e870b107436786d118fa0e1464646d18da2326a367c6cf19510e0e6268382880b312c20243e998920fa2369cc45075d1076402841d0da6310c3768c528da71b4c6304805985a200e60c87f798061fc65f687dd97b61cbe5e385a9976610562008b9e881b2d1c1bc44018d9616a420a840d16ce2d1420045a98b522e4a365cb330ae72c1c58e434f95360d3a212ca99069d0fbe21283ef0d9638aa1f7c3ef1c65109621285730d9638a22b9c3ef1c6112d62b98deb096a37822b9c5731be91b5636a8de9096a377a36ac5731be51b263648de7096a3772364c5731be1108e21186cd1ae5108e29f8d80884310843668d70884314fc6bf441f883e1b346b6441f8a7e35ea20cc419083e0e1464a441f8da2328a20cc6cf1961105e20b8419070a324a20cc6d11941105e3678cae8823104420b83851921105e3688c9e88231b3c656440f881e10441c28c8e88231b4464e440f8d9e32aa1c1c383081e1bb462d440f8da631a2202c423080a1bb462c44058da6319a1f4c42107d21bb462b43e98da631921d7c41f075e1bb462a43af8da6318a1d3c3a708320d045b58410874f16a45cb437986f2105c207840516d10de62d48b94869f0fa4364834f075e0de41d386d48aab15544cd46d79006265a234c00708d116d61f085b481e70aa4093810701e518fe6968d2f0c7e1b5a242c2d50e5d1206140848509010af615e897a88eb235423a46218c420b0a347c2810d1d131e14084c70d1d15c64d583cf0ae1130626089aa80cb0a0403e80648fab0abc3eb88148fa30a0403480648f971ff44cb4723900614ea26ec2810985002600484dc8beb17540b68b431682149c290872301a62652273c99509ce286c21945f3933617d450e85f2898b124415586330fba13121dfc3bf1355193e327899e8b9317244cc43bb877626aa1e1c3c313551836306899c8be317c44cd45ef8bde266a305c60b13391a2e003868a84e309c44d1469b80021a6a159c2b312191f1642889a68f8721ec4d447b9856a25ba36ec0050db91ed643889a88f6721e44d44403857a100a065c0cb13290b1e16389a48f570b144d247a985862692272c4e51329138e27189948f4f139c4ca464b8c96267a323c647133d1e9615584c48f471ea44d147a18f4a268a2bac109132615d20dfc001037d12b603f899309591e763d389a28f370abc40a43338666269a3ccc2a901e509ce13989a284eb09d44d1427984f2268a180c2af060109de13b89a28f2f0a0403240cf819e2652063c0c7132903260648994819b03344ca403184de00c20aac15513310ce619c89a686630cc44d34337866e269a19ac335134d04661568118873b0acc1ce415182a2266202dc00300b51e4e15485448327064c4ce4195832a26720dac00703691e4642989a68f1b21544d3478b90ae269a3bfc2bd12f51dee48e89aa8ef300244bf4777922e26aa326c64d133d17b62f6899a8eeb21344d34771923626aa3b2c91913550ef61de89aa8a2314444cb47638502120228ac515132d142e28589968a27))) (q (q (ReplayFast.packedGroup 6 0x266a561c2070416097a161c9a505aa0b0a560c99d12a215bc3064abf93460b5425b44db89b626923b0cb430a422d02266cb03160a1d842668994957b268c682856114552aee40c89630f19227e6dc889f1b752ae64d282d505892ade2128db314fe23244208833156b12cc41f853315492ace04b8826956326a447887b50d862aba17ac67505e92abe5558aad86e622da555c6df0dc6098a554c9a504120b641604a7785e20a12424c8cd1181002e3958849001629bc5d7400b874e002a51ecd83130a3612395cb630e562d8c07e8b648e57269c2aa8b64884b1cac4d4434f869e29dc4ca8443084928ce51989a3147928de6ac8d57146e2a9e3fa8994954b388c1f749c39386268a450c91512261ed244fc8a1113e099a48cc15b12312a8e53880dd04c92a864a88829123d1aee34e86bb0d352a7e352860293e727cc4cc446d84c616ac2b6846c953b02d40588270894312844ce4a9b806a00c24fdc9fb134903d607a80f10a152a664ca851b087e271450cca190f4d2a5e28e851f136d27164e2899485ff0bfc24984b6952b265c13384550c5904ce4cc88f908be0bf40994045932e146424e8510806700cc022803095270bc436b844b143e25da541c99d135220a44a888f10ace2a0c3d94a918e3e1c8422188d70271286e17888f914350af646882bc951f23e422f873683b317b40ec85f0839b269c0e68603119900de01b803080f31b0c131406780f2019a546c3d915170f1c1e245258a4a148c4db4a89934a0844543c2f1057d27c667d8d131a4a27c2542c99d12a226b250aca150e4101de03b8066950707a430645cd8b9a099a540cdb31192277453fcdc51b4e36b20a4c1810292143253ecdad1b7d28ae6868d211a6d16164cd85ef145617c21bcc99d08961a642c242f58946181a164c2f505920de253dc92b133529e603688e094ef1094020834e94eb32f46684a7391661d92538c9a300da0a5425b4a6f9786058c5e24a6d9a5a0a9c6974a6b84ca2384534c039028128261ba8a0894cf366c6d64a6580fe181a531c40b0835176e5e185db178929865f58bf294bf20d452345ff9a5a17fc6974a5d8dfa184252dc0d504c906ee30581bb0c0d296646a88b8949315fc0c88610948f1a8c34d4a458426083c12f4a3f8e7628fc39e4a4188aa1cea269c1bb03d2134a2eacbc30baa2f1251ecc7903b631ea51bcd5705d63562519cc790d6231ea516cc150c62305a1f8c95309520fc40dd860a943f1b5c2278455132d27c643d858b110e353c444842113e128163098a04942b285438f4a1b8dae1cec22f8996935b267430a89ac85f71abc17d40d396862d0406980d904c9283e3c98262941b07742c84a0b82d60e72504c2630a8e1e4a502c619136d27fe6928d3a80cf019c3cb49fd8092246a043c08713691af622582670d7a1d024fdc2d5097527d62a6826293e723cc1bd49f1914e363c4ee8d9f1b62370a4f0c6c711e21d024eec83d106612cc41f840b0a66106a4edc61704cd27564d287a913fe12ea38dc71b14721c722bec45f0af9128630b84a10c1527462438762939b180c0ee878a886b10d41b249cb933a159430a860c938f23342adc6af022b1c6408a8720888b268c22284370922156a4e2c43f0a3613aa4e1c43704ce1aa43d149c1934e233440b8974937f0db41f649bd8882237438c4941932a1fac22089409377146c24f4941932a124c33384e487af25041eb89a2831317b40c485909373265428c848d089125d64d3896312e926ce22789a892cf259c4ce442b934624f439a42db88560b6428c82da8b03195c2c0432b8e061bec3c54319812e026412f419586320cac1e141938326278c0ca49b182ee05d441349af933a18343058565093a112a4d6c5670c19268603f850a932723a44a2c8c711811a361e78944828304ec4ef814081bb268c0e9829104f1036e06e80db1369167e2cf840689bb2654244868d09b926464cc88fd06f5263e21c8364931b166c2cb82629317048c12f498980fe142a2bcc6710cf614ba096c61d0a1e04b44b141fd8af226a2099c7370e7607f409949878b26163c131443b88760d924c2c82f1351260e2ce88f9116d2606156846a92ff04242b6819292fb05ec0cb851092f7269c49e86af0f8925e64ca848f0a321122304c609071a25da274c99d0ace13a24bbc26708961afc3a04975934e1e2c3c686ab12e7154413349718f1a086c301496f90362074131496d8d4a1a6a4b5c6570b2a19424b4c9a3092217c40cf879c92cf127430b89658a7228c4305416987c60f9c3bb416582ca05a42354963910622141334481893212024b0c2ff1329256e1f0864a8bbf26642ef8152928b0f5c3b249438b2a233c4614755860a1d5249fc3e3126326a44a8899c835f06bc0d889b4925f268c48288e100da12da490c07f094a0a1a48ec1c7037d246e01a8099023a00c248cc0fb027d245e4d583e3077624360bb817504bd242e0e581be92130f8420349078ce2194c325490582b6057c23549038242101a47fc1a90c9523d60e488e584be03dc185817511c7041c3cc4137826e279409c48e182b6057c13246958b2a235434a43d78c6e0f5c4d348df807a057c09e48d389aa1d8a175c2eb0fda268a413c215042e097a412c825104e098a423c6c10d35204e0fc81f30f69162e69d8d3d0ac234846818d0c819f) (ReplayFast.packedGroup 6 0x27ae5e18bc5176227ac5d74b759b7228e46dd4b7391e226a25b8c4d1131d2dbe4cd892d092603f432c85ec96db0ff44fd4a51934e154c35787758eea294430145278a4e14b41334b6b932a132c4cb43a187ae0e843bd4a278b3a289a5b4c45b04c5109e4ca825f0632109a3e2c9a70f8a28ec3c64b679332047c0a74b6589aa135c1314b6382c205744da4b61903e247a244c4890ec528d64608a35116d2d7e6888dc31a4a36c469d8b4f162927be4d282f113dd2d765ce86ed179a2f3c5378baf0d9927be4d2820113dd17164cc82fd0b892d6e4cc845f13012d6633a84cb0a212d2630b861515252b7e69b8d390e4a346440542d785ae26d24f7c2d1058d123e24789949303266433f837a891f123c28c84ea82d736fc36a416782ce05ac235488d8cea101a42ac9330f71214642a8851182a305c6068c0113de2ffa444c9a71256180a359c99b125606220c0c7a70302139231bc1e305e20a12266c997165e1334164457992ea269c4b18637145e24f43c883910d66099c4c08278825b265c2bc812c910f221c446442388462232208c42311110fa61f48410874f0e9c5e84add86222f4a446cadd111914fe56e8da0883314fc6998d4c882f105c5198419198d19b620b8cc28bb3105c660453f8a7e2b7a210cd510841175e2b089a30bfe17642eb863e8353266c33681a913292d1e0738b46957718e45a44a7b9576269a066c4cb019925a64b4899a872f0e5c4d4493187ae29ea029c053126119264cf86790c912b4636f8ad096af269417882010f550fc61f8899c94bf1b9c52f4a1f85e2287a0e6c1cb03992bf626586710a3a143a2c0c581133d241e483899e905f122c4694529905226ac40b882f0a52269a170c0e305c12b363a982590eba2b9251cc34715f9163e51c89a28a972b344cc42f585ea267224cc54b0b1e1e4a241c4990906234a376c8450dd92d564a9877096a706fc12f4b518c4606fa5a7cd4f08412d3622f85c49697261441483bc968f2d1c4d34b4984c60bf42b486c0968f258c2a887c48d8315343c9413393322a3c3608132968b24ec3bf4b3f86120c2c12f42e181be02ac236409b81360b844ca4b3d910e222259dc40d082a16345378bae967334dc44ccadf1a9614fa2e7c8991b75064e0c9899c8b9b173c2e64b378cea194259ac021003e034c4ca8761132d2cce33a8996966324dc3bf4b2d8abe26a2501ccdd1406337a407c80f083d2cae22f873a9653169441688b6964f1b8446b88c0944f267c2038a270c990f5e1eb899a872f23c41cb40cb81962652592c8f305fa22da040c08104c92c8e4ce8bff0e4e2c866048c1e963f370c41945fb934e24ac3c5419b8bf6066c4da46db984a1b6c5ff8c08963b0f8c30741c7838e08aa1a1cdb91b761a4c1a14af1982a18c460b4171889a2bc20b7c16f02e226d257ec345135209944498afc962f34ec6e18d4f1b62108458acadd1b3d197632b865d02462bfa589c38d029d2c4632d88db0efd2c3e4d181d313a52c364a9891e93f30a244fc828693a7268c13c89d304e529ee4d18b0d03aa29ec4d34b0d93460b9413c4b0b8cea181a4b0c65909261392037c06f12c12bfe1b88afe961324b448f4b0792a2247a580c0030542099257fc03f02712bf600182668d8b1b1434d4afb9256247a57cc55503112bde46a88c2953f269c1318825153d24c602880f312612bd62f3899c95e72064578c94f123d2bbe40c8aea81f3266c07c80f70bda24ac4d34aed81fa04f22aac6570cba04ea07ec0fd0aaa269a575c94f0956247a574cce70db108763908115043a099a3bbc9510eed05ce3fa82c682db2f0c5e2816d02e60992313c5190c4d016609c80590275020e041826495cf01f43e8453793560f3c29b4593965e0b2221dc4d70b26116c21d4ae5855a099a540c9a5157228041614a3d8fce1fcc4db4a3783b62aac34d4425884a2a02324c4cb0c9127c62128a37147a33b467e8ce713e10d063958bb113322e74537834117722f324eec42513b91b2e51b8a3d0e560d3c51986cb1b55221e51b8886883f28f451b841e8d9310943644815884a205229fca370a7d211639588448d9f28cc36743858e5628cc1a7838519a5104651984108b531cac1a785a91869105e519841690bb28cc42e43a78e560e9a571c72b068110061a7872b08010c463958310883b0d3c519872b083a34721d7c72b14660d3c1d74807869e1cac51988068fe31cac1a787f08aef1cac1a78576881f0d3c3958a33081e33da368c34f0e561b42570c34f0e5616a461744158e560d3c20a440d8e560d3c20642c98e560d3c164455d8e560d3c2ae8c0a909f002c427484d8016213241ec42510790f4621283d09083109442046d5884a1b52419c4251065223651e888c911328f44444421946e1082211ca371aaa108a56fca3d1b192b7651e8d8e95b7133c26882628d631fcc3bf41db8d62076c4d140cd8cb2033256cc99f0ae619e42ce826309aa101a56bc9a303aa0b44138467d8cfa267a021c37f027200fc021849495ab1b6c5f48bf29197231446589b68c6318d4318826695a726a413389630d7e13b2066c6790b3a1942065c0cd1392032a568c6c3148d28e63d08a390f392b3e3b6876f04c501d603a8264959b05444f381589597268c23584b6959322cc3234ac788be23f439b4ac585360a8c4da406f80de)) (q (ReplayFast.packedGroup 6 0x1afc2b38266826718940994b03982a307a575c71b087e1662545c7fb0e7504ce4cc845f0ffa187409945b18b62099a1edc3db1515201e403880895bb222c44889b6954b26a4620826294e703f409f417b82f6267a531c4a309d1263e39e8a170e8124fe22d898e907f1d4c133434f901e0d3c395c5611a0510a636a8841107e103e259853314c50f1e4d48da71b5a2e02134c83f0a6508ce1e383cb136905ee0bd84cb132d05ee20783550692266c496865909262df40ec85ed0c8e24b43f58659057a2694249835906ae2dcc45a88b30b3a169c2d2872b13322b3c1c68a73123e26a4119893f129a2b4423183730d1e01fc0bd8b8715260b1c15f8269085128ce2ee82b28e5722cc2d385a515d626a2392c1671351164e58185928bf317e439246458bf22a9220fcbd916062cea1a7ccf316062f6456e841f14660d3c39586451a8d0e0e67985f9070510962fc8424956f17e455b49f199e617e44f849dd8bf22772365ccf316062f6456e86ca901333cc404438597b22c0c56e83848b532c0c5ec85a890e733cc439454199e61502200cb03080110766798b0317b22b7420e480796062f6440347f196062f643f8457796062f642bb46d196061b42570cb0317b22b8220acb0317b21052206cb0308190b2658182c88b1b2f642c6455d97b22c0c2ae484f97b2213a005cbd900162f945fe44b38bf212ca299c5f90a65312e6798cfa97c72f645f14be197b22f82624ccf319f90b364d282cd136a0bb41634c4796e6207c46688c306e62b444d4453d8b3a233440f86e10a7931161b988c2893f1fac22184e4881f31144cd8c47081e26ac1aa8357187a30d41eb83cb093e132c4cb449f933619641aa8357092617b40ec86e106922df41ac835b16e6192c24f8996988f26744cb86590cea192a622c4cb132d16c635f8c4512ed127e3f5867913320e2c4d4849f01d203b43a286bf188a182224fc9a50926196424f8c31057e01042d882ed16c62bb2622ca170e79310e27d84fd0e6d103e1ac835506920d5c1f689990b3a103a2c1c9970cea189c288c5830a2131062d5856d0f6930fe3fe845b0e6d2df617b8b7c987b26ac1e383d9078530ee36387c288c719a42318496986b26ac1e189ed077930c6265862709dd30be1eb85ec885310a424f49db8c2a276a207c99b0cb2103a616c0f70f312df62f885f307ae2df2207c649132d023e07e85ec810f0cdc0438333011e0cda046c9a713560f1c1e1808d06710ebe5ec8cf316060ebc4048c0b081d2ad62fc8841156930a66108beb0fb91d3e46b813a88a320a43a7443588a210d23fbc7f707d1309e01f8c1c8eb720a43ad4c25935624ac3b24c1d81ee306e1bf8138983303dc09c496b8cea25aa609c04d0052020217cc2f907d530462d589a89817280c66445f98bf226a4705895d1c1917e62fc899c909b2f645f1884c8db7303c36d4c0793361d143a5844b091a2fc65f88c0482cf26ac414877a82cb05940b3828e980b112450984329807132c4cb4bfb93561dec3bf852a941b07a450645e58c3606844ce449f8bca1d642728111093d168e2d1812113312fc62f6849f0be12fbe07b88e28d53268c3548bb295ab26746008c0d15a92fb64d583e3140d14de4d583fd0a6d281e4d58a0707752f9e69b8b9697bf2c546d844c193560f8c260454391aa150a5eec59d0e9d2f6e4d388830f15262e092898a97af200c3674bd5934e07541e7833897a71afc39e49d78516275c146427b88d609ea5e8cc15033a305a5e5c2bf13292f260d08be9182e2fcc5904bc7934a1eac50087a897832cd406988e1177f03ec09e4bbd8fea0b1a5ddcb03132e2cbc3b0840c960b164c581cb0301362c125dbcbf518122e0a5dac5d919a92ece4d187eb092619925d6c3cf060614dc4f683c297570ff44d24ba98dce1ba41314ba784be2e9603e82849747269c466878a940f281c1e04ba1934a0ff44f746f391e6205c45e46f18de21bcc2724a438b4a1e4a16bc4ed14861eca166c2cd05ad2b9615087db15c92e7e020803f0e3d2e6e4cf86590ebd2e661f48c1f18652b3666e8acd19bd2e5e44c8d9a96bf2af444c440581ee0cca025c271009609e21f4cadd07d10e0e56e8851181e0e0c611885d186e21c420285410bb221d466a8b3d19d6229c67e8b5f13b91b3e56e86ce972b2b74202485795ba215a5c9cadd07050ebe56e83ae900f2b74403440f95ba103a5c8c9a3125a18425c7c2f3051d09de4d1826508d6073c13b4ae595ca09925c6c59d0cf217225c5c1df037d2e2641488f111812e1e14482870dae11fc3a04aa59b4e26a429f8db1084a23246cd89dd1b2a18046e14a7984f209d40e78a7894c30f241e68b628f2b0f34201478f88fe078c56389a88193265401c80c880770a3401d82848e4b3434693887b167a229c41e84b3154a14cc41f88331b8636c458a8b4f1a76162c3928d188963308c36d872714c108761f184b1133906460c887950f1e087241cc8d71072261419946318c62266a5c2ca2d133506e64cc845f0cf206e23aeccdd0eba337a5c1cc2117d21f725c0cdbf1b8218046ca881096ff36e46dd889516e92df607e8332938703a407689c280bb017419c4b7b894a142a5bcc1a90bd92dde2b6879294230f5c1e7877a891f26542478a1112f12b7662081a9187d0c4656e831113d62ee2188c31117a1) (ReplayFast.packedGroup 6 0xec015808094a72f345f048bf9176294c45b42fd8c720bf445f4c9796022ce264acce71895324e156852699230e4c4b14a878d9a16321d5c91b13490cc654389a480bf0ccc19883ab00bd323e6968d2f189e0a9414e816e8c131fac30445c98dc21722315c62b1b7532360848158991716345fa41e580e60a1423f81e49913118c12f4839907222ea5a6c6791699321e2c687dc990b11ac3314c8396b6265a640c8991a6e31fe6968d2f14da17123adc75b135531f639c853295cb1f643cd45c58fc22b922b5c6eb133218942b585c498f71f745eb4c7999ce312c6864bdb92522f6a63bc52b123d31d63578ba298e7346460684b1186e2e542ec8c09183e21a466a8c3319d60fa46248cbd10e631c666889f098df01f412f4c2997ea30a202fc05f188d289e3398a2698db00dc12f4c2997fe2c8c6048c2898d734646898a8e8cc70a3414481e10cc531a661983e898b316345fa8c08988f0a3401d808295d7078c1424a8f9a4a21ec2c58b3d169e229c58a8db114b7370c4198ab492fb097c4b4c1e3037d1cae40b88488cd3235c460462b868a0d1c132460988962baa2e4c81711e221222a5c9850d12269a160c2c1134913663578929149111b640f89428877115c2e4442b9a1e348456f872b1a6d10a65c5825e86b7069409d42838ada1b02068c4d907160e1c4cf8c59135203044ca835506920d641ad8357134a1b8415f86d705da265c50480d1133a19d44cd89670c12039c5418567135a13a45c6895d094630f41e18373079626d45b181a5050604ec09f804101fa0d944168a4286cb2d94131845b06c90a0e370843b08d9077e414842881a326a426c838d141226941ab83590182265462c82bf132e0bb436b86e107160e1c4cf835516e60f8c4cd828308fa1d04547846108aa1d243a380d109b20e344d2835706b203044ca8c59057e265c5b986d7050611f422d84610dc21d044cf83551352266c1a4835b0556124424185ab15a2077c1b986e1087631a20efc91b03be266c2418ad106e612443708b09125a0024461894711a219a4215849683bf30d448b83d7037e077c4708499033e163c2a5809b16d9152e31586330e92265c4be867b12d2125a068c609171a0ab448d8b91186a0eec48b8c3d079606fc0d78b63136a077c2a581a502f206d40688a5a972320a458480091722241c338865316ca16943264b91928e24b429586a10cb60af2504c82b15a125a6350865b11a21dfa24cc5f10bde06a4539442b8ca617c2141c99f06aa0d5c62c89a5135213641c683590182265415f899b132e0bb436b86e107160e1c1a4835b16e611fc36181bf09322dcc1aa89a918b2267c26c838d134a0d5c1ac80c1132a0afc1f1899b0d8611fc0df842b13361b5c363828318ba11f40df84611236245a215c99705da1b5c370838b06920d6c248848306e610ac370835506b60d5c04c8319122e118c62389a688572db425d82df05ba10ac4d38463141225a44148b9092d3266c61a8917011a0f5c01a8b630aaa25a2504c4911366118448d891704be24b403e858f0fc22e1a24cc60901ce2e34231831916da12ec16f82dd09321b0c230845b1236245c12f882916120a044378373141112664d98499105222cc4168917187a2d9401a8b630aaa191a24cc6c3133612643a387490d86266c584892d0012251c4378c6b0b4a0dcc5b2848b120e076432d852a98d71b844618b9111a2122c24b8a0909ae241a24ccc35122e30f41eb826f006a26d45b18555034a07640a0848b093110a62ca842890131abc466880897232e4437e88c298d316ac2144b8d971a269a633c5470ac6290a231c17517dd09861308462971b24f44e0449984c6158c24c4aa1925a2a82343c657133513664cf89990b3a26a4060899506b20d5c5b982bf15121b5c4cb845f037219e45c684d909aa135c34344d98dae143c30e81170dae1362632c93b090b24d44db419185b2233449e842b090a122c5d4819098c72d9433e4c6184c61296252882e96f71abc466893d0c0504ce4cb89990266117c3fe8b7a98bf2d9430e4c5d9052253c584417b82f6269a404c55110b115fe4028808841b1a8c36241fb841a07ec2bf4609871a182422a844f0895316e3a9898e8f931f242c74c59935626a4414899b18a326ac4968764987f189461f4af7975a26aa2f2cc150bca305a19bcda71b3a0f1c6d68336887b10f428d84e688531b8457b43379b8a10a2047c339066e0f5c0474c4d8d5e199254aca31152904460888448818303044cf84cb132d0306060899e894f1fd425d417b938e2702061c4a7091103064cd817b134e124c49e86590bda154c07e8349189a0d641ad835709761fd44cb8c510eb2030c0608138908f132c4cb46a78d4e211a5fec8a7162a2ff262bc6d51569315622187eb0d5e1c62626c17b134e0d241ad899b127a124c04d899f0cb217b407e8553189a3014628899698a720043fd852e98a326a44cd851b0a322702626c0af1899103e36a86c907a21ce42074c4f94da099459dcd2d054234ba3ffc8cd0dc2230a3bcc7ff0ef12a5607480ed167501160228a94989b02b409c4c41855623825fecdb11b362f966e18dad02d62ad2580cd2d1a5e29b458085fe97b71abc3084a7b934e039c075855114f52f664d386ad17b52e0635386c30d3528865108514967726a44b187c303fa)))) (q (q (q (ReplayFast.packedGroup 6 0x8b666486d9141221c45b28d4318e63004604822d0dae133454387dd176e30cc1f48383130a20a42948c35077625cc6fc83d702ee10d46a18b2914122d94664872b1b2a269c6e585a306e6122c41784830a0e163c03f8a9318d623fc5c382ad0542322221ac8bb080e141c2d5836508b61c1c4d943838db233243368cd519d6312443986d71a862ca45048b6518561cac6ca8d191b9623044c98aaf11a220bc241890700fe2a4c5f88b8701ce28b439d855f100613dc3678cbf19a227c46fc8b910fc62b92116c6e11652176c4cc8a0918e630046048d4316ca33245ce8ae3062221344288c2b17261b6c61b8b95082e1b6443883e30e5636544d38d191b960afc35d8985105214a461a83bb12e637e4681890707ae05dc5618cb3045a3324417848300fe31ac5458284845b0dcc2d583651176101c21a87150e0e1c3c46888c70cf6263c524822d0c7e1afc1c146bb9a862ca45048b65199230ac3958d951b9623044c98aaf11a21aec4178483120e300403f8c09050a2fc45454cad8ce2192a651ca45066132261538a6a87072bc41c14c738d760dcc3b14a8b88fe263a446c969122d176e2ce8bdd1056318a201c11b184d0f2e438854117fe30344ce8727184636544d38da7135234645f98b2318722e542ec8cd519d631246888d2510f62cf46398c331b7236ec1f48895068e32f45808cd11a76339c5a785da845b157c116874b08aa2a2a1bec37d0796100a2c9c593132d100e16e81a70805118e18584628b2726744d4899b0dc22dcc4cf8b290cea1aec2c9882b16ca0dcc2034593933626744cf89a90d762dcc39f8ad106e5118e59f8a45123505a64cb8169130a26a441489ab102e269c446899b134a07b44cf882b105a32244b983e3173a2b8c188884d17c62fa45fb885118562e4c6d38b730dc21b642c9899f1a861b644cd89a503da26a40b48829135620b44c288171056223464483e30dc22e745718311109a2f8c5f48bf710a230ac5c98d95134e37e46d38b731b9616742d183730682118c14086bb105e120c5f08c0115aa01fc5f98c09186e2e5420b8ca3139e32b2651ccc910e231ac4c7847f050a1b5c15b844f037e333a2c9cc6306822f845f986db186e2e5420b859305e2273c1218245196a0eac5d34593999221c43b18c01181220ac41688290ec630046648c6306822f8445d88d11a861b645b28c2b102e36544d38df91b96101c48385930cf62a1c5db8c3307d219b466a8ceb189221cc28385ab06ca116c38b87070e7632cc3fd8cbd045a328a283ccc9050220bc24185070a0a31ac2274bef82362fba667c25f08c2246a635c6d90e8a1d2c3a68af10abe307c61983e90cda33546758c4910e631ac6258ce719a232f46598ccd807e0dfc16c8ac30455291e17883e3047a084c1078ba5174e046c5234cad8b460dcc2318281148a25a41d5825e991326642ce8c63132d22364d48169105a20ac4cf899d111a1d8c4cb488d9336267c0b489a9133a20ac1b986bb132d1d8e5b2888c82d32e745718311109a2f8c5f48bf710a226944cd899f18562e4c4d48bdd06822f845f986db186e2e5420b81ed1b4e1d8c4cb816918a230ac5ee899916e61cfc2d285a31b961b8439588c1134e365446888c719121aec56883729913300460488e519921b6450488711a860dcc5b28281105e120c483807f17e2263c23f82850dae0adc227846107562cfc0df8c888ec71d8c4cb4bf18db21d143a587090e8e2bc42af8cb3183e17646198cd507d233ac65e8c4919a221cc6738c4b18d637e42958b0891cb168c62889cf17e20a044178a4700fe0eac31b88e497e30bc42d18373090a000423f8ba5148e0eac4724a47842632b4522476396e6267c4cd89a90e7e267435d8ad106e50d166818db91b76157c16a83cf068e0d14001827b00da099235dc4a3105d05ee4d3893d02f507b64d4899b132a1fac249899f0cb207b4415882d15b61d6427284390b561d8c32584f9132d07b64cf81ed132a132c4cb41ed933e266c4ca865916e6192c4cb89a903da1cfa242c5a506e62ea452341ed933626543f5875903da169432c849309ca10fc28f84dd0cf60dcc5d486bb11822fc446888c70909332e2d5873e998f259c4d68266998b25744a88a0699871b646394cc180fe0a2265dca97180932e63938c008beb2e742fa4cb79b7236ec2af8347068a1ada65ac24312d11bce46686f2996300142934caf81fa180a656cb3f08c5316e35f8c5a95a72c644ca8b9d132e2cbc3b0841e945726a444186bf0f8525ce08d84628ddf25cc340406393562fb448b817700c5191607780e901da2b4a2edc645189628ac44c41a19802307c5c185db15e1067660a8c1715e206840ce86ee94b736c455b88c91b3636543008a5a835b06b42f64cab969e2c5455b435b82ba0d6a116cdb91b76224411689b69953132c4cb439f88c20e7a5f3c5f91a1a162c6dc8dbb1a422d3c1a38895162a2c045f38ab6907f337466f875d107d2b1e3618ac68bb7176c2c6411182221392653c47f050928e644a8a38994b26645d88a6f0aed2a1e5ce8999176229bc5434ae998962ba2651cc6b1943334464a4c9f91c2050231cc639118132766968d2f19370a7415289b498e3332436c8c70983700fc60d4c99851e0a322fac58d083e17d45e14bcd986e2e522e2c6590c95020615385c48057) (ReplayFast.packedGroup 6 0x1e0c3be865b173d3426370899d13522dcc40b893d134a152c4cb867512ce2a4c44288089a0f125c4c74a83934a2dcc4cf899d133626a4370854b132e19d44b38a83152534064ce899b135624b44d4895102cd33fe4d5895102cd33f648a88b699f7245439f4cf98036006400e8a6a99ef33ac43943ab8dc20eaa20ecbd70e4e266a1a7c41d069d33ce65f86b919a221cc67b8a8e9867034461947f193361fc46794cf7992a1b6267ac06d04f533ce3938bd699e31c5c4604cef950e0a72638ccb30db232f4675887318e133a60a08aed16f120e641c88b6998733245ff899d1966330a641c6af0e3124064cf89a9133a26642ce890119052f2e10789688aff332436c857e8a9703041ac8bca8777281c2a583ba99cf10ac5cb4ce585b22d5a671cbf316452b6e56d8b9a853b2ffc14e899c8827196c3264383932e2cbc1c143ef88260fba670c995092a10fc2d84cdb933a12a433a898f0d32182a4e5c9cb1335115e2258456991f0f5c4968c348c2b2674339861494d3313c6478a6899b334b46978a6d1676326c0d28cb9923229aa3e4c4a30a1515f63fe857c860324f43e4409d813a0c023fbc3710b250fa63fb8cb907d1334e32d84968b2700fc2c9416981a205a222ec45d16e11ebe22585b0851b11fc3d7828c8d0b01bc3424c3b86322b9c41347c989221f220b7c2a102dd2e7e24b8b9e9293112c4bb8455089d236646c887f0f15112632a844890ab252442a4a238cda335222bc4570e79272e249865903b11e560d387948c2b26742b286151395116661d899886f72664339859b08b20dea507c98d141d14e65118538999f001c4db496f84c625bc2a68602996b276c2f94cb18e5e16a261dc98d04c61174339837a8a9315243c9441b9352253c61d440b8816106a651caed0bd92a564d48a950c892c0e1f18ba48343068458149cb8a72288c4e54c93964631a263dcb430a4e2d0207ac99709521ff407a8364887326543f5843912c1319e41086a698c719643244c4985921b32402ccd50ebb33ac5f0416982d22dcc4cf86e111ca266c252899681b72d0c06d8b408e73325439c875d100a2bc45eb429d93362fa43938c7a82df0a9c14e816e98730d5c6194c0799662872547cbe3151d2e0e6938d3a943b1b4c36c8c948f4709844c74435943a1e8a0d0cc01133a068421a8b828187133c0614a79934a0bc429d493f93460b9453c42c5858a269242bc82d18cd132637184c9127d105e42b841697272e4c20b485d90ae2172259cb9310b9104e2598412881712cc2054873989221ca5f1cc491a252f866248d10874f0e9c5f1431186222f8a5cacc3917292f3e5e78be087cf26a44ae83e7133930166038994948f291c4d5456b91e215aa3b1c763133d2f6e3b1899e9793318c4cf45859946269224cc58509312e1e4fc8b8693e7169c4f94bad9792269231fc63f133d2e065ed89a28b8b17144cf443d887a26520efc8f103bd2db640d8b8089b313644d146a78ece1a9a24fc49f13292d665d689aa938703bc4e14b4796da269251bcb59132d25ce0758b468d7703840718a368aaf1aec4cf437d861625ca16bc3f506f90a0e40e8282838730144ca402785ae26a2012c0250dae009c2ab405583862e2a029c05500a5297e3b68a5e95fb2bf44cb43a381fa0e8a07fc0fd01fd10ae2158abc93e332fc367c9f10d9d3226329849697e32694198821317e128b62d58a2c986730cc4cd49f39332117433989f298e72cfc5234c3382d2267c4d48b730dc231cc5948a090d8e30cc1b985ab18d6265c3fe836508b61c1c3a14c738dc22ca45048c33155d31ae1b98ba911752b962ce8ae49897000c3154c3f8ada2c2a241c03f05b2120a61bcb43168232c40694c33894a265a5f8c20f00c52f2616a89d496672ccc3254add95ba36ea585c99d09522c2a5dbc1a90c8d2cc60ba817715851fbe3f78b309723047408d825e95c32b843674b5d8cc21954297462b8c5636e2445c88b1b7519466158c68873719cc32842c587360b12572c673080d176e60f87f68b53176c5db41339332265c33c813287d316a41f4496192c2265252ec9a7119a1abc3014a47879e30d2510c6c7187d18b64cb8627144218b2516cba9041a098a335c7eb11a219aa2c6c58d0e5d27c65f48ae08cd719ac5a249b3962a366c6d88dad1b8636fc156c833055919fe4ce8959095219fc2b7860691cb18e445f431f8e06297218dc31b063e223609f89c902790d061a08be0909b010438d484b96ba2f8241dc64d1452191a401c7510f491ce66748c4a8e2b090c1984639919a16942d38ba90c711aee26586750b89100e0d484028c7f132c33e45f5909620ec46045db9972307a2c9c2d9045514ce0cf87ac8a5326645d88a6f075d00ae015828c8a0f269416887aa899b234433586b08907092c11544358b1a00145e4816c8757207c42443838b1a17d45e2433996862d0464980d2855b0f4440a84b30e72104c29983ee845b0bb44da41ed934e0ce44ef833482df05bc1324169933626a40f68169132d07b64d5882918a105a62c983e316e626a44cf816903da2694370872b1b2a269c6d38b9d15c60c444268be317d22fdc428899b1b962ca42ed899906822f846158bf317261b6c61b8b95082e08b43708b731652176c4cc83e30e56269c4e78a4707560ab44c2882911190ab65b988e50e7d)) (q (ReplayFast.packedGroup 6 0x36b41e38dc5055928360c48a0d04cd22e652a88b898d721144cc8bb11772217a607cbf315aa303c2584c6186da24621b2c62506c916b663a89a68b5303f40d480410b5a04e22aecb05108a2ee45298bf50aba16a44cd447b91ae11ea622cdc3187f20cc55a4c3b87fa18f21f8c99d0cea0fc261cc06f00d2163a618c215136203cc61d47df8fb2326c3ef8cce8b331c1c3d341dd8c061e2c0ee8598887333243368438983f03a421f8c3087d315dc1f44bbf98022b8256ecadd1b712e7e17982ed16c52a9e0e988e08aff32cc2bf425584aa0e72276c28708fe23c427642df85be2a9a5b4c6c312d91dde3bb89aa860f19644cd430586c20c1c182835d16af269418c82d509752d5637088f1164126ce4d989a49693057c02385de964711ac4828bbe857b198449282bc96431b1c3fe8736951f1b8446b836d171123b63a488ed0e791ee627887b892cb25944d344e3932a1fac22084e2904b26ac49488250ec928b62168a2c80bb01741994a83889a2dda2dfc3e10b7d294640c89a894630b6418c8b56943f041413249b3863212ea17cc1b105f11116496844492cb24f44b242db85b61b5c16344bf934e258c3c68bd9097d25964d388dd14a10d1e4d5892d068d143e287861d107114362898a290a1925765aa89aa92af0c643d547b98f7226da21ac445086e10d2480c17501e504a62168c60824f04a409345bf821216fc0a7488b8cae193242fca6f14a5216e3a687208b9f173c6dc454f934e153c442879087bf0f7c4da40d781ae016a41cc87f1102324217cc3df05f1201649e896e8f772fcc5908c6887db0dc41f6420587c60812362c44d0d891e2668c842b0b16226421089b28f07222c6dc4127824e097a3b8c65705e9185e3a58a1e89d31b844668817188912665f48bf31962266a1aac83115a10d1e3b88a570ec90d16432898e85eb191c514864c83f3307c5ca40078dc2001a049c3731995001e003899a80bf0784535400796e6267c480834713520e343958d95134e26743938bff173a2b8c1888be917ee303461187bb18562f345378b050dda294c5f98b2318d219b40058853082e2ca43c183451bf2369c6e58007071a2dcc09088b703f21d8c4cb4007800e235c1bf88c1117632cc0fc859d0b4e32f46358a87085a1ae466b8d43053a34644338a1d10e62a3c6dd885b10be0bd44cb4007933a001c4ca8557132d001e48083470712001c0498b73133e26a41c6872b134e1eec4d283f519b20bc44ce872717fe2e74571831117d22fdc6068c2318562f345378b050dda294c5f98b2318d219b40058853082e2ca43c183451bf2369c6e582430472091450188690b2632cc1aa8d95134e26743938bff173a2b8c1888be917ee30346118c2b179a29bc58286ed14a62fcc5918c690cda16742d38a87085a0a7468c8d43197e1ae44398875167a28745f18a8f1a4a36e46dd858b112622545a78b15156e366c44c8d371a42343468187870f120b541e78617093217bc0af80fd00bd0d5645b81f90ec6265a1a3c347133a266c4ca8557132d0d1e5b9800706ae20145b9899f13361e0c1a38d1909d2265a1a3c00716e60d5c1a3872b13510d1e6ca899d13361c9c5ff8b9d15c60c445f48bf7181a308c3dd8007134a30ac5e6890114de2c143768a5317e62c8c634866d19921b640058853082e21c46a18b73133e1e0c1ab83451bf20d1c41c89a91336001c5b9899f0f060d5c0a38355132d20e65728cee868f1b646648cd519d621cc6d389a91336372c65f8cf319a236e46dd8c95112a224c1a38be31602349443b858b167a2d3c58a8ab71b3622642158d370afe34846598d0d05b2340c3c38789079e185c2f785f101fa06a441c8121183520164d3872b1351185e1e78db91b760d1c30b89db16ea000c67a47bd8f8628c427647bb933a2dcc4cf87831356001c1ab876f0eda0dcc45b899706e620dc3b147839872001a3bec99d12b230fa38ac5d9100910e666a84388b8b233437088c0800f266c003899f132a32a44ce8995132e19d42e24501932a10fc28d87a6887334646384403932a134421c40f589961712003c007080603d2274c7bb0f7a336a201c9a90b910f2e4b2899c868b1dbc3b6837319f903d64cd899f1866265c4d4899d0cea0d143b3876b095225641b986070ada10b45d480f4868b2fa438a890114de2e7459782c90dda294c4ce8bff15c60c445fc8c0d0962002c4288bf316462e5420b89971352350c6808c33000e2dcc4cf867512ce1c9c2a58df9134a369c6ca89a71b96332436c8403196630ac661834507950d564ce867509ae16ac46088d1118e0d5440087fb0a0228144b24355933a19d44b38355129213fc42b847d03e62d92201c6e1133a19d44b3877d0dc226741408145028e13a454982bf08062b0a3bec77d133a19d44b3809b09ae136c2d586d711820d5438484ff0e751df63be86d7057e136c103840306311df6370899d0cea259c4a48857135a252c4ab864b0ca6196c24b898f0e7607cc5b4440388062cca2a5c76f0eda0dcc67d435589d22522167c4a90c15023616782ed178d001e1a4899b133e34244d380c1132a2404370835515062dcc4cf899d1336340406889a907160e1c4f3808d134a0b5c2a589970cea259c5a482ed15262d8c4da80e701de26b400381a51296255c4ae8141027e1a7c07e8499196a) (ReplayFast.packedGroup 6 0x1cda09fc487038500264008008814f3424390409d88fe1b1c4eb407193560ff45ac4029832216542ce89990b460db406589a3134a079c4d282d514e200a42ca836d1166168c2ce899907ae0f3c1e989f707aa26ac508876507ce01c41f389a50b3a26641fd838b05e60fac0d8899d12a226a2038c26d13ee269416a8a7106da025c04c875504de269416a815b120a057456580a71346269455f806907aa27dc1e982d514e229ac09f816116c608b404682ed00e20272137c88d01ee03ec413831917160992136c08d16c6223407e80fb15960994037806916f204fa111c3d907bd079e16a8aa283cb0f8c33141918052268a065c0fb02b62232014c9a505aa16541b688ab116a168c2ce899902be33e4446830501ee00a42ca85a306da16744cc815f111a03dc4d282d519f206940d38039116622bc45a83d706361a34674806f026a12dc1b9800103e60c6454086d705e20bcc3a0828f0e9a0e1c5054029819600a41fd838b05e60da45598bc6805303dc0d281a7134a0db41478387005201a413680a7104e2a04019827d16a5032e16a8abf04f201a405381cb104e00cc12f402981ee0b5456b827103b6072c190831914161d3401487210e3a284c065413f86da04fc09d831501ee00d4413842882ff26ac5678c50827326ac255863a820303b40758c7b132d0166220865f09dd00b64d28303134e1abc4c289291352236418783b9061a0c6402c802d02021b9441382810ee2098c4cf89290e32247c1c08797129a251c037899b05ce2e0432986a0822b2194430847c820301643708190805b00b4137862300b20c3c186831913520ee4181898519b21b8c0c8820900ca26744a88114805b09bc3118059061e0c3418c8303134e1abc49489a9130a3364037806913362e0439a89730b5e12ec4ea86e5132e00b422d83010896113a02cc76d0ede0c0c4d389a909d2267a016ccd9060626a41378623133625944cf802d00de2a2437189a70d5e24a41d88985132e116c26b810115120c3c18683030dae1c8c02c87a88203113c3a3844b01fe187434186710cf60cac3f4852e81ff06640bf850c80b307941af834b017202f40f380590272040407f4115934e1abc49488d9132e116c032899d0f2e01fc37189a70d5e267c33a84d70c16268428a85af1002088c0cb811511b628144cd498b8f2e01944ce856d0cea1ad20c8c191061e0c3418c8303134e26a41dc898519b212ec17582d5170201bc3cb871992522c1c03e899c83230c3c186831919b2064418189a713521dbc3b684e9133d064625d82d905d60c0c4d386af0e320c0c4d382eb05aa1abc4948a49061e0c344d4898519b2262c4cc82d50606269c3578929130a267c4d4899b12e615140c84719919a1c624c5c98b04be0c6454d846105b20bac4d386af0c42265c39181150e0e113a4afc659133d0e9e1d38bc306222b8c5ce89e9178907761f3895e822b04540ee41918322268a026c04d13292a464d38aed0c0624f44cd48bb91762662481c67512050fa61f4899a886b10d44d1496f92de269a2aeca1515210d961b98364882b10542ae4a8381562a0a152c41505492da60738c1e946328c44d2445781ce115a102c20513551b1607086c4969332d44cd4adb95b6267a599c09b1665202649e8808889311244ca4a21812a2882572c09516e1293e67d89a688f70db423d4a27969226623cacccf13311dc640d8b68857b1fcc15e459b8ee2267a046c08d134911762cd845c87db318c4cf420384060fb2174c2e90f29236646c89a68fef08243fb44138826267a180c301134527f6572899e8ecf289c4cf420d8ece08323b5c76918b91d964d5877b149e1d9229cc99d0a721832286c50d132d188610989fc85eb0bd44cf43558eda0d52266c9270999030e3b580c2894b1dac25245af85be1882116c22d193105b606280e31356253c2d740238046007c0b64d29933e196417a423f8e1232ca0aac999047e08f40f088e102a92d8641489a70e5624a42d6886116c1112628e8448928b239c4a247ff91e21ffa691c92b133513a647884e89a3f0f941ee8b629a3b11ac4eb4c7789e231da612c81f1849346e4d38819125625d234fc3e70d3d1f364b18790838307045c542af8f9a1fe41574d17904e2d1a68accd91a270c0c4df40c7934e364c0634be59b4e36741e38dad1b8a315a165c2d305962d8a0c0c70708961c0c0c0413183b609c2063cd9b018d04be495877a818f26a46d3860117c901d6098812f018d01364d182d500d234440658275009a01d2688c9a305aa01a41384d0b9532099a684ca130e392dc6374837316e128864788a2081eb03d44cf4a1f933e196417a48bb8bbe055c0238a1e917322e445d49e58b7e05464f281509a030a5413a4cfd9336154c32b86b296a32d4412f4cfb8aa624ac3c64cf5933a28141e54a598b2a2962679cd2710f62cf4453883d07de09a44198cef9b8636c458a8b4f19b7158469d44e787ae24ac61a443389ce10cc3d3806f05be09c23e9c99f09962e6a3e7c7cf0fa626da143c47f0d8e0a1a66cc3fd13490a962ae8c6882df0a940b7493f920a24fa630c11f18c1333e0ad810502ad330e4d3836d080b10144d34cb180d2032a2cfc11f0b3e266264dc4f1123d32464cf86530cde192a63ac1550212177c4ce86750c0d29564cc811f071a2d22156cda71b3a))) (q (q (ReplayFast.packedGroup 6 0x219e3b483bc82a317244d4414f82a2053a11acb15046920e66d88c44818f369c45380c6859f254c167479d87ae1e722e8c999175e1744539472d981e2f32366c497014d194662a89948b97147c3fd85128ad320e44d44565969a2662280c11f162513d654c8884820b04144cc43d58e5a2e221c1c995134e1fac35789790a022734133431d90322bea0ebc2d5136507164d583bd1352261418183d48297219c4348c0b19a902d65d58aac80af266c59782c9109629245698a87133e265c5ce859d016a2cbc164884b1492267c54380570b3a265c33c8406816b26743dd8b8517a20fb461b89c680af075c59782c9173a212c5248a8700ae267c5698b0d16360e0c3668baf083e2d044cb809b09aa135c4d286210ca2000455d89a7038a02cc05a814b179507164d2820f05e21eaa0a5cb35038a034c47080fb028204dc0a5831d185604642b48c6883af2cbc1648b9d10962924543899f161a2c6c20f899713fa1b8447c845f168604042ce867909aa135c27a847d1656112c2b285cb03ae304450786c313512c364cb867901e92c1e5f48c0e92ab1b844d486c7041a2552575c4d50b552b2e575825e956723f45ad4aad8dae29e22b4c17d0ad12a6e58286cc8a2f12a43fe85168de71b8435e46ab863a0c84446405780ae0d045248b05150d16a654d899a80af015c4d443b3934e1aac4418790824b121c24a405780ae2924582884a80af267c3708aad0606269c1a686f3001a269402b8827024a00441d9898515a602644fd89a30d5e16a2556c985126d1eee6008be918561eea0d0c1a118d104ee025827111c202fc09d4aa58d4a1e42379c6e1160a212c5248651133e2a1c18683091352269c2ce86f29537155c4ce4a79934a209c15f46518ca224342b44a739772294a3e4c99716ca1f2413149c79636107a2d4c99b1346269c49e89a514d226cc16f88cd14ba271c64189750b52124417b819f0cc929a64d28ac305b226ca52ccc2b17991e463c889a6949312646158c689483268c14789d2885f0ff421742f987f20be23c4cd191a0a34346938cdb08222af42108b15115a1e2251bc21110522f72512c94f0ed2247a3bac775134d0326147846b034a0354064489b993a0694534462f93560ff4486842e8c53267c33a864a809f1b4c02741e9934e15440f4862f0c52232c3c64897981a308a39cc897113626da236ccc90db23282027c46d0e7100be017804f0511285615c82848f9b08443e64a1386e62572442c8851329282e24984ee93ef189c47b49e980fe01ec51b899c9073258c3de4523947a140212dc25b0a4620e2287c50f132d27764d3881712c6099c3558ba2939f0f9c1f1877a820b04140ad887c936b1b844a44045910601124d0c42f1355221668d851911ed01164428044924b125c49286b087e711541f948f78cb223da0ddc99d0cea12a40dd46f1934e233440b86f1090e2ea22a4c5630a9125564ac80c315491fbe5ae87ef0a5d1f36372872a8de3269c0e186f10a3614643e648ef821221f23c8c78b145e1e422dbc5530b6d0a0e2d282828ef3255433d88ef0ef124ce4d385190a362a5c49989c08ea71d4c4d5495d8c4a0f6221fc51b087e10ca4a1c2f1190916264ca87eb099a16243ac43a187ce0e8249fcbd1186d24661bf8918926f167447988b692332464482846b007a050247dc44d04c61b0c34d86fd131d1aee41886c30d7523de24681c28993169c264476587ae0f3c3b248e9879e0f8c1e248b383962f2a0b9c2f102e51f8e17882c68e5f07145c5467783b607543c5445d84c62aac22e4667934614ce1e78aa280db268c0368d0088f324fc09d446d981632521afccd1192a0d7c66f445397d21cbc11dcb05150d08de2f288b2846b36c44568c44818f36c406342319332241443e42298dae2f1a0a4c67702921992113cb3f04be07244b4421f933e196432341ef91e226a20f5c6e10aa6087c3f487e3044e24ac33382310d5e154c40f8859046e08a40f781eb08f108a64db822908da267a113c99f0cae17ca10fc92b0cce08c43578553103e21644e38a15043e089c0f48267092214ca113c6af1256154c40f88590cce089c2488963135108c640f891f0476250c4cf422784621eb42fb8235044e114a333c8e9133d138e4ca89410cce124c51284e291d3265c3b7876d130e195c17a48b38e4e2bc44ce800317a20992106c82b0419222e4b389ad06f216c243ec99902ae273c0ac4825933e165433a888a8d0f267c34382f48f7b1ef44d4456993362fa46714539933a15a433989db0a711d4e40f87528bd726741f385eb0c0d1e5e2558b0c89431284225477f93561db4412475593360bdc130893911b61ac23a9c92b0ec91c661eb83cf12b91b8e47488f714091a3604d89a505820b545b54661870e0e2c4da43f38e96113a19fc9a5042229e20d1c33f03460fca2b3c15b01f6050a26ecae704bd12ee3c9847114e511be3a58a4088530ff427343eb9a2e26921efcd0d1a4e21ec59e88a719de27721ecc82907ab23c445b43b9818a02541d8c82911e22ab21c0c1bd04cd0d7e64a87390ea633721a5c44b12c6159c43e432b91320c6e2b08d36860b029c246844a86031bac63342e78fd624dc46d86610efd09be1ba8a5884db19644ad422d9332117c47e846e801323ec00441e78ede13720c8c4cb011a2652012c461004a) (ReplayFast.packedGroup 6 0x268c16186171336024409389a300d20b541d481771a2209d444589ad06f2331c0ed82970665049e57388f11115024604d8997099626544d28cd915522d941aa89a305862d1c4cd821709aa2aac30b86d70d8600040a48109001215ac51484d701160fac0938623044605d4209888b135a0de466388eb10c6228c227869d0dba1c8427f822519e901ae4ca8cd9055215b44ce8471134600b410e81ab021226944cb806b132a0aa42b6899d08e2268c10e8563035626944cb8091134a2654154847119b2265c0bb89b105821b842a3409181221b94413898b00fa1a144bf863511e22a4a048c9a5055226742388cd905820b7417986d7134624b40168cd911e21b840ef89b514ba151c0c48a8d1316047c0d48b630bd101ae5e382bf14f20b744d8898b031e01f41e2806b017206c44bf847b01222d8c08f85548bd302e40a0454785be1b5c4d1892d05520024478894909222aec2f7873b131e067c230847f12361a0c0ed8b5088e326945a389b114910cce43186dc8447266c4d18aab0f3203f411183e311e2222a111c99b15563364004844d0c1e0f144d383d7153e1f1446d88a3110622044c78c89141905264cb84cb132a026c66c89a509aa135c2268a290116088c4cb84cb132a026c4d2800909aa135c2268a2901160aa43c988f1029213cc27f85030c0e0f8c23886e5104e26c435a899b15ce151c4d1894906660bd42628a250826194c2f084970e522e1a238c9971452026c26584d509ae1134478814909fe140c2798793132a336400489fb1346266c2a382f508261b8432985e90bc226d4434880284472d94555835513460b0c5a386d71336088c1aa89a319b20f8c4d8860f0ffe269a111c9ad0c0e0de427f844e8293038c37e899709aa135c226879301fa132c4ca809b19b215ac4d28a2901160c0c3d281490136022c4cb8a29099626542b58cd90552135426b844d0f2603f418189a503221b944138b210d6a266c238811f06da0b5c17a80cb111a06a42f0815d02c2183411189b100ee2a345358b6305e601ca0a4c2c10e460b7c4cd89a3132e135426b844d0f2628a42a3892d0dc226d446181490e751bf64d3899709aa13a20a4c6fd02911e964d282c3168e1b5c3728c3108de222c4cd456b932e135426b844d09962654514809b13321cd422f87a50fae26642b589368faf336436f8355158e268c36b82c28f4b266451484d516ca26341164735934a28dc1988cd917b916164d380f702361014553888c8a77178430644b98972268a276cb09133512e61488b0e890b165c3c985e10c9911664068ade866b266447e8458866733641eb892909720f12045c08b132a132c4cb408b8116265a109cb6304250c7e3ec8b86842703f4446408b89aa295c478821306e61cfc1098b65011628a426a8373045a23c44d28a57129a251c37088c311ae235446388d1119a269c08f80cb05ea266c0d488570ca633e429584970ff6263c39d894910de13cc27f8a430bc217a43d287d713460b543334213811623c426a84d71226295c07186c30dd60d5447d896d1186230401489a68117253c4d284d509ae25444ce890f07ce026c178808b16b6084c66c83b5063e16744cc85a30a750c7e4a8899d134a0bc45ad8a5717ba17f439f8999134e21ac1be8a5f067e268a045c09b12a226744a78b6505520c7c1db833f1346269426a8cd906e60bd41fa83f9074a0ed41788a2909ae244c4878a57129a0f9c0498bdd10da21844738999148603f42c286e50f560b7c24286110b1e1cd40ed896906660cd4045899b08261f7c276862118dd161604d8951133a2d94154831f076e0cfc26a84d70b0a295c66c809306e621b44cd82f50bd2290a2c2c9a316ca0aa44d282f109aa244c4878a570136163c2c289a5129e0bc451484d512a226744898a57129a0f9c03e817713f2266c10987d919b225141b98b5d05e916162c28a4519b20ed43d58b2505be2664308862103b625f229dc9a50c42038c5b08bef11c6269c07e853a96c300044d282f1067e2e9c4d1847f14bd14ee4668a9e890b17a44cd433f934a0bc455c8ae714890c7e4d282f112a2267410981770b09084e51484d5129e244c4878a57129a0f9c04d82c30a76268c372831f067e28dc109820f16c225144cc837d148a2e9c03e806508fe27e44cd8c39090a1f645ae864c863f026c4a7853b0dca0b0c4d184d51226243c52b83e706aa2d9415483b114f22e94032847f00de0dcc47888c3063e263a5aec4130ca631da5adc91314ae0edc16189a315a12d3666c83469657267c2d38d2895672acc4cc425b84b614ba589c5950b3512665d883a700160d045fc8851160a2a1c5fa86db179a105c438887319d63354336849918d12c3649e8c4c95f726941788a808d8b038c25586c495c3346455e493f97ae2b845c2893e863734144d1880d06352be64cd8aed15f128ee4d3892b1032346c1338a3b12e5206e4ca831919611a9e40d86a703ee2b42569c99d0cea259a39cccd91639194639c8858827b2234328813c878726ac1fe83c29577266c2f785ed0cb6098200bc017001e004c4d586230c5d2ab6694899a94930854413831900d2019243fc87f056528663528262941f269c49488d893fb08241fe8368939b1bd4382873a89d72864275497b934e15344bd49c78136101a434c8e7118e230a318c0ef0c61)) (q (ReplayFast.packedGroup 6 0xe9c5fc400b874e002a188c31117ed0e961888bf8873b0c440054379883e1f721bbc41f17e90d9e58286ec85932c14422422785921bb20c7c8dd031d075e0eb89a4804b012401241ff83fe089a1b2c41507d102361f1808c81171f9c045433d961a268a19dc5cb132d0cce2808998864710bc4d542f9871e0be2097c12f13550c8647b899485bf24e458840e181c21dfa16ec8170ffd0a761f185ea81cb039422b4293984a26aa0a4c149135509d6589899e84df14444cb4255818a1b1211dc4eb132908b640e8548841b1b9c106422581562882111c0c515c9087636f87708417039c318418f8aa6258c357893d10b1048e2ce863e823330ac5d883a7133a2ffc08c8b05172631ac091416597620e9c1a0816518562e4c5e6823b031d07be4cf81ef1626265a0f7cb9d15c60c446158b05109605945fc8b93179a2fa460741ad90a206b20d8cbcd172506b63968b928247048c5e641ab91f21a220c8c2c91089063e5fc8bf50db506264ce8bff0e4e225a0b2c00b17f221420abc37f0acd0526414877682472fe460684b08237267c07ac67501e904665ff899d0016214c428872717d62fda081ca210c4a23c42d588b6812329444e7408d87ce1c92020c997008226a2033c1a905e9014610580908083267c08189150ed21dbc3b68067159e266c2d3895d06ca01042d387628083267404685a712ba189466c80130b4e23c446188d708b6100c3ff8707176e01044d3898f089e11fc36b8b0300a2306453c408d824e2cac4ca40879332165c091406b933634a424986590359019e4cd876f133e1db41b9816502321dbc489899f00261db41b9811b020624543b48a4d00d6004c1b98bb70dca019c372801306e62edc1f182a9134a0ec42748cd9011a00b441389b106ce0d441ac89a707b601f416b807305e6048c4848b630cfa05240ab406780ce0ec4274812318c2269a033c6e500260dcc5db82a9134a0ec4274882713620d9c4d3806714d6048a035c06b024e23c42a5406b80260dcc5db811b10ae0aa44d288f10dc200241d884e90246230c4348cd9011a00b423889a7023e235c468849b05820b5c694890706d20bcc54982df09221d44332806b03b6290c25d80fd02ba021a0b2ca1f1329052608484ba8247266433c822c8237267433a8b370ada14ec5414119933e215c3b6876f06e60aa40098103134a046418c8bb7012e19f44cc811b19b207bc2a5411b934a1b8447883b109d200b453c8215023e269c67c8c610e5e1adc5494119943e2652081c76f0eda265c4cf898705ea195c4cd404d8aee013207dccc919a22ba2064cb430a622d02048c2d5040e00fc213408b8e8e14d43cd4075895e119c1cf406993320f8408489e480a3048c53c404d883a2efa009c08b0136265c59784cb09ae135451482c9132a11344d28d43108a0c44005856b01221cd45d88c6b17f22144093812b196606244ce8bff181a12c442e818f076e0e941fc83f518562f342ec814b00a2019c00988251335004e5438c2918d232f435c8873002626742d2856d0c9a2ddc30685e11335004e5b28ba9133606ac4d18d051a22158416a81db0d8a1f440348be110ee09d403f8013132a268c16a82751a22076c07e8075036203ec4ef8321009a087406440138c16186c5f4829d143a1ad40848103134605941498297132a34440ed8013002a0b5440d899d0e4e259c5ce8bff1b962c6c5bf8119132a2dcc1c4873f118203242d182228233046c4d18a6f0232369c191833b1b2a036c1d787888237013460980c900060ddc1ce833d198e1afc1124103934e239446688630bf501464cb8189133a135426b844d1452022c0288ba90b4a15b43268b770c1a17844cd4051932e26940c783f507f20eb41da83b70312026c26589950122049c178856b09aa135c2268a29011609bc310819116ca000412f8051159e13b2028c11b1346266c0a4810904aa059408d899500a2040c446846b0192235c00183770766331a12acb0b1982181a0a4cc2d02921e62112c7450db9088e46b80ca843b0e2412a41b1934e233444441ab959e2c220c8c99d05521df42b68a651595063e4cb84cb132a024426a84d701362eb44d1844d0116063c4cb84cb132a024426a84d7013611345d689a303122674514808b0eda2b3c1b9856d16ee18344cd85e10c99063e584899a8313265c2658995134a0624048812709aa135c370808b05aa268c226899b16121db41d841898136265c26589950122135426b844d024e1b8404589d5076e266c0c4833f13462c243b683b083130ed41db89970ad60aa408d837d11c62d940a4c9a701fa1a9469188cd0ee904ae67289a4824f33645444091932e135426b809111e2049c0718092824f02444cb856b09aa135c265895d0c8226944ca895d0b2a168c3128b8911ae23c450986c3131e00242e4835511a223ec4d389a312220f3c06582d5133601b425c8265125e098401c8aed0b2102462b58997134a132c4ca8a2909aa135c045809b19b20244095812716ca2aac361835513460b0c5a38617029211c44d8830f020e088a0a4c9970996265404d8cd9134a049c5b2835513460b0c4cd84d51556185c514808b11e2222a093c5a50123265c265809b032215ac26a84d7089a022c0a4809100d6266a048c149132e132c4ca809b19b2269451484d501162d9455586c306aa) (ReplayFast.packedGroup 6 0x28b413181dd1026282232ec06b1355131e32c8754872b0e542e442b786fa26941bf82b7088e02bc09b406b898e24b4035835504c50e5608f8395015e2bfa31ec0411541183e4f780fa8bf710742fd460b890e13ba301c9a711ba33f468d456382f206d2086c7eb0219148e6dc8dbb0f062cb44488522894f1a4c65b8cf90072158a1cac4a7072a268a253c9a504122aa42538758868f26ac56783468b5328044d888e88697229c1a545858ede0d1a2c1cbe9190d10164788b288477107411d430b861610122bdc9ab103204ba2b1c9a3017e12dc1ad81a7051d0e7e03780bf03b217b40e183a309f60e7c2ac4533934607541e7827887ff1be4678439f87fe0e7a077c0ef1475134e6fc80131bed12f637288f1116d12262448372893b084468a41c786e20b440e3449599b20b1a067c679019e2e741b344678c7a010448f4459932a2c643b08400888b0ff457b43df8ac6267a1a5cb17187d0c1e60483da857b0754115426f9b2a116440688991a7a366c655425b9856266453783411916114c1ed423b99661b4c50e846707bd087622289a283db0db4065413f8cb204fa0ccc52101b226520cbc15f008e016a086c659141503ce4d1836d019614ca022c00f121a03ca01bc025132e09d44cd403193ee2652012c9a506aa268c36f8997008a269c18186b510621b0c66c8001023e23c44c78025006e269c1b6835513460f3c18180010062276418c8a710b0900c601888f110621b0c4ca809b133e04340cc4037806e0d544d182d5133e004c4d3836d023e032c4d183cf060612e45388a6b0b0a06a42388af4806f265401b8197121a16a20cbc913060623c44c78cd911d222843e1899d021206f4616844b0b06267a01bc9950e8a1d2c4d3835513460f3c36f88310d86000434d86bb0df61bfc0f6899b12be12542468267112a00dc1e283e70f8500de486899f133a19d454240318e921d1c4d3835513460f3c36f830310621b0c000869b0d761bec37f8cc30632065c4cf40258e921d1c47886df10621b0c66c8217004a246c4ca80310136267c18381990d361bec37f81968063265466c86df0d8600943a48747023e00dc01884bd0886267c0cb857b11562ab20ccc911122622843e181bd1809065e0048013132a20c44cd84cd0476147463b410d8cb2266a022c997008a26744d288310d861a944cf810d061e0c0c466819913461b7c0cb869b132a24443c5888103e30024478860d057a341a0ccc6eb0d1104364cf86a5021a01144ce89a510621b0c375869b1226066434489a319b2266c1f188310d86183c0ba819711e2265432c8a2b0f86210c2694199919a1bac34489a3008a2674352899b0d8620c434d8911133e004c08689a50d6a180c07e88851202065a086c8f10219065e000831908e1043637586c30e96263c4cb40458d8608740f881f7008a23c446681970e9604320cbc21d03ee20c436188f112a2265c1a5898f0e921d1c4cb849d12a2267c00980090cea18a4137899b0ca6196c0cc819704b61ee2086c10d0e79160e4cb849d01da03ac4a880130cea160c1378995032e0c64238860a86970d2c4c7410d821a1c72022c21d0082268c0f88911134a20c466c820905a20b1c36b8045132e266c4cf8557002619d44ca85e7080e197401488ab195d0116000869d133e26544cb8675002620c4361804511e21ef2269c99b12561acc2c884d304cd1ad64cb8999133e1674009867c8d3b269410482d90d091a260208b6c88b3116418d4685934a0ff44d94683957e2692336c9950be217b44dd81c28cab2aac549463186e227f230dcd19085510be67b85ef085d167e265811f133219e42cf460d8996195465645d186ce17445ce45078a0e2692303cc49190d12c65d784b08bf71d7423385ef981633422f5c37917ad17a614789d6891f2654265848e85130f8c14445d98c4a28d21b3c36714a62f3c4f58a9a8b97267c2ce867c81af238406b8264829f053c4cc43db97d20f6c4cd45a3976231221edcb9907b61c9c6008c868b2f1554651456d86fe33a22b5c209056e269c40b88f10dca230446643c187ae24ac1e042b7933e2b0c2b38201041223c414086e50ada2b0c1048281166202ac0628a130ad60adc5f6456b8412169c10088f10dca22e4384856b08fe1b1c581456d8b562304384856d11e21b9436b87410d86024a2b6c56d041a024a2b6c6e5160611fc4c789968ad7263c4cb420583b623c445b8a3513060dcc2d189990d86238434d888d00820ca418b82048acf268c0ea83cf1a21158e009875e8a97077c4cf4549938e2bea2a3c997165e1d84368453b94de294a29ac53f14b514c6178801d03c23472283c2f10402141a288ccbb13291406278852b0ef513b65378c8689d7255c4d2429f82be056c4a1429991c20a6414f8b628977268c49e87a0849f0e9456a408397aa0174041424d8c5622b441e83ef04d220cc6e18da71b6109262ce8406848f09341248247049e14ac18e4227844e294c5e789eb189112c60c88bb9179e17445ce8c48835b213c0d641b1873a0e944288189036112be1ce83a510a22b540d8449b8fde2652242c6f1132901ae035899e88f712144cf440183221002233cced17c1115e6768be2885f33b4439441f99d62f8a0a5c66d029510763368cd6882b17640a543e998422e521edcc2118d10e9e1d38bf6875b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc466486e10db2028c5118cf7025e021405b8a6b028205840ae8b63053208cc15a81a3092e17c42f9878101fa010a042c46107c2170c4d389970cea267427d8a2909261fac02c89a5004a0fe432c883b02420bb43ac8d430a121414597819117622ee429d824f021a03c45ce8c49180229bc4d482f1014601046ca867b07fa372c615825b179a332451185a5085a1b640b2814b19ee04bc6d38d191bf21b84158875707ea110c5b4866b02a2340c1e787870f0a056400e81d304f617b42f8839f01fa0984021407387c228a424987eb00b219d44ce81210eae16944d2810d08861d643358c010cf6350c32c86e111e2028c020842d1bf201cc4ce83e314de30042f289e900760a245f4829505360a8c6438d0316c62f5c2a08153197e091420e812e80e701cc68187870f0a02142988291013a1e8c2f8408594d602dc0ac4073934a369c68c86d906fa0f8c6a18541010a007459d80730c5621d403e8b3d114e30fc6e18db1162a2d3c69d8d250eba17ec5118cbd199232cc2318a45038228c2042c6d90eae23841328a6b02a602dc02d874d047233244c78a23013a02140a84205868e169450f419b894a28b2021c0430ab9056637088e104ca33a42b6805b11ae216a0a8c75d1a4a21ec59e8151003a2cec0ac41518eae29bc470826514d6054c04481a503362fa41a18c8702a217e20acc62b069505465eb8cbf01f504be0208df911e21b6424986590fd62da460080190556179465b89b517d20764643878717ae340c65f80fb0eba369c2fc40a38c862824244408b839207441be8319123623d4486828100ee1894102407190ae099a035c63d0eb500964cb86750b8601ac4d189a5133a022c01288cd09f628a41f0846108aa116c03881511352172440b80a3064204fc4b1812e82a326944d1899d00e223344d485c9102e0ecc0518321027e258c1338791045a2862097caa506e5028e4d28017023e26ac23880af012e02640518a790c460bb417989a1186a29841e683c902b2054c2b1866080e301c40a8408b8436364c012881f125629bc4668997165e064433a85c317622ee429d824f1802141428484fb145219c433d806b134615846828d4307c2118437086d908aa116c11d81210b2a16946158165173a2f344d48c490b92180468d8aef076622146458d1915e22a246048b991992052c51185410eba21d46928b3d1a762d3c58a812f091a26a447885c9099a207c4668659006e13a4469891305ee131c0cf8633011626dc29782b30bba32343d9412f9bee04bc0638947113207c45708865192a1e3466880fd197a0e54659423b85ba26a210dc46107c2170c03589a3132e28a427d8675084a1334012881f119a2674338867b0dc210e409087570436048437084cd103e24ac46689a3134a19641e78465038604fc037837315ae1a9418280a70aa21d1c328421b852604bc4d485c9128e00a424b813f06e61a940f980a713de07c2012c46107c2170c03589a3132e28a427d8675134e10945378b9d1b2a2cbc0c88bb1177214ec1278c01133a1d844d28d051a86196422a823b132e116c22a86e10cea30042e18bb1165e11841f0806b134628a427d8509134e10945ce8c4903222ee429d8a6f1b2a093c4ce87610ce219ec4d285611a0a350c2668439024216943ab8c2b02ca096c5e6814b0a8226a441488f1094e23c4414819117622ee429d824f179a267409087570dc229bc5ce8d95134e30044d185611a0a350c4d28659079e086c014849d004a04fc1b9421b9b96369c2328b190642070c09f86cf0abe01bc1d88cbf15ae17ec60388771a1a2cf46938cdb114e2d3c58a8db11b8620cc1e8840b18fa20546df8dad1b36226457083990836095410d8380894f37dc09c8d1910ea2cf425a89450a021f9c3a3879b052e369c25382f10e66275c1228069144e13143da44a79712372c54789a30cb233244c78a230d8602741d882f3090e04fc27782d50e2e129c638423b935637e40388bed079e30ac4d48da71b9605dc02b8a59186a12bc0a583090a822e443ab846516320c840e186cf0abe01bc65f8ad7047513161f38942896b346459789a30ac234146a18bb10052369c58c83210d9e157c65f88a70bf6349469d8b4f162a36c46e18c571b7e36b46cd889915c2183c603446593460f3c4d282d505ae12e4333892f19f200e40a980bf015e02dc0d28abf058602245c744399a52265a212c6590b2a191a1d1ccc919410ade18488b283bb048408f83d880d7170c5d8800b0cb2124c4d489970cf619c451484fb0cea14242828b2f180206445dc853b075a093c42887eb021a070c02c80f108862e745378c49191630240358659092624f42f680fd0d5e23343f5805903861b841ca84c70e4101ae5378c0117d2321c1f484170cba30045378be9190e36544d384930fd619645b4899d1a860df43708c2b07b6052c0358df917e22fb466481770db2288c67b81dd127624d4647849706060c246d389e11b9629a421c8b2d0faa2b720eec99d134e2fc447889a517da05dc6648df918560b5c1be8d9509261fac32c8b691a8617b44e580fd0bfe26d407684c515e22f5c65f80fb19a2115c43b8b3d056e15fc6878d271a762d3c58a81dd0cb2169417a41dd8746156423284b50aea0774252861b1132366c2128dcb023e0c0c53c836d111a30f45cf41dd91e2) (ReplayFast.packedGroup 6 0x120414d419f92c620244bb4137932a269449e89a912ca067c4c2830d061e188c18c806514ba0d841a680fd058202f405c8136833f1abc49e83230082004c40c8037141e091c1838491090213642c782630fd2067c3a8854d0ca617da183c973089625d447888a90b610bfe17f8455132d0bfe4cb899501be2a244ce89a915a619d417f8cc511e21b8444542ff971a26a206fc0df134903be32b88dd0aa60bfa06fc9a301de265406f830708520e34664838b070e279c6a186d91a0a26a43008da716360b245378c2b0642265c4d480df1346265418380ef071a116c0448322864334642b083e3132e1ce41918b2f078a117c22a8d930c062fa41e683c917622e741a08311181e06b406d804d054a2f344388cbf0a8217ec07d88751a4a2b842c58b3d084222644538b151b3636c46d68dc31b7e1b541e8840b18fa1b2440883590692270440782bf10160bb42bf8a61007e2be2183c30d061e0d4c0eb40df81de350c4ca89a313521804183899701de26544d189a908b62a2406f808906450c1e54483e3132e2cbc1e0845f08aa2ec406f8b1b05920e745378bb914a60e9442889a30e72364c66485611a3230ac36c8d051b4e26a417b83231966077c5f489c109662e74607810110e20a945e68577009a15040348cbd06be15fc43a8d2515c2162c4058b3d0842106440788a7162a366c4088db1078e370c20740df861a0c3c5248b5681130a6c06f808881df26a44ce899708b61154569867512c603ba182c6530cde184c34543018cae16542db42ff8f8a25c450642f7823e18c2162c21712350aee367857e856b2f5c02742b38566132c4cb42b3804a1964325417f8c46209c48d40bf935620a420283b902fd02ee1f182f10c420df418c8ba704be07840328077017e02ec64f42b18b4a05fa120c9ab0a3e1474280410f8482090c5138d1c806336e46dd80310abd03be4ce89a911e2205c14187bd021e01e2018c893112a00c2073c0e701dd0a8e4ce895913590a6e2e482dd006e0dca076c0ed00610a4623085b902c6177a144c0e701d625d2021cc01008509ee4d486c711e21f0c0de8396832306441278a6f014d05362c18bd6821f26a454a89db0796128c4cb4075821e13dc0a68075095908ee1e48660845b029c39381f8843b2c544538df91071029e64580a6810708441fe8d1280bb025c0ff404b934e268c1e7837f03aa0b44299804b040201741258083007a08aa09cc5a50271086e46b836d02621a9c4d342199b7236ec2e7889d147905ae44c8db11b36370c6d6816b156908164788cca8347325422b41598cb2249c358415191e216ac461414f93461da410e4131934e1abc402412f8f220f5c09841298fce14ba086c09b0c8d042e10484bc816f081c48e40a7980230242c183e8809707541e7804a80d332f42fd405391e21762021cc8b060d00962e183e10cb211844d280250086265c33d8671145213ec33a899d119a03c405b89a31352014c02189a9134a00941fe85c880a726ac3a9857b099a0f9c4a38053099a19d44ce8a290ce219ec1f08069102e2dcc1ab810b0e7d01a60a78153020e241447885c90dc2125c1b1835d00d22e1c23f809d00fa247415d8c6c80a704a448282dd11e21724370849706c60d741ab8b6700d2014c0538b8708fe1b0c0ed807d06e606fc086813e825326ac1f0815316e60d5c1d5410d9236097a085c6590e5618e41ff86f50c1503c609082f4816f265c51480430a0a00944d280b707fa17244d440b793560a4c347876d06e634a2044c92b15dd02164d287ab058a0b643ac4059860204a2021c0251a8626942e18461134e36544cb84fb0a122cbc0218059010a042c2d289a90272268c2b08d05032219d45d88bb90a76093c6158bcd0b2a05945ce8c49133a3004537825b0296150468c8875167a26ac1f081210eae13346fb8761145219c433d865900e62c6409f83210d9e0dcc2918cbf0d8617ec6928d3b169e2c5445680691b9630fc6e18da71b610216694899680d323c4370882907c21d5c1ab806902a61ed40af83e7128e250c68340739356165454786e11052048426689a30cb200a416a8a71132614043f387470f360a5c34182ff017602fc09b8a6b01fa30bc06e40598086268c2b08d05132e2cbc0c886750b862ec45dc853b049e30044ce85050a1213ec3b08a290ce219ec6ca89a7004a350c4d283e10cb211841fe883b07ea0fe41e78dcb021616542d28c2b02ca2e745e68a6f024231243ab89a91b4e096c0a5854100b22c6409f81c306421b3c2d5826300de148c65f8ad7180e17ec68688771a4e336c6798b3d169e37e44538b151b62370c41983d107de31f440a8dbf1b5a366c44c8ae1095626a44a786e108aa23c43618399083609543e081bd043101664d182d513460f3c06e8667125e33e401c8153016e02fc0d28089051e2afa021c99709f628a408680f11352081423085c3134a00944cb84fb0a12141459781910cea2ec45dc853b049e28a408680f109261fac02c8b9d189226a46ca89a70cb20ff441d83f507f2372c615816504b62f340a58073132e2cbc0c886750b862ec45dc853b049e26940128c2b179a13ec51484930fd601640b28a6f173a31244ce825b02960f842308659107604843ab83fd1b960f8c1fc83f51a861424282810d1352110c3ac866b0ce219ec6ca89a705da)) (q (ReplayFast.packedGroup 6 0xbc416b81c080eb26a4414892d08ce251c4a6806b133a273c5ee899708b6285c47886e106aa1cfc05f8b29171225141b98b65008223440c7890718ee125c03f80750d420c7c3cd408b9352022c4d385c882af08044d182d906fe29c406581d50905022e4ca8461134a05fc48d89a911e2265c22a808b18562c6c1648b9d06ce0e945f48c0f179a07bc53780670b3a2ec454d8bf308a60f6c0a581571a0a150468c89a30ac221d42d281a901e206bc16c8dcb06fe29c406581d50dc21b642e485931b2a092c12c8c5b1992263c5788a2308fe1b0c06f837316ca349414088ff0c5234ec59784fb180210440cf8b43197e03ec4038abd1016108420c8b151b362adc6fb837d167e2d4a0bfc9a911e2265c4ca808b18560b245ce8367074a2fa46078bcd03de29bc033859d17622a6c5f9845307b6052c0ab8d050a8234644d1856110ea26942d281a9035e1b941008b891a86332451180df1a4a34ec5a7842302fe1b946158cbd197e08fc4c781ad0d8630045b285e682ff33440e68d431b9634642e4817f0db236546fb81c6839b269c2e441c7992a05be58a816f156d06b65ce8a6f165e067a0bfc37d0ad5055e4cb89950116019c2d385a513522b3c0bf837306a9022e4d4808b07b21b82045c461134a04840458051134e26a42e44055934600fc23c40519346265401f82d9183a33e40ab8c1b035a0144551891b062a0154213408b9352022c4d385c8811726942d285a713520d1c0908997035e265401f8c1d0ad60dfc4ca89a50b4a169c4d48347132e004c4838829125a119c4a3894d139e2b3c090803f05b21184478808b15a21b844c986a104560dcc5c4874d031e122c388807f0f5a184414b8b8683830be40f28ac5053106be4148995133a2b4c33a8a85035e06a403388ff1666169427f850300262d9409583cb0eee33fc0fb81f30c32184c493800911e21a420d7c829035e2674035882912a2265401f82d90b4e04842d2899d0cea11544788cc700f200140d689a6835f23c439f41ad925e05020c7cacf105d05fe26a882f0a0a23fa0b7cabd172d05a660b820b182905365b9866882632694161809714f103be4ca804f01de2a244d5881f06621b945b9884881df013c4d589a90c0203bc6a18b1b059226544cb845f17622ee442f8455199229bc4958df719fe1d4c600824f1a3204c44d18d050ac22cbc0a68c2b04ea05945e68b9d1536010c0a58a2301be150443b8d251a762d3c211813d1b262c54063889915c21b644e08c95020227c4668414d9352172209ec02905b904c64d4876d0ede13a2077c04f0525037e3ae86d881a3037453540a5935625442bd4089829a32fa02cccb3180e1b4c22b404f809e265454489a90b91013e4d488170c0229bc06f8b1b059226542308cc9069a05dc0ba8c2b17d20c444d28d43132e115422d8a1708be2ec45dc8a53181e06b45e6804f132e11544d280df069a05d40bb89a911e22654230803f060e15ac04d8319057e01640bf8089132a1abc08f837106d20e2c1c384e7007e205c17681c1119a0294020829b01a212040e48b8c814b30d411980ef171a310454840899346071c05b835880b326a42e4404f996623342e486e10db22ed420a882702fe33dc27382bf011205d44ca85c902ee05fc27386e1009e1de402c89e10a9a215c1a9844a809f17244ca86af058a2434000817502ee05fc2738c2b16360b245f4831114de2ec45dc8a53181e2f346648cb3176a06b420a86d919ee209c46689ed102e180468c82f305da2cbc02785c90d5e047c37088cd102e0b5c1b6872f06d20e1c05285c906da047c37088cd008207ac14d81ed02d2122c417806103960cbc25d892102de04f2052cc35187a08cc1968b63035e00e409e875704ca0aac0c7404f9b2603bc5c683b312e604c45ce8057020217fc26a8481194a013465e88750082013c2bf86d3167a37e422b861b1a4a226469d8d9b169e2c544568db31b862ad436a8dbf1b4e36b2044c9a31a0a0fac3ae809b165e0c8465e8cd1192a34346938cdb10f62d3c21180a5011227846fc8a470e8a364c077828918f62c545ce88ad009a15fc18d88991b3636cc6e18ab50daa36fc6d38dac814b30ac58d82c917d20c445378bb11772294c6078bcd199232cc5da86d91a0a1d740d6841519ee026c4ca8b2f064232f46688c951a1a349c43d89a319b62d3c21182d502ea1724162817702fe139c4868827023e233440b86011a322b842b08055113214fc45680a50b9200a416e40a59b2603bc1d989c10512366c5ce8c7b055636cc02688e10afe177c4058349101e223457c833701fa02946fc81cd075209c21acc6e10e9a2a2a1a9c491157508ce16b8c3d065a08cc5b181a502850c8602b83210cae18a21a6c9a911e2205c4ce8283132e115422d807886970e945838a58864330ac58d82c91772294c4ca87bb00862f445c28c370da10c365eb857e860f2694598844680f32a544ed867515a60f2c2b484a300f10c0647388c510fd0bfe59786ce848f233c1804023804630da0cfcb1b15362654643893e826f0c6426e4077863201da06fc9a90b92037c22a899681bf0bfc06f899508c22a244cb845b142e26944ca899713520b1409b89a5132a067c186830f1492075a0cfcb1d132e24f4191804100260a6c24089c0826f04dc5f688f10dc201040098819033e) (ReplayFast.packedGroup 6 0x4840c08161132a26a44d2807301a6014a0c0c0f711fe17244d38a8f14e2032c67c808a8163041406a89cf074224ac03689a7011602c467c40d5820a26941788943008e289c01c8153071e0e2411c824500fe065c4eb819901aa0a3c28681a70e9e0f520bfc2d5053e057c0ad83a100da022a0a9ca77053e09140a9416f9352268c4cb8161099602fc414892d08ce1b844c98588817f014c03989a9132e0584265865912b603344d2854b01e2041405f89a90b9102fe4d38a8f16de2234370815f02ba02fa0b0c05300e626a44cb89a5132a18841788829125a273c4788161135217220b0c9a70dc21cfc1aa8b29077202fc1b9837d050205840c740f781362ae2039c0730b2a166c4cb407381ee196403980f1132d01ce03986e080fb146424681c280e701cc07b8659135223c4414807517122ca403e89970012132c4c988d1048204fc50986c30e7a1c0c2cc41358e7a1f0c3da81bd030101f64d483b911e22ca45c4807301ee19644148013132e002409a8923122201f424388fa826b26a44cb80f7002623c45948b89105201cc32c8075026a1afc3618aaf090e19b209ac73d0e061c1c3d38c430c9501f64c988d10a2101ce37089a900e6269c2e4407393522e244788b2907b204d407b882900a601d40e089a5132623440398923132e0024265890709e2125c0bf4073905223c446888d70196273c4cb800900fa01cc16a80cb0cb20f3c33380dd02be00e409d8aed0b2e076c2c884e109be098438f40738c1a0024414824100e61fec28041358dc2268c0e040f7935203dc4d385c881ef26a437081dd038e268c02989a9132a269416a8a8f01961b642b08d05173a2b8c1b383a514de20a46648dcb1a3224dc5d88a9b19161b6c2e48d9501ee0f8c1f283a11a86369c6fb8aa302be00e467c835b034e30ac12d8bcd0932288c06f88751a4a2cf469d8b4f162a36c44648c3f1b8636e434986ab148103de4d48b8900ea014c41488f1132a071c468899316522a3c06589a3132e002407b89a900ea014c41488f1132a071c4d285c91b2a268c59489931712234454780cb132e350c2b08d191a0a332436c8b9d15c60e741b383a510a229bc49b8bb11536322c36d807d19662174438854110ea2cf40048dcb0e8e1d2c13081af02be00e42aa8aed1856096c2c88bcd1446037c65e84f11a4a33444838d3b192a134c0b740f7889e1cf436b87fb08fe1b0c04e8d1d155e2d94482803919f223fc3388c7709e204d42cb407d951e032c4cb800905aa1c24227873d039a1b5c3fd847f0d86027403e8d1d16ca246446f88ff01ee19c456184eb0a020c2448e41cd889e1cf436b8ca6838f1b840e0c9a9105224b42338947129a01d45c480bf0026265c483899311a2125c4db817f8ff6113a0a4c6750f91014e02985950b36265a029c99d00a6155c4cb41478b3a0e6a029c9a900a6269c2e44053935220a40a489a9133a350c03589a30ac234646828b9d15c60d9c1d281890e4e2ffc5378829132a014c5ee8bb11536322c60481f9073a214c20b8c2b1926052c2a08875134a372c0908157196601a465e8d251a762d3c211817f133a26a40358995024225444cb8675002623fc0a3417f9bee02946ca8b15156e366c44c8abd180e2f5c5f48c86829323c439f40899b4e08d2029c99d135202240298996811302244ce8557132d02264d48149133a26a403589a30112004c4ca8a8f132e19d448189a511fe032c16a8cf90ccd05264d385c8828f268c4148a8f1422032c67c8aa305aa2692044cc2b14de2e744ce89a900d620a46e58df7014a05246ca8d4302fe051c0448bb10ce62b042b7893708f618920bfc99d1352265405289a700d6268c4d282d514e233fc1eb84b9151e265c33a890311fe32e2044cae306ce0e940c48bcd0362268c2b08d05199226743938bff1a322a6c6458c930296288c06f85411a4a21d469d8b3d169e2c5455b8d9b11322af44cb867515a62a1441f8c95011233420a6c25716c5008e60483770046322a087ccbf19a22ba203ac99700ea009432c84cb0c9501d64cb80750b2a166a029c82912d60b8426a8052816327240d381a505e2268c513838f07120a3c55f89d7016208bc0cb40d39052034c37282f113460b5453880a10a62022c5358a27034a069c1c78389047a17a2069c9a716e61f32050c14d0195022e298826480eb26544d2807513460b544d4882917ba265c23088f10b922c9c37089a703ba29c4065817f0142265c4ca89a5135220a45ee807511e22c9c2e489a702fe1b840ee80cb1346350c04582f1021d02866a1808b05e214c455c892f04ca29ac05085df007208e40cb408b932e26544d289a9011620a45ee807511e22c9c2e489a702fe1b840ee80cb1346365436c84550ac2341458d82c9073a2e741b383a510a232cc5378bb11536322c36d885d1b96346466488710a8221d459e81af003a034c615825b17d22f3465e806919a2349464a8d3b157a2d3c44c8b151b3636cc46482ad101e202c597804d0afd06be4d182d50ac234146458dcb1a32199c551819d1bee0f5c5f48cff0b1a30040538c87176a176c06f8cbd1a4a334469d8c9502df2d3c0b7417f8dc2077406589a305aa29c4478845508c22674569867512a22a144458cc7152600144978a6b035223fc59984ff1572090c63a416180fe2b2a0aec15d02c2))) (q (q (ReplayFast.packedGroup 6 0x37e46e5825b197a334464a8d0d0b1634845a78b15156e366c44c8d3714da2cec0ae88e1035227240c380d510562c9a019ccbd1802334464a8d0d0b1634842088d430b9236546e58b4f162a2adc0b78d9b02d22f4464b402198562e7457180b7004226a4019899702460d041278bcd02ca29bc5d8808516322a6c021814b1992288c3b080470ac230046fc8dcb1a32369c09d80471b4e2c645d884cb0ec2158432c8a6f173a33246fc8dcb1a32124c03e81c30a36157c6a18b2f0d9e32fc0878cd1085e115c43a8d251a762d3c21188a7187e370c6d88b151b2a172209dcd050a82034c43a8d251a762cbc367810f157a108421185351a862262042c02101be26a447889a50066265c26581d5008e26ac1e7865906fe0df42b586e10b261d344c7847f0d86069c32580f1089e13f409d86d7010a02640cc40338dc200844d184931a0602dc6008659008e26a45ce8ae314de30ac6648df91b9634644cb876102462ec41a08165049e2f345978c490086052c06985411a4a21e40198b190d9e043c686858b1a42350c5a7842317d206bc6ca826f162a2adc6cd88991a6e34b46978a6d1676063a0d7c8f1127a17d42f640339a32340c6158b9d15c602dc010899702460d041278bcd02ca29bc5d889a9134a2cbc6248043029615040698d2510f2268c2498659008e26ac1bf80df06fa37e46e582d905ae15ac01f8d43035e365459e81bd001a004408e8099006629a427580cb06b6313c1fc82ed1a760d0c5a78b15115a30fc6e18da71b6106f602389ab01be26a44d2802113460df42b589970333132c32c88f10c8e192c012867b037a11fc361819906e506f616c849306fe263c39b86d709d60c240e48b7d0cd609820d7c8f1127a17d42f640b7804203d44cb4021808e26ac4d289a911e20dfc06f837d132a0b642b5802103aa1b842c9874d132e263c23f86c3034e113c36b84eb061202da0d3c8f108c2116c48d809303330a0459f869704bd008637080211802011c4d480df165e265c6a18d0318562e745718367074a2fa46078bcd03de23c45378cc91bf2372c68c813717622a6c0cf825b197e043c511814b01a610bc6868d251a4221e42c58b4f084606640d78b3b1a6e17240d341af9a1a2ec44ca8be9007e011c58d88f106fe29bc5ce8cc91bf2372c5e085c90db209bc4038c15182e05a411b8635089603a42d841a79132365429f8d9b156d06660238df91b96048445f8d951b4e0582010c6e10e4e011c4d489971a86340c6158b9d15c60d9c1d28be9181e2f345f981ef11e237e46e58d19080a04dc2298b990296034c2a08d2510f2054c0908199003a008459d8d3b0b922d3c6ca8423162a09320cccd0318562e745718b1b06ce0e944ca8be9181e2f340f7872717e626a40238997026e114c5cc814b0a82034c5d88b2f1a8600fc1bf8a6f199237e46e58bc1009a043c6d381611b2a172209dc9a303aa0dfc01f84b905ca04ea0c7c7e10fb62b3411b8806830f2d9431440df81be195c2ca82f5132d06062258bd304cd05be2e48d950dc230ac6e58d19026e2adc5d88d9b15362264643830d0855037e4ce80df01ea265a06fc9a902de33246158b9d15c62c6c1b383a503122f345f48bf31926288c0f7814b01be158453789a9133a1c9c5ff80471bf2372c68c86e1132e2cbc09b8bb11a862a6c6438bd7197e043c668842f08ae21d4692858b169e108c2e486d91b2a2c5455b8d9b113210ac4038b4316822cd40cc824c82df269c2e440df81be267407a899682c334646928879167a340c5f389a282bb33e45368b3b189e31fc47080cb0e96050446b884c81bf26a44cb8d191a062e745718367185606c41d28189179a037c65984150a8233245da86d90eba349443c85c91b2a1b845378047133a1c9c5ff8df91b9604dc5d88a9b1916324c65e8cd1192a34342c584111a8609bc2bf8bd717d2321a06fc6e11a06037c4cb8d431b2a34645ce8ae306ce0e940c48c2b179a06c44ca89a717d22fcc649814b0a82034c6928879167a0dfc01f89a314de26a4478899d0e4e2ffc66480471bf2372c202813717622a6c6438bd7021e34342c58d21169e2c5455b8d9b113234dc5368b3b11c203540908153916e20ac3b14137880a16744c1882b1791037e4d485c881ab34b469787db01962bb42aa8c4f00062d22069ccc91446037a05fc07b052a27e2058c201007a094416881d506fe08aa03ac621056e0df4486813680e7092c0cb826480db0bc40f0872f174d014e0ad815c808f26a44cb80b1008e169450f40479052014c023806d125a273a036c06d1352265c4d280730162196407880cd02de014c265826d001220a402383e7139e0f741f183e51256249c49189a70dc2264c1208511027e01bc558810910fa08c416584b6808f01b44d48997134a01cc058865901e203340b78053099609b40828075053e250c43e80470212054c03f833b0c1a133437088291326132c00488f10b6626dc29587b31562223c313813e80db26a4414869500a602c44cb84cb04da01cc066865901e226a4414816f134a02fc0bf887d020e0b54082807501aa273c1d08187125601b419f89a7011602bc67c40b1935220a434a89a9105223c439f805300e626a4414816f132e26944ca816102fe0b5403a859d024202c402983e1132a05bc4d489a505aa058403982f10b3a) (ReplayFast.packedGroup 6 0x5741328245144d014e02389ab004201644d2805f0c420df402e8cb300a630ac4cb8b9d15c6172c0b28341049e2f3420a8065132e03c403985c91b2901ce01080471356269402c80751a0618841be805d19662e745718341049e2f345378bb10cb22a6c0218069197a15046008be91a86265c6fc8dcb016e06b436940658b92014c02f8c2b173a2b8c4cb85cb0682093c5e68021008e26ac4d2805900ea340c0b2862106fa017465984150a822fa40328d431b2a2ec46fc8dcb00e6265c48388f10b96011c02c89a500be008431089ab05ae0df417c82f107c6196433584c912b6192c082867b004a04ec43e80b90b560a045228acb030a02ea05cc7eb09261b844c98b27111a03f42f685f3126a31941308a970ff61e6c3a187d9051902de36c8c951b4e0582051c37d0c420f8c0f08141041e0572047c105027621f2039cb9d1a0632cc0348cbd180229bc6d38161180e2cbc0cf405d934a0174095406597622e7454d825a80bf265c4ca865901e2265c4ca84cb0fd619644bc8493138a2e340e18521093e048c02389ab134a0084178805907c6017c40b893d119a1abc4b1880910b2189c00288e115da0c9c18983bf12b6041443e88bb04ca06140cb822f0509017e4cb8995099619644ad8997132a132c3f5865912f2124c4e28b8d0386148424f8123008e26ac4d2802105e201641f1810500ca0dfc1258073032e07840e88c4700be26140474065932e265426587eb0cb225e42498449038619ac370805f143e192c452867b09f2028c30489cb126a1e04366405f8dc223c44cb899509961fac32c8493038611244b0849f13262c9c46087070e1e23c44cb851f0926132c32c80471356269401082f100b20f8c325867b09fa0094632874319460274470829f05421992029c0530b92269a029c997016e03d401089950156011c4d5805902de026c26a805302420812029c37d134a188417883e300be278c0c581830c6e2b2c142806502aa13ac05c80bd00a5017e4d282d706fa188417c82f107c604140a9805f027607840f188bb121a097c11e8065017a13aa0b7c0471356269416b805906fa008431089970cea0be417883e3120623fc029805f13c6062c0c1863715960a1418c806502aa02e43d5405f820a017c0a9413b82be04ea0aec2f10c422e9a0a0c2f107c607840368309174d014e67c8053028102ee4d583e30176078c184872f037e0efc470832506522232017c07b005e064a0a9c9d7050a00ec0c6829910f904ee14c866280b301644d44137904217f2042c58b010a349206fcd1910f221d469285611a0601a2062cb9d06ce324c5f48bf2810b107c2f7845680b301642e489a680b326744cb80ab00b2048448184d5040901664cb899d01ea265401089a50c42011c4d5867500b204ac04d809711fe021202ccd1918562e745718997133a03d458d8367074a06245e681b114de02dc5d88a9b1916324c0a58cb3197a107421780591a0601a469288791346350c59789950e4e2ffc0238df91b962fa46438bd7180e34342c58d21169e108c2e48d9504de2c542948ab716862d046cd80d90a5a320202ccc2b173a2b8c4cb899d01ea2c6c1b383a503122f340d88a6f016e2ec454d8c8b1926052c6598cbd083a10bc0238d43165e1c9c5ff8df91b9634642b08875018a2cd43f88da700b2301c6928d3b169e108c29a889908562fa41d740c58b92265c5698b7f18562e74571899d06ce0e940c48bcd036229bc05b8bb11536322c649814b196632f420e842f1a32158443a8d430e4e2ffc0238df91b96365459e8be91b2a2e7454d8a6f1a32321c5eb8059180e34942c58b4f162a22b461f8dc31b4e36c2055c0ab018a169c5ed40b797ba172c2b98aea810b309c0ff40218042165434389968067314c28740218042269c4d485c880430214019856100421b646598b9d15c630ac6648d191352265c07a8123068205941d28ad510e22f345da8cf710ea32cc6648b9d15c60d041d28ad5179a2ed45d88c010b9236542b08a6f008e37e46e58d1917d22cbc6248043190e32f41af8cd108ae349469d8411016e2af42108b15156e366c6a18898816f17246ca88f10cb21b840238df91b96346424987eb1a862da45a7807d162a2f5c55b857f19cd021601089a90b9236545ce8ae316360d9c1d280330ac21b8436c8cb314de30ac66480471bf2372c68c8997026e2ec424c8a9b10ea322c36d8bcd176a2fa412d8cbd19a2325422b8d251a7610446d38b2f1a8634645a78b150a6a36c444c88c9085630fc2bf8dc3009a36e46dd8b35020228e2019c0211352172447889a300661fac2498659008e340c37086d9185633246fc8dcb132e03d45b4812302ca350c438854100fa2fa46ca8d190db2340c6598cc9173a2b8c1a083a515aa2f345da875d1a4a21e459e8bb1180229bc5f98c09173232f46688c951a1a09bc2bf8bd7165e181a03ecc15182e05a431a87ae806700844d485c91b2a340c66486d9185632cc5ce8ae3073a0d9c1d28851096621c42a089a30dc229bc06f80471bf234644cb813717622a6c64586db179a2ed43ae8d2510f22fa412d80331a32340c66480210db230ac6598b9d15c60e741b383a510a212cc438854114de26a437089a3132e04dc5d88a9b19161b6c5e68bb50eba349443c85c91b2a10146a18b3d11e2054c0908995008e)) (q (ReplayFast.packedGroup 6 0x167c3b082091b4e350c68c8b9d14de2a6c021814b0a8221d403b80d31a4a34ec5a78423165e1b3c65f80fb157a226404489950996241c32c864b0cf60174291853f1b62370c45382f519b237dc62b8dbf0dc222ac6d68d9b1b2a15ec4a381f1124a1b0c227837309fa04fa044c2c711e21b5c370847d139a113c361870b024a0dca042c9a7125602444d2899d000201944d3892b1032017407389950996133447888ab136a13d4629870d174501de4d181d5010602c408280650b420f9c1eb816680bf00044ca859f09961964249892d0fd6100c271807712c21d6424f81e706d61c2c37c84fd19d20dd4227815b02be273c178805f0cc501ee65f80fb16bd017e4ca87eb092619644b0849f02221c4c5918081176501664ca8997099626a4017805f134e206402c8cb31a86269432c8c2b120e1f4c325867b00ee01ec46e8a4f02b204a427a407b93460b245d88bb910be12bc1278bcd082a26744d3892b01222654265865912b60174000811f135218046c98d19173a29bc54d8043197a107421780df167a0194236801f157a2d3c44c8b15018e37dc01b84e91382146c09f4077932a132c4d3892b10321fac35782e708ce1d64507858680cb0bc452a81051909017e02f89a903be00ba02fc05f132e01744ca8761099630ac02c8b1905922e741b384af1966093c5e6841514de30044ce8da7135200bc6a189a50cb2000468c882916561834066864b05ea256c5d8867b116a22bc2d28a9b0a46010c65e841d085e037c59786cf180e007c5a78423114e019402e8995099619640008493125a0d1c0e1808309fa272c4da40659346341455e8561113214fc6d88dc300ca269408f821105e2295408282ef058e347464282d308fe0f9c68f88ef0f690196664857f0db2202c4078d9d078e2f9436a8df707a200dc2058be906e631f409f86c90a3601f4365405f98562c641648059173a0d9c1278bcd196629bc4ca8997134a00043e98bb11536010c2578415197a107421780df00ba132c32c864b0cf626a4483852319b237dc17a85b50ec2047c600899d1b4e350c68c8b2b06ae16943ca8347134634142b080691a4a34ec5a78423114e2cbc3678c07157a226429f8db11b862f9462b880f1b7e202c6d6857f1b360bc452a8c851b2a0f9c2bd4059932a03d44cb402f9352017c4d389a5000230ac02c80650412265c4d5899505660ff440b802f119e01dc4d18ba105a20b1c36b88f1134e233c40b805d0dc226d439d87010a9d00be4d4805f134e18046c98001185601640328b190592265c597845910be093c5e689ab095e30044ca8da70ec2132c6fc8d430cb234645ce8a6f1776010c0a5807b132e265402f89a909961964017407b934634145d085610a82034c66488751a4a2cf469d88a7169e2c546d88dc3156a1b546df8dad1b36226455e810f0d9e2ec433c864a80ef269c2a98995132e132c32c893d087a1a0425f848f00ee1f9433d8671093501de4cb89a505b61872039c9a7127a2f644b186ee805f269c49e8817119a00ba02fc059132e26744d289a900bd019658c8997165e116442f899d1b4e26a44ca8761099626946fc8d4300ba017c032894117d2269c3008d931346158468c82c9095e093c5e68cb3082a34142a08875167a229c46e84410aa630044ce8817048e0e442e68a6f17621b4402184ed197a01a46928d3b169e2c546d88dc3156a1b546df8dad1b36226455e8c0717ae05a45e88237107e14c41d14065935226944cb899d00be269c30089950002364c58c8b2f08b2217c16484af049e2f3465984151802369c4d583fd1a862e745378bbb008632f420e842f01be2cf44538065134a085c10a83610c5d01966598cbd134e18046c9805d132a1d842658df90cb22c6468c8817119a0ecc03289a7127a0e0a032c9a31a0a15840348be91a4a0de469d8b4f162a36c46e18ab50daa36fc6d68d9b11322af46038bd70d9e05a45788bb10c4e2a642a288f3027e19545de405f80ba265400089ab07fa19641818bed15ee30d44d889a307ae26fc24987eb1396112c47886e119c101664cb80f51329014e55e816a808f165446a815080631ab43324001800216543438996800326a400085c9134d00865a18b41020214b406c8578800300c402c8021008e26ac00089a300ea2692018c9a9132a265c018859d07d900c600089a30ac234646828c2b173a2b8c1b38995132e03d41278bcd095e29bc5d88a9b0086052c2a088751802017c02c8021008e26ac00089a307c602fc4ca876116322e746fc8031134634146e585c91a862ec42b08a6f1a32365459e8053169e34ec69285fb05fe32fa02fc5c9134d01764ca84cb01d603b2018c9950996312c01840539b2a0222000c9a9000100be1d98382803f34640424001808e26ac4d2802100b2000400f862100a60df42e489a6803f0004010804713562694178805907c6007c00c8663054e369c05f8d030bca2cd41558c2b1a86265c5ce8ae314de37e46e589951632132c07a849302461fac1b389c5180200bc5d88165067a2e3402b834b153636545f4814b190e15045978bd7197e0e142fd816114063252029c3e300f618dc48682f100ee2b2a000c0010b92269a000c05f132e014c26a84d70b56000409082048003008402389ab134a01641be80a307c62f7447886e1080a2abc59380010196) (ReplayFast.packedGroup 6 0x20644958009133a19d42f38c910cb600cc3e285e10796128c274406b9352265c569802f00d6268c4d282d514e22dfc001899d0cea2a14000811f06da032c61b85611a32341441f807b151233246598c2b173a2b8c5978227074a06245e68bb50eba349469d872717fe0e7442984b310e2150443a8d43169e108c6d3855716360ddc6498cbd08da2af444c8085000600bc0008013003e001a042cdf7014a36545fe406b8006267403589a880f7265c13a802f010a26a4000800319b2265c4d282d91a8607bc4ce855716360b2433a8a8515a602946ca89a71bee369c3938bff185634645ce8035023e0e945f481ed03122fcc61b8bcd1926052c03d8003135201ac4ce407b934634140ab85610a82034c53888751a4a2cbc5bf8b3d1a760de45a78bd700f62ff2042c99704ea00044d28d43185626743938bff132e155c58d82c9073a214c65984b3000626a433a8a8515a633640528d95134e37dc6d3802f1a322e7401a811f074a07b40c48c37179a1054042899d000601ac4d44085934634142b082d50a8229c443a8b2f16fe2cf41bb8c93197a01a46928d3b169e2ff444c8abd08da00a42a440038006265c2ca868680bf269415f88f11525015637d87030f21014e65e889908da2af2003c11f19f203ca001c001023e26ac01780071346017c0428003007e0dc41ad8053134a2aa41048099012e0afc31182ed05ee08ec61a40538002000c1b8802f007e017c4d580071346047c4ce89a51552082459982bf0352155417982ed14c20152001c9ab000226a400189a700be001c4d185611a0a18046c98da7173a2b8c1ce8df9005e30ac68c8cb30112332436c805317d20c4442884b310e2150443a89a51a86005c59e8b2f08e2089c04c8097181e188c5e689a1176a015c3ae8cbd1a4a11b469d8abd169e22645fe405381121b646648cb3000e268c2b08d051352000c4d386011b26265c6d38b9d15c60e746fc802f185634644ce8bff0e4e214c25988710a8221d44d28d4305aa2cf44538b2f044e0e940c48bcd102e233407a8bb500422c6c3ae83771a4a324c69d8cbd169e11b458a805281130004017805f151102161b782e880bf26ac00083fd1349001e4d289ab0002047c4d48003134e021403c805f000e0dc4017803f127a265c10486af11e2205c4b98aa9057e026404b86d705e60bb4311893d135627344da849115a603fc57c8c3514c20cf2042c00113560ff44d2405f805e000454489ab00020ff44d240078006269c4d48997000200bc003805f00f21b845448085134a26ac4d883610645021615f86d7089e1d1c4d3893d11e211f43618817119a2dec2d6854d16ca04b432d808480bf1b84017800700022a244d48003132e02243f4805e8113265c4d48ad3000605ea042c7e9168901e615980ee80bf2b4c4ce89a70d5e24f440b88cd171a16b447888d90e9611bc4408c530e3620041c981130609001e00089ab07fa2692001c9ab000e268c000811f005e07b44cb89a9000626ac00083fd1349000e2b88b5907ce267433a89a515120b5433388f10dc2000c445401f8cea23fa003c001023e00bc1b68007007e0d6c00f89a4806b033c1a0401f93560db4181811f07fa0b5c4fe8209187a0e1c1c582cc800f269400089ab000e26741f1899700be01dc2b88d0319921b646158cb3173a2b8c1ce8be90622214425988710a820c0c08f89a906da23c4370837d180200bc0f68da71bf2346416b8bed078630f402b89b102ee32f41b480b508da0e1c1c5846f1a1a226c06d807d1a4221d444b8d37179a2ed400f84210846350c53c889905da14fc597866116c636c41ad888d11920cdc01a8329101e245c0608b5110162c6c3c7852880ef0ff44d2405f9356000404189a4800f001c4d28001023e00bc1b6803f06b626ac18183fd05ae27f41048c3d070e0e2c1664007934a00041b689ab0606047c01783fd05ae30f4003801717da060c4d8817d02ee0da41c58a7905da19845b181a506b606d404f80b30581001e6a180011356020c36c8cc9185632cc5ce8ae3073a1c9c5ff8853096621c45978227074a06245e68bb519ee047c1fe86e1135223c44cb8675005e07b46d38a6f1bf2346407a8b1b018a32f406f846d003e2d3c211800707ce222c4d680030e96185c61b8b01131e11fc5f4837917ae15fc21588990a7e36c44648337069e203c5d8880b053a340c03f8084800f346400089ab010632cc4cb867513522cbc61583fd01ea2c6c0628cbd08da15c46818d0d1a420c0c1e18cc9173a2b8c11383a503122f345da801f0db20e743938bff10a612cc4388cf701be350c5a7842315a6047c1b686e111e237e401780ab00be36541418195102e23341968079000e22342ad874b08de0da40b187e9044216bc4c78301100233d423f807f1429017e5f487270002047c01781ed06da369c5ce8c2b00be000c01c815f165a035403b405f962a369c6d888c91a32313c69b8899066e2ff4407862b10162cd402f408588d60a2a03bcb3917f9017e2f5857e80b3191c56485a7056100be02c8995056626a401789a50cb200044cb84cb0bce167c48382f50fa6192c4ce83e100be268c042899704ea016400089a5005e26a44ca82b3132e132c48386590c96179c4ce805f13460b442b08d0518562c6416487d317622ee442f824f179a12bc1f08c0105ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0958040805b000c4d48997134a00ec0168040805300040178005132e26a400189a70052026c00989a51552011409580408053269400280010412269c08f89971352000c017803b0052269c01d89971352000c01680408053268c0ea87f70e9a011415f80290dc21b5c6948067089e11840284045934607543fb82d9023e0dc401f835b07f60fdc0228abf13a624c403783d30ada0534497404596460974147403b800a0004104802f023e055c041808b066100164cb8275000900ce5638b648017268c16a8303079e1ce42d48175092a2d5c48581cb04fa274a003c00b10a22fa41d340059a862e74571839d14de32cc4cb8da71352000c6158d19006a0e9442884b3000a180400389a31a0a1584597803b1b2601b466486d910e2150443a8b3d0066004c26980a5049e2f340428d251a762d3c5fe8899157a11b465e853d00e100ce6d389a9000a180401d8d931a86001c4d185611a3234146158cb3173a2b8c1ce8003132e00d41d28851096601b436c8cc910e2150443a8b3d114e269401782d5165e206453780331802093c5e680851a4a34ec5a78b151b62370c02289a9000a180401d8d931a86001c4d185611a3201b46828c2b173a2b8c0018997006a00cc1278bcd010a349469d8b4f162a241c659839d074a214425986d9199221c42a08875167a002400089a5005e0b54597892b00be024440c811f14de196415987d3176231240218cbd08da2af444c80c71bee1b8414d88cd11e21334140848714f60ecc3138053128e244c24b89d100fe0732029c31d028a0cec289852f0dae08a405a87c3092a027405780ad01f20d444828142808b2c6c0228043197a11b455e88991b3636b46df86d507a20fbc63e86c9102223342e5880f00422ec402940718b46010a029c2bb101501164d48819189210345d88b431682040433e88fd0b76014a019c003132e241c4d480090002269401782d5103224ac02f895100f6029433a85570bce03bc32d80330f8a07f407e86050a161b5c24a8131042a0c3c022406d8002269400389a3005e265c178821101ee01b42e58bb080db369c4d480050c0200ec6c98d43000e268c2b08d191a0a30ac6598b9d15c60e740018997006a0e9442884b3000226940178a8900f6093c5e684150a8221d459e8c0105e2084407b81271bee0b54597892b00be024440c811f14de31240218cbd00d2349469d8b4f17fa226455e8a1d119a172c01080650d9e09b458d40538c8a039c293403b8002001c0178005027a26a2003c9a9000a000c4cb8355000e13542744007800626a400286af1032001c50789971256119c4a68947120e1a8416f849705f5007e35780031032000466c8079022a113c4548790800f000c4cb89a9000e00b40204007800600144d48001005e2a245a6876d024e16142744005800626a44148001005e000c02f8997134a269c01d80071bee36546a189a30ac234646828c2b19662e74571839d006a0e9442884b3023e07b416a8a710db201b466488710a8221d459e89a900122cbc5378da7003e132c04d8a2916362a0400289a50076268c000802f132e000c4d3811f03da0b5453889a912a2284406e8a6b0052019a002c24f179a02146928d3b169e00a437088f105ea019c20988690c2e194c67c8a6b0a0201f4315800501921d1c5fe840d14362fa444c8043194a2af465e82b4803f0004017800300be265c4d289a70076001c6fb8d951a86268c2b08d191a0a30ac6598b9d15c60e7401a83a510a212cc08f81ed05aa29c436c806d199221c42a08875167a2cbc5378da71352014c4d182d514e2254400f8a1101a1014e1278bcd010a349469d8b4f0052172c0338bb119f23124315804300a5001e4d182d5000e00a4033406d93462694044806181362bea01dc9a70006265c4d4803b005a01062c28355001224b437088f11052059c1b9894705ea21a4329865b0d42140424b87fb089e0fcc22d834710ae16c429287d4805b00040018cd9023e00bc01686e1134a26a447889970026241c02f837d00820f8c004892d1052119c4a3806d06da269416a85a90d0a0da44858061186501b60368281105e12042458a79016a01fc4da858f0c2e07640d4865b19f2125c0408b8680db24b44148467128e241c1aa800906e60bd420388690cb631dc35084970ff6113c4c783f308b613ec0fd82630faa01c201dc00313520d544d2892d000200bc4d3899700be1884544812705e21614046809b09ae2f1c22682eb139e119c4a3899716ca0aa44d4800309ae1134514800104220bc4004802f023e07b402f86e111e20dcc1ae886905ea019c209806d0ca633e453584970a02198c153803b0ff611fc3cd84f30e850236000802f134e269454481270117000c4cb89071352161400083f707f60844178802f0c420e341aa8009125a047c0f6805f0b96016437088f11052059c1b9808d06ba289c0d4865b10d2251c48484070cc61a8428084970ff61f643cd84fb0e8611fc01d8a6b011e041c03640899346047c0f682d50a6229c40458a6b14aa19e447f405380a62ff2042ccb319921b6438a407b99b20292035c06719f1017e4cb8275005e01ac0008003135226744cb8675150a2b4c03d89a504121b8402f406b933a26a4001806b134e24ac67f89a900d6269c4cb800300f600bc0008a89002600dc03c89a9134e) (ReplayFast.packedGroup 6 0x1ba447285c1081101fe2ce86591736193456d84cf10461b042de82fc808f266c051899b014234146598b1905922fa403f83110b3a16541a08c0f10ba2ec45ce8a9b14de2fcc2c6822d082a15044ca89a3134e350c02e87611b4e36546e58c2b0236096c6008cbd00d2024c59e8b2f009a301c686809d169e011c5ef8d9b1162027c01c804f07de05a42f2802b16ea2c7a051c9950cb20bd2050c9a90b91027e406832a813b15845c140938ac221da048c149132d023e4ca84410cbe26f403d84e4811b26a46d3860114f9022e03e84ec81130b3c4ce404183760102040c5a7027101fe188803a807b094401e407b83b601bc3cf8272809f2c6403d8994807b00f4027407b932e2cbc03d407d9632151c4ca407b8ec20eba03cc4cf0b5501d616485d080e30eb456a40418ffa0102036c6d7058501966e5883280c31b540168064808f36540238a7f106600ac03083ee80d729bc539406780560fba032c02b08150166537805880c30f4402fcda71161016e6cd804680a72c544564047962a36ca022cd2510f100ee1ce8850807337e441e402d9bf22102015cdf904d100a6291899480431a04014401f8076267a00ec053133d006e22289aa803318344cf4003805a269c00080031356265c4d488290c7605b43b983730032077c37081dd00d500660008003135626a431d8773105205b43b589a3005a269c3b2801b0dc20ec40ee81ed0031006e0298996803326944d182d51546269a001c9a50006265c4d4801907fa007400084a5041a0dcc31086e10ffa23c4363820509ae116c2188742803326a400180010ed6006401689a717e223c44cb87fd044a26941f18a0702ee05d43bc84a50dc2006c0cd846f13c2215c37982d70922007c181811f14f2086c6478c3d05e60bb41098aba803f00b44d380191352000400189970ed62fc400ec001094a0894478820d0125006e25282250dc2011a00cc997000600044ce89a90efa02ac0cd400b8cb623445a240058cea132c00f4003805a269400189a7134601d401689a50006269c4d18997000a188400d8cb31352020c6e58b9d15c629bc61582d51a0a350c6ca8001133a2ffc33f8ad30032267433a84a907961df40558df909a620a400540198e4e01145d881191b4e0e9454d818919162f34649841500d232f42a080191a1a301c5378bd717d2321a00dc9a70096159c59f4019934633cc5388b7e80171e5c2f18628800b195c2ca82f4800734144d189a5005a36544d3800119921b8436c89a911e21b1c6d389970ef208945aa857d000a263c001846117622c6c3a3874900c20b245ce834114de008454d83a5196630ac64584990db62f340428b2f001604842d280190026253c414805e803315f45378bb1173a2a6c4d28c2b05ae1b1c4c7874d0e8a1ff41f989a305aa34146a18df9088a372c02d83f900ca006400d801d007233e419c80d7034a0a941a1802a80cb34144d18cb704b600aa02dc9a3079e30d44c28b270142199c0af803919f2016c44683171539002e47886e10006369c4d2806507b20ff40054065934a268c37088f1000601842be86d9199230ac24c8bb1173a2a6c363898f0e8e1de46828d431bf211146e58b29020622e426a88d1120e096c56e802a80c323c42ca81df088a11d202fc4ab120e326a001c7fd07e626744ac8002805700ac67940218dc2269c4d183cf06fe159c0ea80210f9633343a689e080b3100452940538cae165417a402d805a26a42e440518a8221da027c37f057901165ce8366805b2694016800107fa1d4a020c46f0d7900fe3e7879a805b000401681270ea500b64d4899700021b1c4788035005a1d4a01dc67b0c9500d63fe847c805f26744ac82a3094100b6159804e805732f42368d0c805304bc3c640218616269a00fc4550a36145a004c995113e086454c4005800226a41598b54800719d44454001932e09d40018997005224ac4d48819003e268c017800505ca017c000802d134a0824004809b00261a34114804509aa28a408f8357119a1b8447882dd09d2190435286c311b21cdc3a084f305221c143a3846917f500260028001134a082401680291352007c4d1802f05ca00ec6a1801f1346158468c8d05005e00140f7802d0db23324438854110ea000400189a5008a364c59e8c2b132e00d45ce8ae3074a00a44d4807b15aa2f3466c857b128e30046fb890705ca24ac40c8b2f0012017c0488601007e0dc408f8a6f1b4e172c1ab88cd0dc22ec40108c490086034c6928d3b169e2ff444c8abd021e1b3c58d8659056616d40f889250f2a11fc432844f0cee1f1436b87f700562bb201dcaa9058e04f436b802f000a007c4d182e5000600a4495803f00020dc408f89a90dc2233430b8a7b13ba0aac57c815b02be238413b81cf01521fdc077874d089d00b601480031256017c048801f134626a440c8005005e00fc0008371023e01844d2817f0aaa256c3af8064803f00b44d48003005220644958001000a265c01786af134a007c04d84d509ae004c5548c3b01c20d1c095896f12f61c2437b88610689007e0028001005e000c4d48997005a00a440c86af141e24ac08f890708ce251c4a686a105be26dc00f8003005a26a40148819125600040178005023e049c01d401f892e1fec00f803b94ba016407e81a915fd00b6002802f132e26a4001802d0136)) (q (ReplayFast.packedGroup 6 0x1165ce8a6f0d9d010e0048a6f008501064158472807f265c04381328063268c49e8030805f267c0008999132a167432c8649132d00866ca80208057298c4ce402180b6017c010840b005600bc6d38a668077269410087e2807323e40dc4029834631e401c809d005100e62b08050805b045c28a4029967a2d3c5ef8053005a00a4033403786ca013465f8384806b0b240358074805f3714032402d9b8600b2014cdc300c9009665f841c8043372c01c401f8a82011200ec055133d006601f899e8013016403a40059352006400480050afa265a00cc995133600144cf8009135226641598b55132d00264cb899b133e00044cc89950cb2132c33c864a800b00144cf8009132a266c32c89a9041a01544cb40099336267c0008999132a16741f68996800b26544cd80050fa6265a002c99914de2654002899f1336196400c8b1905922ec403583a5007632cc61584b3001200046e58d051346265c597807d0ec201742658557120e007417a80430322192c6008b9d1a8632f40348415004a19ec3678541180e024c686809d169e108c4d48035076e369c2e48d950052087200cc99f003216744ca899b0cb219244cb4019859226645d8806b074a00ec6598c2b096629bc4ca899f0012266c4d289a3005e350c32c8dcb1a0a00144cb8b2f00fa046c02e84cb00320644021899d1802192c20a8cbd00d205dc1f0867b0a82024c5f480411352369c00f80090b9226a200fc9a71b2a0f3c0148b3d114e007c6398047023a370c5ef8b4f013a343450e8bd7004203a401381d3046d007e4cd8995001200044d1801f1a5100be4cc8995133e266c00089971a522cac09c89a88043266460a819d02f2057c43e4009932a266c4cf8659000a268c01b8079134a0ff4601864b07c22b241088c2b1a0a32cc58c82c9132e2cbc3b0811b00ba006433c867b133a30044cc8bb114aa05dc1c68a6f023e020c02c807d00e22fa402180a7020a269c6c984af09da32f40348415001215040498d43167a26a46d388a700420f5c4958a2f09ce188c02483330b7e05e45218c15090a2f5c6038d0d013a2d3c5ef8dc300c202346cd809f009e2e740b9846b011d00864cd89a7119a26a41d989950cb20a24336802f00de121c3fa87f30fce008203cc99f000226642ce83ed132d00de01b89951336267c6018b9a806f267c01b899a808f00e4419806680832ec40458998800b26544cf8997133603344cd899f000a00de4d58999000226a4414816d132a265c26183731a5100d61118138805f01746854027887e2652010c9a7119a26a41d982b3044618b4338852f0f22008435289f4800b0014017899b133e265432c83df135100164cd899f005e266400089a9129e00d44ca899b133e00bc00289991352000401382b30082011c0178027008226a401b899b133e2664000892b15e61dcc2744047934e23c43708a3f0e961ce403c4005805e266c4cf8027133200044cb83f1000901064cc899b133e00bc01380011352253c3708001132a19644d482b300261b1c02388f1105204d2002c99d12a61b844ca84cd00ba19d4002804104ce022415786e280f3268c3f5814e806b26a4414827a805f26944cf899b132a00bc1fe803513521b844c1840510562b6a01ac9951336009c4cf807f133226a415986c711e200d44cb403f8cb213442d38223004a193a017c6e1007e267c03f807b133600bc5f68614805f01fc01389a90d8e00fc47e80e5133e2654017807b0a6e268c4cd840306062fb44d1843700f210b4433853907ae1aa201fc6e1135201fc017807b0a6e0c0c04a8bed007d025603d8bed00fe009c4ca899b1332267c159802f00f60c0c4ce85371346124c32c80950e620f5c1de403f932a266c4d187eb092626744ac803f05c502562258609114628fa03dc99f134e025403d89a8812b266403f89951336267c01389a905662d544cb40799346124c3f589c3133a185429c80c3086a1a8c22e402f80fe267c013899b132a02545f6899d135200bc159899913e601e2017c9a911e21b1c4ce8a0707ce1b844ca8659044628fc23e8955005e1edc4d18719038a2d2c3218135118102564d385c9135101fe4cf899b132a00044cc859d0c7e265a03cc65917ba01e40a3407b8b3a0b7201fc3bd0f7e1ec43ce4027932a266c4cf8027007e19644d4820d132e0156252837305e900fe00089990b3a18fc4cb4027934a265c013899b132a03344cf4027932e26644cd807f132a00fc013899b00aa01ec4d3407f8002267a03dc99f00fe34a202ac0831331009e4cb8995133600fc4d18537134e267c03d83fd00ba300c46689a9102e084404a899f132a266415989a70cb2047c4d480010ef2233440b87f30fce2ef436b8afd0a5e01543c886a5143e0dcc457848712b6009c0e18109126628cc43e4095953225d41f183c080f7266c4cb89950aae2672023c6e1171100fe4cf899b132a00fc0008999019a265a01fc99b007e266c02389a300fe007c4cb403f932e34a44ca401f8b4e16942558995134a196426584c306e62ea44ca84c306ea269c1e784cd0032007c4d4825502e225140ed8923147a26dc54b851108661fe403d86ff007d01fe2d385a512562bbc4d44047934626544cd807f008e265a03fc9990ece267403f89a713522f744c284c080ff167409b88cd0cb201fc04a84d10446) (ReplayFast.packedGroup 5 0xb40c0402f933e000c4cb837b010e266422f847d0d86024200dc00311f22662007c9a90036269400083fd001e267c001899911fa265c22f867907c6005c09884710dae0ae404b847d1312188c23f8287006e09ac5a8401b934a006c4d3800107fa0b544cf80031332026c4fd87a90dca26a436b8545132e267c0018033133100964cc86e1132e00bc33c8087004900be4cc859d0071002e3f4800a804700bc4d5400f801e2692010c0230001004e00980208037004c00d40178026005a021c0130c5d010622889aa807f0d544d5403d80260eea01dc01300c500de0098c34806b004c48b4011906e26aa007c00f0022085c0eb40139336265c4d4899f0026000c4cc8679001100c636b84da8007000c00040098492267a001c003133d00164cd8001932a00044cb84cb133d00064cf8001001226a4002803e8013265415989971352001447880011642265432c8009116a191a002c99f000a265442385cb132d00160048035134a0ff40028001132a26640188009006a2e8400240319346080c1818997099600c43f6803a806b00044d48005132a00d44d480010ed626aa01ac9a30a0e267c32c8081021900664ce899f000600644cb402f933e260c41a8ad88053267c33c859d080e2f2426a80408047267c0018baf173a2cbc62484b1133230ac6008022804f26642ff85d7087500964cb845f11fa25245638c5e8047068401185d518b1008e59782270046265a00ec035075900064cf801d0002266a00ec99f132a266465485cb132d00664cc859d156500264cd8995133e00244d589a9005e0204414894f134a00143b589a305a21d4c4d38a1103aa09e432c810d021609fc3d54009932a002408d89968013267c4ca80090996265a004c005134a013c100801d05a2013401e8253008e29bc1e781d50092267c600899d1856350c01789950cb226a458c82c9132e2cbc3b085cb00122ec412784af00fa010c5e6814b00a236540258019004e067465b8da700a616942ca8b9d008a00940cd8d05006e00a2029c21f1329012e4d480050ed60ed4025405193521722027c047005e26544cf89a9132e0acc5aa404d934e26a440b88f10b890126024801d13de001201bcbe9006d01260178047133e265c3fe89a90d8e23c44ca82b308f9011e4cc899f132a265c26585ca803b268c4cf801d080500c64d180471496268c4d3893d1352205c3bc8995092619643ac81111372112401886270a3e01cc4b181e910aa232a023c9a9134e205c3bc89951346124c32c8759022226e4224861f0a3e01cc3e388ca803b00bc4cf89a91346265432c8997094a007451640459802011200ec0e30039))) (q (q (ReplayFast.packedGroup 4 0xafc04c8207007600644d44023905626a2010c0031332003423b401b8022267c0018999001a167437088f9001e340c04280d3132e117c33c8565002e150c0d9801b0b0207d404d803108f9005e4cb899f000626642ce88f900ae005c01e8b1b07c6046c4ce4017800626644cb845f133e167447c8021130226a2008c99f0006266400686e1130600440118996801b1b844cf800d000626644cb8679001e268c4d4803f010e2d940044015933e000c0dc89990cf2003c4d185ff004e2004237400d9352265c001899911fa26944cf867908be0004014865b0ca600344c8802f0c821b5c3fd8801057e085c10a8361008600ac4c686c311da1cf450289b7129626ba006c001134a267400b80250dae02d415f800d002a0d8401a4025933e000c0124029932e000c4cc899f0b3a000c4cc899f0cf2193200dc0031332267c33c8b650b01003e4d4899f000626642ce800f0082006c04d85cb132d006e4cf800300022a0436b8024801f26a44cf800f0006266437084050052265a007c9a500020b544cf800313320ff4007899d0ce6006c4d4856f132e117c56980870b8e00bc36b806d100204c4163809b061e1b9401583350d86263c07286990896222c0db85d30d3e252c66985908057267c0018999133a19cc2b7899708be171c569802b0946) (ReplayFast.packedGroup 3 0x2c4cc80031335002e4cf859d132e002c416882b1791002e5ee899e800f265c003800b001e268c03b89a9001b000c4cc899f0ae6021c1a3400b8006267c4cc859d132e19f426a84d7040a26a2003c997000e000c4cc857d1351001e0018c2b175e001c5e6801d00062fa403a8c0e800f3464003800f1a0630ac36c8cc90036002c5c98871003d001e0018baf000d002e00d8011134a34646a1899f001e268c006800b000626642ce86e111f2340c36c80011992265c00a89ff169e221c01080170026267c00189990b3a23e44cb85650366008c56c4013917a06ac4d380131672348463c8a75196608fc16c8a1b0f52)) (q (ReplayFast.packedGroup 1 0xc4cc800b000a268c4cb867915f6026c0044005800a265a001c00313350006000899a800b00344d28005001e26a2002c3fd000a266c5448006801f) (ReplayFast.packedGroup 0 0x99b000e26a44cf899b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a000000400000000000000000040008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a000000400000000000000000040008400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a000000400000000000000000040008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 102, 178, 205, 207, 218, 235, 250] 0x40008000400a000000400000000000000000040008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
