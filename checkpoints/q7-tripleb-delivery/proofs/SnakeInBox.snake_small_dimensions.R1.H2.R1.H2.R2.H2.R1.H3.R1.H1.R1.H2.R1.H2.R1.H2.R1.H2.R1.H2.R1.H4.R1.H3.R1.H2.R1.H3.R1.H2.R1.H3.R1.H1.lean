import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfedf625e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224446889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x129822)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x103e00260)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5a034)) (.fork (leaf 0x10e195) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf7de825a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12681c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac718ab)) (.fork (leaf 0xe618c29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a25449815) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12266)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11161b434)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181e9)) (.fork (leaf 0x1e61dc39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbbd702de)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10f18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16e27c4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12e8ac)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145683286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdf5b736c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe75c7250)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe260)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf5de4258)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x10e1a1) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10de14266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb6d66234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x108e0a264)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11361f26a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f725e)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61b43584b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5d03a)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf8dea25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728e3)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x160eba572))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x111e1c436)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1288a0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c828)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xeb5cf252)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x123816)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437851) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfb5ef25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdfdb836e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a432)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c448831))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe7dc8250)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d8aa)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc7d8830e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12f8ae)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x113e2043e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf63ea)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1298a2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5b036)) (.fork (leaf 0x13e2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf85e925a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12689c)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe65c5388)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf45e1258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x114a27)) (.fork (leaf 0x1021e43a839) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb5563234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d18f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8dd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1922a444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf25dd256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd2d9e33a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee39c53867)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfadee25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdfdb824c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a268)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3a473867)) (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x87)) (.fork (leaf 0x16a2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10de14426)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ea394718c5)) (.fork (leaf 0xf61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11b806)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b264)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f82e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x113e2026a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xee1cc31833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf15db256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10e18d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x6604c)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf95eb25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf55e3258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdc5b1360)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23542c855)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10d613424)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11318f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc6d8623e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13583a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x130830)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c8a8)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe05b924c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11161b268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639471863)) (.fork (leaf 0xf61bc3686b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0xde1ac2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdd5b3364)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc758db)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x124898)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13e25c4781f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4728a9)) (.fork (leaf 0xea1cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc8589310)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfe5f525e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4617c82f71e5d3f3e3b08f8c9f9b0b241678f329f9738047084f839f06310a7e4cf8318813f1e7c18c3e9f8b3e0c61e4fc39f0630ea7abcf5716b13f067ab8b569f7f3d5c5aa4fbd9eae2d4a7ddcf5716a13d8e7b18b4a9f733d8c5a44fb79ec62d1a7dacf6316893ece7b18b429eab3d545964fb19eaa2caa7d7cf5516513eb67aa8b269f573d545924fa99eee2c727d3cf61158d3e967b08ac49f473d845614fa19ec22b027cfcf6d15493d9e7b38a949f3b3d9c5494f699ed22a1a7aecf6915093dc653b8f711eba29a27cdcf7114c93e664ab855e9f2f256c2984f9592ae14927c9c9570a453e464aa814e9f1715742ac8f8a9f1f1ddc7c6c7f50f813e2e4ae804101bd3e2617f8f2e9f0f1b3c43986f69f0b3ce42a7876d0a893e0e61b8f3d18713e060df895e9eff044c71a81189efb01ec03a4f7b905e20c47984ee7927e227a71fc967056238fc15c4f59953a2a7c7a9c55b12c13d565908f3b16453d8e59f8b411ebf059c4af4f5b965e26bc5984f57969a3d0c5a74f658b2625927bacb0d16162b844d58ae29ef303ac57b4f779eee2c1c57b8f6b1eee3dbc7b08b071ef22adc5638ad91eee3d847b68b071ef22c245778af115c22b8c56a8ac51eea2ad27b5cacb13522b327bccaf7155a26845574f779eee3de47b08ac91ede2aec7b58aab1ece2a6c7b28f571eb63d7c7b18f551ea6383c7068a2a9ea73d4c51c4f559eaa291a7b1cf6314a13d7e7af8a5e9eb73d6c5374f579eae29fa7b2cf6515193de67b08f6f1eda3d9c7b48add15be2b2c5668ac7156e2ae45568aa7152a2a1c7bc8f5d1eb2299c5348a6314ae3b9c52a4f7994ee03ec5384f779ec23dbc7b68af315ea2b845718f7315b22b1c55c8f75954a2a744cd8a9e9ee72b8c5708acb134e2b327b8cf7114a63cdc52a4f719eb2295a7b0cabd1e822afa7b7cf6d1ed62aa27b6cf6d1ede3d847ae8f5914f229ec5398a6714d2298c52b8ee514a93dbe7b48a889edb3d9c54b4f6b9ed63da47b28a8a9ed73d9c54c4f6995023cfc5414f67951e3ce45484f659eae3d8453e4f579eb63d5c5364f5b9ebe3d6c52e4f5f9ec63d7c5274f639ec63d947068e0b14513d967a98a369ec73d545224f619eae3d745354f579eb63d5c52d4f5b9ebe3d6c5264f5f9ebe3d847058e09144d3d867a98a349ebf3d545214f5d9eae3d6452c4f579eb63d5c5254f5b9eb63d747048e0714493d767a98a329eb73d545204f599eae29247ac8f5b1c0a380c5104f5b9ea628ba7accf5514793d5e7ab8f591c0e38145114f599ea628c27abca3f1eab256451d4f5392aa28b27a8c00913ca002a7a7c00913c6002a7a6c00913c2002a7a5c00913be002a7a4c00913b2002a7a3c009137e002a7a2c005130e001a7a1c005130a001a7a0c0051306001a79fc0051302001a79ec00112fe000a79dc00112fa000a79cc00112f6000a79bc00112f2000a79ac95b12ae25ca799c95912aa25c2798c95712b625ba797c95512b225b2796c00b12a60022795c92f00153ca6496800a9e4f20340054f259016002a791c6f5000d3c8637980069e3f1bc40034f1d8dde001a78dc6ed000d3c6637580069e2f1ba40034f158d7e000a789c6bb00153c4630080069e1f17fc0034f0d8bfa001a785c5fb000d3c262fc80069e0f17840014f058bbe000a781c5dd00053c062bf80069dff15f40034efd8af6001a77dc579000d3be62a180069def15040034ef58a7e001a779c53d000d3bc629d80069ddf14e40034eed8a2a000a775c51300053ba628880029dcf143c0014ee58a1a000a771c0070a160012770c0070a12001276fc0070a0e001276ec0070a0a001276dc0070a06001276cc0070a02001276bc00309fe000276ac00309fa0002769c00309f60002768c00309f20002767c00309ee0002766c00309ea0002765c4f100113b2627780089d8f13ac0044ec589d20022761c4d700113b0626a80089d7f134c0044ebd89a2002275dc4cf00113ae623880089d6f11bc0044eb588da0022759c3d900113ac61eb80089d5f0f540044ead87a60022755c27500093aa613980049d4f09c40024ea584de0012751c26d00093a8613580049d3f09a40024e9d84ce001274dc26500093a6613180049d2f08f40004e9584760002749c23900013a4611b80009d1f08d40044e8d84660022745c23100113a260bd80049d0f05e40024e8582ee0012741c17500093a060b980049cff05c40024e7d82de001273dc16d000939e60b580049cef05a40024e75828e0002739c145000139c60a180009cdf05040004e6d827e0002735c13d000139a609d80009ccf04e40004e6581520012731c0a70009398605280049cbf028c0024e5d8142001272dc09f0009396604e80049caf026c0024e5581320012729c0970009394603980009c9f01c40004e4d80de0002725c06d0001392603580009c8f01a40004e4580ca0012721c0630009390603080049c7f017c0024e3d80ba001271dc05b000938e602c80049c6f015c0024e3580aa0012719c053000938c601580009c5f00a40004e2d804e0002715c025000138a60028023000d389e0028021000d3896002801f000d388e002801d000d3886002801b000d387e0028019000d387600080170005386e00080150005386600080130005385e000801100053856000800f0005384e000800d0005) (ReplayFast.packedGroup 6 0xf3c2e38114a2bf1f743e1515d8e26148401f895ca2b73dfc7994ea192ce0ac475082b2a2b330747d48c1aa2af2fbc5f88be117c62f544de8bcca2ab329c3a78ca8a2a719444b15151856a259a8a7c95d01be269406e514d8b3a1a1a8a5c25f081545260b28408a28f39a47338f80a28b22dc4505141a03645028a1c7f10f8145061738399066d44fe1ce83b1205a1f0a89ec9670aae1fa4879d00921e63cd289dc1c712bd44e67d4895f08c6013c7c0513782c2257a89ac8f511e225da899c5510a9625741ce80dea2631e7c3ce8976a00340044b5512f92ba039c4c580e2a25b1324889512b88be060c2214f719296149a7d4c22f12bd3de6306860f1e613dce23190cc9ec33cdc28b4f6f92ce22d438a4f6d92c218cc4fd862e9eef258447c8fa58bd618aa7d3ce751d2e3cba7aac76d0ed23cc27b1c117133e04727abc35b06ae25d27adc7c5141a1f02893d1271eb63d5c7b18fb1167a3d547d38fa51eee3db47b78f61163a2c2c58f8acb1ee63de45668acb161a2c2c54e8a9f017a16944ae4f79954a2ae47bc8acb161603a45564f79958e2ad45628adb15de3de45814fa59f4a2b547d48f7515d53e9e7d48f751f4e2bbc5828f77163d3d6e88b8b66a24f2de45bb91271eb62da2893cfb116723ee47e08f69a22e2d927d8cfb11ed23d9c58291271f4e2bc27b4cb1b1ece2bfc57b8b19161a26b45854f67a24e2bb45758f7322533e8c56851279f463e9456b4fa39f46449c8948f671ed244947b851299eb22a8a893d1051565449653890bf14e5448e6148f47185544866318f4518c9447e69883cf1a5d447688e89691b4e230c6d2511d92ce36942288da6a23725a46e890c71b9d3e7e6f88f4f1be544666fc8f511bf53e9e7d28adb1f4e44147b78ab69f4b3e9488c8f591f3d44668828ab49eb32a7454f8f590102257288bcb5b12ca18445ae511598ae098462a51138406258a888d02d0f81443e4b088f9221b17bc315510b92be116c883901b2213056c0e681c6a20f257c0e88045202d44165568095155d440e5858b0d0ba6174479a5101994232d465b8ca71952326c4e68c92a1ff0ba41228336a1fb259c3ee85190e1943ee4af81bf1cf2070a87ccf351e823cca87bc96b11f223b287ac259051a08fa879c6cd0e29434e86988d7094543c632f865d201143be3ad8976a1db1cec3a1852d21ce3cd43a98976a1cf1d4487350eb8c622582874c5ef0c61439e3ab8f349e3b25a47918f1d1099439645a88a4a1c70b8c3a78966a1c3360c2098d84a1bf25a44278a0710a1437686d86732079436e33a86792011436617282db1e65435e0458f329f130bec7c450d5841a258a869d0c712d1434624f896aa19f0d2474e834ea19b097c20050cb9036207479850c98c162592863c90b12c143162e68f34a1873fac01b80e0a1831a6c34f895d007a038285fc05112bd42f61f683eb1e5d42ee222844712e942e64258968a16f360c43b8d84a16b1ebc3d88f34a1671f1c4fa87c8a163227c40f8968a15f102c4d98404a15b258c0ae8217040942ae3f887fb12ed42a67a28feaa14f250c3bf859f0f8142964b184970912080a851ce791e6540b63bf902ca143248c8108962a13f1df43e1509d8b0e1f2a84dc58b0efe1f0a843c459210d42664b286b10d19425e3508688a12b1eac3d38f34a12720bc4504f1592ce1c6c78a8710a12326c40e2508f8cda25da846c829104e3cc2845cb95175142263fe87caa10f097c163504b9226412a833c7dd20cd42164af90471366405a841c5e90bc542066dc8f4b1b7541fe67a835f19ed41f6113811ca0f70bac24f50799226247481e5077933a045a83acccb19b941ce69e8f491a7d41966ed9064a0e31b4c4b4505da0ba259a837c3dd093141b64e884a0a0d719644b1506992ca16444a1868ca0cf16444a187c4a0a7414c6f25065a0a6378a831c87110de25da830c919121e25da82fc95f07f60fdc0e2505d8e461c3a82dc93912321ad44a850598daa25a282bc91712ed41563868966a0a7377c7a68de0a0a31f742c388010f89413e3ee9042a09b24fc3e2504b923a25da824c609114d411e0e4895ea08b19644b150438b0e41063fe87c4a07f3c047868f34a07b1d243a58976a077244448d8976a0731b7c39d50378da623dc425503592ca2504304868ea067101c4e28408a0631ddc3fa87c8a05f258c4908650a05b1df4798502b928e228a814c49d12d5409e4ae87dd0b2216c2812c27f04f23cba811cf3520121b6c3a0502192be059422d8f809feb0a247fa501f82ca100280ec8fb11cd406e1ae83591e6540661ad84b50699405e0e1895ea02b3d4449b88d112322542809c6712011404639e8a0b0e81403e47d88fd065d40364b588ed142623a2805c82b105a3cc2804c74d0e8e3cd2803c8cd0e7540162da895ca0070f74800c4bf09313ffe3f787f712ed3ff63ea87cd12ed3fee184830b1e5d3fe62db895c9fef259c7eb8fdb1feb0a0c7974ff380fa18aa7f8c963097e02341014fef897e130432a4fed8aba15644ae80e71fd704840918f329fd3258c261809104053f9e48688fb09413f9626184989fc71d8c3b38f309fc312647efc30506063cba7c5c5591f160e7c4ae4fdd895618aa7edc96712ba3f5c1d58f2f048a0ac27ecc2f505e23cba7ebc95d07563f5603d80de9fa725741d5808101bd)) (q (ReplayFast.packedGroup 6 0x1f944628907129d4a4e35c867ea523234c29b528f929a15da946c94d0a69446e4a585d89f3f252c2b0511d88d6054a7d1c4e702a13ec67d88fa2a20b3ec457d9105223a2c4a7ddcfb11f763e7c57e5081a102446a92bd08124ad494e9299256a51736046ca52899afe3652943cd811b254a166bf8d92a50735646b652819ab235aa93fcd1b1eb949f66798d08a4f733c4684527999e6341a93bccf11a0d49d66658cdea4e7328c65c5271994a32e2937cca3197549b66528cbaa4d73eb46474f83980e3e0a934cc091f05499e5ef8bf2a4cb2f745f9526397be2fd2930cbb1178d497e5d98bc8a24f449c5d1525da24e2e827d1cafb1f753ec67d88fa315a53ec65678ae89f9737a47e54faf9bce3f2a7dccde91bd93f066f38deca4b7496c5c54f69a4b62e22893d25b224e2e327decfbd16e1496e92d8f691f823ee47d78fb11675496e7de8b74a4b33ef45b94fcb9bd63f2a829cddd20a5446e6e6911aa4af372c88d51779b9245da92acdc722ed42066d19080a4a7368484051259b3e4492928cd9d22493e6e6cd8f9aa49f36647cd524d9aba447e9258d4e9ebb34b47ae4f9d9a563e72839cd2920e6447c69b5073a0e63512925d2492496348c88f8d32a49741cc6a052499a1a491e67c924599c6490e6679241998248fe655923d992a44568ac8c809f5b314c7d64fb598a23ed27dbcc4f1f6d44866258fbea2b33f0c8ac91211892445462c5121a242319a8accc7118e53e0e60c8f829f93305c7e44fc7982a3f1a891cc111f893f0e91d8fc32246303c8ac8c1ea247448c616523b97f248e65f29237979e48d65dc9233974e48c65c98fab96fe3ece88b8b6a9f772c448825117a23a445c7dd8fb316662c3c7d55117a22e2d7a88ecaf91f3f2b3c5724fa194c63e8288cca611f413f2e7e591191f3e37da88cd1191bfd3f2e7e5911d1f3e37d288ed1191bf942068408db7223a36b2840d0811b8144968928db5223a36aa892d0811b7d3e6e7cd8db3223a36a27cdd0811b793d767ae911f1a753d768398d489f3b3e7488f8d389f3b41cc6a34f599eb2447c69a4f59a0e6350a7d6cfad1eb244546304f59a24231ba7d6cc7118f53ed67da8fad222a317a7d6d12118d93ed66388c789f6f3edc7da911518b93ed68908c6a9f6f31c463b4fbf9f7e3edc88a8c5a9f6f44846344fbf98e231d27c1cf831f7e45646134fbfa24630d27e4cfc91f7e45646124fbfa24630ca7e3cfc71f7e45646114fbfa24630c27e2cfc51f7e45646104fbfa24630ba7decfbd1f7e3ebc59b8fb69f7b445c5b15105a20a3ef47da8fad1669441688b8b609f433e848828f591f3a3d747cd9124a45f17c44b050ef807e2572873c8230bd6470a876c65b0cbe198432e90ed0dba3cd4296873d21ce43ba916c96712ba00f407080df055e265c86c4fe192d612f47f0522b9e76062c0af8148a4533cf437086c0a44f3ce42a48544a29712f48a550f59e7a43d2912cf39015a023403a522392ca250c8a650839e76420a82dcf3900f60bb403a4f519ea2416a910c2851f1d487e4b583071fc93e1e7a28f86a007400c4b5521d869e27141a8521b8b3e3e1290cc353133e0d3290bc9610c6627b43185077a0ee046a90acf410155484e24c896aa423128c4b5520f8cae258a906c65312c5482e3178960a41318b44b052078c662582902c65512c53d1e7a386bca4073cf43604f4b9e962352900c84d12d147fe7a68930a3fb3d3c27651fb81c625728fcc5b112b947de2d9895ca3eb1a344b251f38d1225928f8cf410b0140563fd9014a3df3cf411f51ed812a256c2ba51eb9e92203a8f4c71512cd479e3898966a3cb3cec0a451e39e920f6a8f0cf430c05477e79c8074a3bb03744ae51db81ce25728ecc0df12b9475e070895ca3ab03944ae51d38562259a8e8cf370059473e0e2895ea39b0abc4b351cb9e8a09da8e4cf4302f9471e0e0895ea38b3cfc03351c39e76178a8e0c20712c546fe1048962a37b08144b151bb8416258a8dcc2b912cd46de15b8966a36b0acc4b351b3909e25a28d8c85112d146be4298968a35b1c344b351ab9e9e253a8d4c71112cd469e474896aa34b23b44b551a39ea225428d0c8e512d5467e3478964a33b18ac4b0519b909225a28ccc8eb12d5465e473896aa32b126c4b551939e7215128c8c69112c946363458964a31f1a1c4b24f6b9ea213ca894c40f082a25d27b3c9630cba41128bac9691182431c85c4faf9f5e45d458a8b0d16163d9c8ba8b151eea2c2c5868b170b9e2bdc57d8ae722522b2c7b28acc9ecf04a44ae5175a2ea3d9c57b8f6b231e45d48c6912915d22b3c7d091051eb23e747ae91251f3629844c68a62a31f45d44ae8ae315ce46348944f6b95c22b9c7b59128a31b2b2c0598acca12b33d484a8cf6a3170d3c80d835b06ae07740ef8974a3131f5c2c887c2a30f0a341498f2ea30b13240b28f72a30702ec05c8f2ea303257434d8559200945fe4af8159039a411a8bec2270092044a81bd03712d145ee3fe8740a2f32574058812701c144968928a749ecf3d9c57f511ba23637528bbd11b1ba545d67b38b009eb33d645505105a20a2ac28b9c96700723914159517192c6024c1139112a2df25842ab916aa2db1c3c4b3516b92c2197c3175169915a22cc8255167994e0b44654516597c2198c5f1516399ea1e8c67b51619f52) (q (ReplayFast.packedGroup 6 0x1b1c85c541784be0efc1a95371a6e2258aa0ac04b2821504e49f881911dd504601791d0a81f25a44b38f35262a1b3c79191e8a34f25ac49191a69ea73d4c2ac8334a6ef258c2b49376a81b50244f5930ea817116c221530f92c21974987540992c219742f690eaa80f1b9c4365405918625a2a01c95f02ca1d043a190bf08ca3e02786d19d1e1a482aa00c25b23dd4ffe4b48247048a42e445a8966a7fb1fb41d68966a7f700cc8e8539192ce40249c88f34a7f3100420482571d0e3cca9fbcf5f239d4fd6663938f99b633b49c753f392ce402479a86cf23d14fc673581aea7df12fc25253ed810a4e6a9f5c33d067642ba9f4cd771b154f9e5c781e117214f965f0866b17c54f8e5be9248a7c3056c204510599aa33a467f4f7592c248244fb920a9f633ec47ba9104a7bf23e44b053dd80fe4b329edd01b1e6601fc19a53d9a23200fc7d053d7913a226c8cb53d59b0622146c253d3971e07545c853d199ea0dac67b53cf9e6e3cba9e6c09302254f2e7e08faea793132c25e91a6a78f2edc5df53c587864f0e08d90cf1fd54f0641793b8a77f2f843378be2a16b33d485a8cf6a77b22ec45053bb84ba10029dcc6c524054ede232895ea76b0a441458f2ea767021c90a53b1907a46729d7c73d14121cfa9d6c52d0e794eae6229059188d4ea668f83b11a4140de4b48819116a17b481b51a7a332287c8d3538fa4fa4ac493f8d1725023e749c7539d8cb64e7299fc9630cba4cfa9d3c9670da63dba9d2c54f1e614e8e040855923b14e868e18f30a73f09748574f0f9e1e43aa9cec66112ed4e6e03b91dea73331141258c46a72f01349745395a0123cd49c9c6db0e854e4636791a8a71f4a146ab93851ace4e366bd8d8ea7171b9c4668742a7130dcc79953879b5e11946d85385a4a6494482992551f8241947d75383a2523cca9c0c6df0d8e206c901537f8cbe3cd29bec1291e8d4dee2a79192a6f3129c90853778cbe48129bac96720123cd43678f6ea6e7155c3c453718cbe15ac902536f8a96464a9b6d0b91e1e46ba9b5cf111e16483a9b4c967116a4d9e3698ef9a35a3be48f4536592d222d4408935aa6c715bc8c953618a9e48228bac9690da617bc8ba535f92c613240b291709dff467477f90eaa6bb1d743ac8976a6b725a497f9314a63f404498f5307a60e258a9acc1fb03fe3e029abc09306914d5637e86f9235d4d4e05a80b71e5d4d464b1808b237a4d3e7308e5d23a94d3646488ad11514d2e3659228a693259c224803d23a546fe8e089b1237d4d1e05a80b725a14d160f481e7257d4d0e976913aa68317b4442919aa67f17d4907533d919e468a822c40106923d7c04a9044a67709843cc8348a67322bc4545337839a43e299acea126674b340d452bba01219a495d5331a31e27fc8fa532f8a323d82996c6c30dae480a995c3c301620e4a994c6070c0a3cc2993c51b1ec14c9641983e912d54c8e0b091e4a64305fc8f2531f82ca13248c287410e7a09842328400a63b022c8e052cba3064b2a98dc60521054c664ae85550b96401298bcf3520121b743a1531592d246bc8d886cf262717b479a4f1fa3623c7c85c53118f9e1f6c831530f8bda48227ccd2f91f314c3640a88171e614c2e3639202a6131a643048692a1e743cc4b353078ad2197c982d06b13fa4812977c81525dd4c0e26184cd23414c060eb81dd20354bfe43988751e69489e2b19226a5fb0f8c1ee896925f723e48cb52f389024bca97cc08125ef3d4c4ae52f59f5247d286ac9632376268c86a509192be424480b52f3a18e465a978c609116e22aa977c6c924514bb6111822912e94bae12291eea5d300bc05b818123a14b9e12e91eea5cb39b47359212a5c71a7c34d895d016a3f5a970c96b0986484c96fc1e903ce3cba96ecfa9231d4b6e357869523e94b660e681d120354b5e0c2918ea5ab08848fa52d382be4792968c3e707ca3cba967c1a5136a069a966c1cd03a23cca965c3c307254b2630488bb11414b1e38387092171431e8638968a28b18248a252c592d623dc40c9196a58700c40c691d0a55b1b84371845b07c24ab2960c59723254afe14a82971e5d4af641088231e614aee81e866520114ae641092b78dbe480a95ac93f0f814ace1d687df12cd4ac683f8d02a55f25748ed899923ad4ab6264816308014aae03f91faa553361c7cd52a79abe35e2952cd5f1ae53d666a88d251eb14a8e67d8d0ea54348fc675529f99a233aa94eccd119c94a6e6568cc2a533456464b52979906325a890cc831939448e8919120a4672f9c5fd523b97ce30027e1d23117a13efe5dd8bd09f8b2eec5eb4fab9f562ea288bd117170d49065b68b86a497445c5c0524996da2e02926d11f1b1249346b8511fa23e49346ba511fa23e49249258d52a23f447c6b05249a48e3d649248d26a48f49149238d10a48b490c9228cfca48748fc9218ce6a47f48fc9208cd2a47f48f491f8cc4a47b445491e8caea22b456488a8c98a2b345647e28fbf1f8631328acd15919093f1691c8fc52476304a91cd23724722ff291bd235246e2fa291ad231246a2f4a918d23124662ef2918cfab24622eaa7d5cfb31f562e5a7d9d1171f662e0a7becf391c323f447be51179f76445c5b750c39c4638844ae80b121854a5670a8e131e6e012c812802ca1f30b943aa875f05b643e27a7c6a91e9e) (ReplayFast.packedGroup 6 0x27e48d754fd924223baa7dcf3f06ce3ccaa7cd13723c953de01e81a6a9eb058420054f3808a3ccaa6fce8308095366a6c94dea9e31b9490154ef88a63d5aa76c8ef124245c2a3bc8f911dd536622d895ea9bf537ca6c89651292136426f848b090a123ca3b54eb8b22168ca688e6ea9cf208498554b792be473c4c8913a9c67168ca6894629c7b1644a59c7dd0f855376a658efea9af259c1d593489cdf257401b83ab23a951dea3b818b12bd51dea3b8e6f23ca535c4b094e503c607947ab54e592ca53948fa869b29ba532a737c96512c239bc34c94b29cdf25947378e6706b238f434f91f51f52257c9668155035638cc80b54b392ca18248f95477a8ee399c73794b2a8ef51dc0c5895ea8ef25942d08f3b0b3e3cc42c8895d0b460d648f2882f02960534a6b8feb12c225a479f947728c623e434f83ab256652dc77f940929ce259aa74c8bb115538f67378e671c7a06b473c901aa9cf22d4a0754df8916123c213841f29bd38ce719901aa9cb3ea489d54e392ca3ea499854e18b42167ca0cc9691e624af4a0c54dfa9be53840b0895ea9c347940cc895f008a473aa6fd4d723ca406c0aa895ea9bb00d44ae54d988525362a6dc69b0b465344a6752f9808a38fe1138f80a9b3122c24794d912ca38fc26c84df25f2061c4b0869b12ba00d4a6581e303ca3d5a97cc96525f2061ca648969221e38f4a6d803b01aa409aa6dc1ab03a2257aa6cc18729ae479480d815512bd535e0a5901aa9ab204c48f88eea9a747d47d49046a9a31644091895ca99325840a694c8a99f257434f803523ad3a3e71b913aa98b47d44af8fa903a206ac733913aa993467447c89689c7f136426f848b091e38fc218843b299210ec21883150636122c24794c512ce00e44b291cd1c8a38e4a6386a5224e06a2a62d4c5203553264b3831506364be44b2895d2992406c01b91cd1c8a38e4170896512c24be47ab8e8f03521a648878968a99b52f40d554cb8d321a7c0d454c7a0d23ea480b54c992c225a4a6486990d3e531aa64c96111f2443c8ce94bd007a479473c81aaa98f00f473f4e3f862a0c6c8dc8e3f1d4e3ccca62c187029647940aa895ea987055c0c391e4a983091479754bf822e395408954bda45e25a2a5dc78101020ccaa59ce151c3252cc96891e4a973168481654ada95a3dfc8678f32a96f45c44af54b5992632c4659915518fe4a5aa59c16112bd52c647c8960a95f16649b154ad8242022408c54aba3b2396c8eb54a98796529e0498348a18b172c86254a591f225a273fc1a71cfe06a2a51c7dd0f895286092812712e9527e174825d25d552767558f32a937024482d5499873a0ec48595497a83e3eeaa4ac967239a272c8db54938ffa16743e04e8ba5660f3c1bb87c89d1f3a3c7459016a923257c0ad81cd239d523e7a18f34a70710042058e79270552368cf89f52321522e1258966a9134164901538592d24e1c6be928b288e4e129fad38727524f6465b8cc919624fd27decfa116fa257c5b493d31f7a2e145cc538fa70e4ea49ec938ea90f4e1c9c2511fa7524f649d593991f42447a93fd3a924fd3d669ec93a91eb14aa69c392a8a49f4e1c9275073a75241ca92ccfa124b1448e9cc9122a2b33e849cc93ab22b232727dbd3991f6d48de7d093ab246e30027dad3991f6949ae9cc926a9ed33e847b454859f423ef288bd3ab1f42445a92dcfa124b548fe9d593991f4248fc67251159f424e649d59114a5334eac7d0939925313f0e7d093ab1f8548d67d093ab2469490e9d593991f42490a91ed3ab1f424e6491e8cc2a4974eac7d0924aa4733e849d59238a9074eac7d0923717f53eae7d093ab1f553ece7d093ab1f653eee7d093ab1f753ec67d093ab1f6148c67d093ab24622f5a930d25d24c1497e92e925ea5433e849cc93ab2541494e9c39252a1034e1c8405257a70e495a892d387224949469c39250a5074f649415281a7b24a027ced3a91f393d769d48d1d1eb952069ec8d54a8ff4f646ab547d8b121634798547b8fd646aaa3cc4c708ae0f1c11584e31ed551de4ae8123006a476aa3ac16323c951ce2cc877f0f8151c67978f8928df09741a44e3d834e38f40d6546d82ca46eaa35d157176a2efaa34c8ad116625daa33c67b0cee3cd2a32c9610cbe3db2a31d1d5131247eaa30c6e12771517e3b887731e61517622d81611f01516e0588118a8b3471c4db9046a8af329c87c8ca8a8ab226444d91f2a8a70d8c1b48974a8a30a041438f2ea89f25ac49191a0a89b0cf419f9112a8972c342e78b0aa20b333483f9104a893258c26481652379511e6c78d91216e35bc6bb54459b0650a46c25443a7563e845be8faaa8830b2c1668974a87f1fd43e5543d8fa61f0aa1dc165227550e6829925520ca50c2a1bcf79113d50d61df82e7069150ce22f8469223322d445451278d32258292ecfa124ba449c9e98b7aa24f3da489353d99a964c946a64fa1965e25a49178b30a70f4e1c4af53aba7563e849ec895d0a4244629d5c9672232010c7d05399a7324eac4b353a99a42347c9d493fd12b950c66f78fcaa85f16642b69192a85b1164221542b84be11642005429910a220c79a5427874a0ebc4ba5425924220944775341a68225a2a11c46508b622a2a10c25706b24862a0fcb0d02522c2aa0ec96912ce1b3c8f48f232335506e1ce8392a833)))) (q (q (ReplayFast.packedGroup 6 0x241c8d5557b91f6549aa97d52f12d155e62a79138aaef0f141c94f6581663d944ae55758232264408d5573a4fe4a02a08c0af03025042ab8d5592abe25d2ab7c11913260472ab6c811119a4bc2a18cd5b12d24a9c6c8925720a650c48329255224a362c6c690b71ade4a92ab5d4811a2641caab4c6a123e5559e43e8d84a37f46fc4b15565961a04b4585544792d2356c6b18d7d2516494c829943120ca4954a239250aac7240c8d55561a0b2480aaafcca721c632a2aaed0cb2ab71b2490155599952329c16f9557a2aa259aaaacca7139a32a2951d2a31eb142362d0859f21194e4e3fa9392aaa72594356869723e955464a48964aa9f1834414889eaa9b1ff43eb87caaa97501445450078dce401aaa4c1af131e06b2aa3c1290ba22572aa2d4e50f81550e2b8936eaa83162c2a59138a8c7518c4ae552f8bde22dc85c55299d4e3cca8afc96317964594a8bcbd517d5525e4ae8ae3292d4426884895ea9671654a59550f8f9227c43e053b39fd64ecaa7cc4011d3e1022a72c7750ef23cc289cc7790ae2464a89bd137227152ee17b824504f25002a76c0f7255d399e092812722523faa8abcbf122ae2f2c5ea53df8ed650f2a62c3df25cd4efe12282baa7cb4f949df8f34aa4310644ba4e698ed641c63eb87c2a9b32f84a338be2a2a3259c8a889c12369547e04791deaa7702b40578f2eaa2325a4a88953b2a3e536479d8965129211f42458485091e12348388e692a4252e4a625521903212342478485091611f44b2894929b2547ca9d951120e239a4a628f3b0b42167ca9095231e6145ce75091729cd3285473493df1cce53b44af5173a2e63cca734d22f1cd24f7c4b2876b2a360eac12494bb089225848ce814b007a3ccca6581d112bd3a3ea3f8d66a0e3123c245953312bd54de12f9218aa0f1a6434f81872a155446a9d951f29b225944a4847d09161214247848d12ce5444a8395371cd2399c8388969245e052c4b088f921725014747895f0ed6546c3bb896124323a6479992cd08b65392747c96111f2259474788f90836257ca9e94fd22e13a3e7998f3f006a257c96694cb1dfe50a497f953caa031a7445f91aaaa6f122c247953312bd541ea8884e512ca252447188d9091a1214245847d29b254eca83848f0f8654c497b89612a6e39a47338969245e204c8ce95010d3e3e3ca108f331fd600d495787c1079e0d3c07e8e8eaa6f122c2479536aa2325942cf8f3b0b423cc4246848508fa5364a9094b92a4620844b45147a0b2546aa83d53b2a3e53642728965129211f42458485091e1234a83848b091e451ca8894f8aa0f25a44b285912a0e543c4af89670fba427c83895111e7653244b092f70a96156447c951722be3cc419988e321fa036c06c9529280a4ccaa83d511226e47928a3d53b2a3e53642728965129211f42458485091a2594a878591029605344b4896111f2451ca628eff2a52541c97f553baa3e53642728965129211f42458485091e1234a9d553f93820ccaa9dc9692a2254ec89b91e4aa7754ec47c8960aa772574a9d95292a7e25944ae85912a1e47d47d48e672a223a3aa9fc14b1e653a3e4af845b1d1e5172a8cc45b080154a64af8e67083654f4a9489652a1e164474c95190ed654fc1985529aa521ddc90c552991de247c90c553fa5ee5322a9ec45b081154ee4b2895d0b2254eca888e672a1e47d44b4895f1f52204c22d945d081244ec20d8e832a79547e4b2894909161214247951f2a7e547ca6c84e512ca252423e848b090a123c24695292a5e54daa9fc95d0b225444a9d8e672a1e47d44af8fa912d2204c22d945d0812100489d8e831d3e54f671b8f32aa77544489b91e4aa7316842cf8f30aa6f54cc4af55358226269408a553383164c8aa98d2b30fa60ccaa82c9650b425412a97c8e311b22594a9785a10b3e3deaa97ce671cd2259c4b2895f0f864acc3e983370666416497b896112d254ac409922f280a54048ce845b08123a9479992cd006a532aa96c699233954ae4b4922f233541c682c90712a3554a6a8f89651292122c242952912ca451c2d0859f257a25a28a3d4c5102625a2a62c95f1cce39a44b2845b081210047418e9f1e6600dca6293311f523a3c8a354c59cd22594966844912c2532ca625529aa52062c4af55298916123ca7c551fa9b23cec4b2847d090a1234a8f94b90b42167c79895212a45549e49188eeaa4b098490c5523a4061b7c3719218aa43168479d859f1e6216444ae90592a361b244b455198f8646249598336aa3b0d3c4e1834ca0b3092c82c8966a4430534900551b866e2664198550182ae54040ab91e50316257aa8fd51f12c223e44b453dfa7be25a2a8bc9652652425aa8fd4d909ca25944a4847d09161214247848d12c2061ca8f869b12ba545c0a5814d12d248048d88a0512ce1124125803d2a36532c3b587c325664d248e692211c8a5474799551f830e547c0c3876b2a2e1f0c0a695192991547ea8b814d299225a490091b125ee2814a458330aa3b3a6c90c551b87560cdaa8cc783240154167688ecd2a0a2592a8bd1e502c2257aa8ad2b30f8553fea7f8968aa27024c1a755118316257aa87c69b12c1543634d855923f14bde04092f6aa171124a7b5509a852541e79f8f32aa0b1a6499491f2aa0723ec47752f9a5f2257aa80ce830812116c4af54ffa402) (q (ReplayFast.packedGroup 6 0x25a443991aead6748cc89156b186a2268c1a956afa0360bac19c531d89864c72b56cbe1042e2f8ab55c95d00fe0eaca314fb3ad4a2bdca0f8fb2ad533cc4a729202ad4f130c8b84fbbad4a3eeca4b56a595963d94566563797822f54b1b507b898641eab51c7fd0e895a86a408c9ead3f1dd4901569d9e5e5a6e0488348ad3325a445a91aea8970c4c1a94fbb9f763ec4a258af6a9eb4b4412f94f4ad2f18348e15695825e0b748f1548f86ce1ebca47569392ba048cb2b54a78992529aa54c25f099252a2b48c35d01124872b47cca721b232a2b46c0932cfd5a2e65a9101194e32a4b1c8c870eaa5364b44cfc717d62ffab43cca72b4e32a2b42cf6525660df43e1568385d23cba742ce851e655a06175967cacff0d244e7834aacfb406ca10834f01123cca7e4c7d71f9156fe89095beacf742fc15f873aab9f45acae755d7865e397c19b4fc98ab21e22839d60720e63e849cc93ab248a34527e3d6071f8d491eb0392469f07581c9338bdb1f062fbc9358c0324e63f2483a948124ee327cab98cb5250a3324aeb9486a247581c8915679ac0e3f22934d60724d159deb038f82a22b581c88a5299ac0e4a6291ed60724793dfe1e182e7012648747bf901aaa9b161caa656759e66406cb39c249066959c62c387dd0f9559be16d873cacdb1324b35c08b0699523ea478f32a80b50142288966acd30b448da5667acce519c32e90d4accf3cd4a33865f21a9599612791eea0874acc49f904307562572b31c8252cc32334454565f869e0d341e782610e85597673c8e770359474605d804923a14f7619b833304924f72b2dc4a70952578ab2cc25f229639f420051fd895247f2b2bc95d006a4aba828c94520a15956af496539e3e3c4479a55278eee549ab28c1650819593e1a98e590691593625e84cb2349592e1cc82e70725592617382ef0f8540764b5876b2039591e4b589430eee4682b22c5850d361a4ab21c81d2b014f1e5f7915722ca4f1ab20c81d228958fe47c8960ac7b106c20e8f32ac77519c4b05639994e1d7c654563797da2ed47df56359ab6358aa84c41d2a1158ce225940512cd58c63e990b2ac5f23dca6a562d92c2153c8ce562ba5ee4822b14d2b30fa64d22b13c9430b423e3aa84c41b2a11589673e840aac4754e43e0562192865352b0fc94329f958760b29518ac374edc46695ecaadf021cab754df82ba537ab0ccf5f27414fa69278d6327d1585ea098968ac2b24fc9ef56138b3e3de2b08c93f2061583e23195ecac1b0bbc8d0560b81260f0c1a455bd92d6206449f95bcac1319849065607981a56c4605525ba4b62df45c25605997e0bbc65e560392c223e48ce56018b1a4cba9d0d2bd27413e162c58f84abff431c23b91a4abfb20644b455fb87260e841cb8974abf33a6474e8334abef3aac7528334abeb1f4c95995311d460cba7eac95d1e5e4d4c7ea55f384a247baaf8c07f23ba398c19a55ef84c2096c39d55ed897e407aa0ac189282957ae4ae83ab007a453a7bed53b1ef957a64b49201140a46c2af3c95f03063e02af2c5970b363cc2af1c1d3039e25d2af0c54d2325577e4bb86611202482aaeece191c2a4b4425f81630809576e4548a01113d57661e18f7eabaf33646c78ced1af6340cac38e8eabab2da49208b9917364f4c5bd9248a0e33d5483855d3924e468aae8c92111f2504aae7cf0d1e6957364b18921267e4dfc90755cb9eca40b43e055c999fe34048b18ce12539571ea2f955cab8b362c89255bd8ed656f2ae1c1d903be406aae0c7770ff21f02adfccb122ce52d2adec8f7232d56ee358918ea4c712f41f48f72a3ff23fc8ff5267a4ce498c5f08be317b22f344de8bcaab7325a447c90b8ab6f1f4c3b587caa507258447c8efe9f6f385c70e8f8904b20efc1a453379eca47caa77c45d29dd48be2f7922f0bda4cdc0d5534392be0d6c1ab92d9268551fe4b4906312ee23fc900515b9f120f0c867915aa6af130c9ab527fa4fe51fa7aecf5d28fd4a067ae92809f8f3f1c7db4f699ed22e7292dd25b173d51fea3f9282ab6b51fc6b44fada0e633ec68a52479eb24e649d58fa1248d3ed67da93991f5a3242ad9cfb5191952067da8c8aa0e741cca404f9d9a323e72ad8c9610d5608844ae548b8c121a648f955839db6560aaaeced52ab9522641794892916480a9d9ce27276556be4ae81232a764752ac8c76b2b21563e3f3958eaaff3b54abf557b8eca55eaa46d48d12c9533e34d94cea987052ca615415815e5052a2ec18b28b95036a068960a677132c99d534b902a4d2a96dd2db12c94ae63bd92b8ab5b153c96055ab92d623dc40988e6a5870a249615149897e45228aed15d12cd3df67098f7ca8230124a0854bb87ca52eaad4c28307be527aa57c779295d569e3aa90d90ebe523aa73c77d29cd54866c18d8521c25482a99c3e12a655166a2c895eab4b151c2b29192a6634cc44b255a39d363aa420155a18bce18148e1559f8ac6151c96052ef8ed24bba920d25924814aae955895cab3b021c08c559b9e763cbaaccc8fb2331565e4919198ab2b0f7c1f08f2eab2747bc79755919286540aac7c5592b15479e28e91e6ab1b42f48f7558b8da624243c455898da6259aac3cd171f39560eac18968ab0b113c8fe51a792d61d9447d91a6ab074bfc2f69200ab0317ac8e1557f9da21d8c372955caafb) (ReplayFast.packedGroup 6 0x24c1139534af9f39248ec57cd928a5e728a6c6b122995d460e79750af9742fc7cb57c98b12578431c91f4af8f3aa47995635994e32a4b1c9634ab7f31fcadf8966af8b35ec7ce8e8e9dd33ba48fc57c384c259fabe0c95f16fa4f4c91a578d96d2257c5be93d32f1952d6b8d955529695efe64d9792af634c94bd857bd92824edc40c9118af774b34af183b52c9d5ee645a97b50b3e1684bdbd0cb2f055ed63e987c2af0b0f0cbc257b385ce3d5c90e4f1b85ce3d5c1a94f239e463c6abd8d11912d15ea61e197a8af5f300cb3c57ad9b0658f46c257ab8d3647d2bd4c4bd07ea5e5c96857a7ab6a511abd2c967007a5ccaa37c4bd1e5e3f7ca3757a3a4325e86b2795299c8a54a2bcfcb992e2d5e764518a17113d57f6a0295fd114d5e6ea2892e6af331074a2b569d9f125a72bcbc3052f095a6e182969aaf2b153ca17579399625c6abc8cf652c295e3e3e995390f855456b99951523a55e36924908aaf170f3c1c190b2af1300fc01e91acaf0f162c8385785811e0d22bc1c8a5140622a2bc0c8b510225dac50188a4aeff057c8b8577d8bea21d42f6865d23c15dee8458bc0aef3422c7df50d785ce406c86b548f99ea33dc9e8948eaeef45dc832548f8f62523a830d06111dd5dd63699698aee3338466d9770a1af0d4c1a7825321ad5dce5ff8fc6a93b0d4cb27949caee333b493e92b12ae6561c9428e8f1af6363c9289438aedf024c8be51b9a372259abb6c4af1d820d4abb5c81122315da6b278fcca37346e44c791b6a47348e489157678172023c089538da71a521abb2d4512e155d8e28e916ca1cb204487288cd14064462872c8cd21c95d8622d895eaebf360cb7f8d84aebb54e47e7575ba5665d12bacd16f1e69531618194c4aeaf335c674907f19fd5d560498227098655d4a5680d1019e39faba9c9450b3a1ff4ba05751843a06a27a6c6950d3a532c4bb8f4d2bc55d3e2fb9580ae9b0224aba52c3809202bc961574babca3cc42978f60a9d320944a094e8a8c3209ca3054e98c1253a286ec225022d4d969b28968a1b7436c86e536592124d92946d28d0a5143d687a8f2ea84b23eca125749811e3cba94ac03125295d1e0499534ae8b1fd48595743ae6e4a72ba0c7d30f955cfe483890112ed5cf6798973b8ade56b2b9cc5ed10a95cde94b929aae6b1d54839573392ce0e7c8e95731927e4072b97c96b11f6465ab96cffd248944364b0890922195cae5f096bf17c55ca64b289410c1247ca9aecca726ba32a2b93c2fd073e4caa7f2c2fd1fc95c9604a937aae4725944a2860923e53e962ac89091f495c863eb91f8a56f1b2440d92b6ae3f1b2495b55c5a50a3a3cae2571da24a50e27cdd6bf1e654f2e84091772795493645a88aaac5f1d94b1753a9900e468ab83c7612e0d491685587ca9f433d0496655c59af6358c6c78d772b8a50e2a7dccf519ee4f44a7d90b4ad6b25a436896b4a7571b2437092029e373c6c83953998ff21f2a94cd29925353d662c7851923f141ce39f89e90e854e16297932eac6b1d5479a5497a0fe4a8a9e5d05320ca4f2a87acfdf21e9495692a9064ad4b5a94a4b56c9ad9256d4b1a9384a8635b24a185605ac0a2e94b529072a48f5814b528ba5248d581eb0296a5174a581c7ac939927563e849228d0e9f075814b648f82a88f5b24a2353d9ad924e129fad6052d924fd2a21cba52d4a510a9c7d6c9271d521eb649486a23f2e94b5296052c0e447a9c3d605174a5a94b0393871f424f649d49399275649347cd529bac0a4a6a8accba52d4a581c8ac5237ad4a2e9491b5275ac0a49d283ad60520e9445eb529116a47f5814b528ba52c0e48fa88ad6a5174a445294cd6a5174a4a627e1d6a5174a3f0a91ad6a5174a48d2921d605174a5a94b039242a4975a949255239ad4a2e9491c5483ad4a2e94a414fabad4a2e947d54fb1ad4a3ec2845cba5211548c65d296a5246149865d29260a4bb2e9492e8bb117914a86b028ba52d4a581c9505053ad92414a832d6c920c95c6eb028cc6ae332e945d75717974a2eb2b8ad60519915c4e7bc88aaae2320142969394a0272014297873aa1bb4374809903cae1f25ac90889bb23294dfe32e937eae1b1f5c4a285910f855c2e01991d0ae1325148c457078fae25142c8943eae0b25142c88692ae07259c1cf9348a47b2e94b0296a5222a4a6cb65923ca8735b2492b9438ae034c94a0556ffac7a3d04a14552ba97a480450b952aadfb22dc30488a0adf750140d454f7916a259ca0288b729ed5be647c8960adef25ac3b592c4adeb1324b0e56f38bd656e2b78d3b708b63b9ab77c7fd0f895bb65d296a524964f4c84556eb89661314af1523ba4763f1ab74c7fd2c615b9e2b6906aadcb25ac47c9196adc750148d856e1938e4732b6fc2ef0ed60cd2b6ec8b510322282b6dd63112cd5b667558e891e654c263589308adaf38d47209084adab398c7219528ada70f247b556d19d0e3a0c0d756cf82ae052c8f256cd92d61dacacc56cbaaaa324ab64cdd70996376292fcba5175e497a8abcbdb22ad5b1e4b087470e9a40242a996b9ad725b02b62c86b10c24032b61cfa923e9570e4b58941104a4692980d3012b863d5ab60d00513ce3fe2787cf111e1d5afe331821b12c55af6aa891f2ad7706144af56b9a33a40fc905546b92c62f345ec946aad6f00e41679150ad6b))) (q (ReplayFast.packedGroup 6 0x5fa4ac78968b007161435897aaab1f25743f389610d3615649db97bd1212563c45a896b05d612f4a0b9783103a206ca3e91f90a32432c78696c730064deabf4c965128a25944b097e92f9225a2bf4c96b2fd220644b457dfa182467a790cfa9233d3bde7f59574ad4b3facb5257c992ca4edcbe497ccaf4752f490457c9ae125f244b2895f2f4626ccb5d8ef712ce3c8417e93b72fbe5d941c1837f2f4a5014bc1932510324b9c970804927f55d96bef895f22fa1ff42ce954d0c1e5aec4b3803d073e0bf425e89612eca20648658f392436567c04a8349219e0984839873b0b7a4b54a5595a7259a46dc0d7838d25ca5142bb2d7df12be45f42ce860f2d76259c01e839f12c2242417e84bd11525014bd291cd071a0a1c14097652b624304a658e7f1c821a6cad8838f06fe4304a5596d51e663a6cb585765aeca1b24aae92ef04c2593cb4d969d25a2079c96992e524425774a5e92832a115d967bc8f3924364bd4a28809503ce444abefc2fd268e0e4405b838f2f4a4b9ca0292e110325e0abe4d7a312c53f2696694ccaf4725844b297091dee259c01e839f05fa12f49db97cd0c1e257c22a89b308c202c41e197a32f9a25842ac869b1f923db413097c92fbe3de2bd1d7a32b62087410f8f1910361b24aae92ef1152548c13094052f4a47341438eb12f5225d4bb68404af470f0c4af860f2d760bf425e8967218652acbd183c305fa12f479c921b012a433c79992cd2a92052cbb29470af473de4865955d11520984a0291cd1cfe5e8c0d44f198c1a25847bc95390a9e486c8fa86391ed93c86231895e9def5c2477b8964a2fb12f417e960b04ba0f0c04996a703ce07a48c1917d28e13f264b0869b0ab23db4bce97c9251f183caae8f789def25844ae869b0ab20bf425e8967276e16443eb900523f2010c77b928f1dee259c02189610d36156448482fd097a573c3688fc913ae3c8478c94172a9a5f3439f860f217e3e5c9468f92a51f258caa697cd0c1e582c7c982610a5255749478f791df6486ab84c965128a5c249db97b912d15c26b848968ad4b4bdca31570998fe2fdc5b4948524b65c645da8bc312c22594b8496a52baa5c5c5df9157180659e4a40895d24be499cb3b926b15c644044a28d0b19c2365cc0d8c932926327c57b926d283e257c5be978d27a63f1491a968b17da5c545ff92751f8e321c9198bcd2906448cadf92972e36336c676927d2562561c7ae937d2eae55acc0e93b712ca606c4a29493258a4404be6895f1366324c91996a703d2079c11380930c1e1834b5d896712c25c244ae803d0992206485288a9280a5f64baa91cd1f360f3cae587c126a254e479e86c91e5e548c0248ea72ee16076ada8dc5288d5dc69669084a6fb2ed44b0929b247a329c65496390eaa5362919cc7f17ee2ed44b097092d4a5754b8b8bbf276e5f34bc68fc5128a524c57b895d283e2da45718b7d12be4f4c91a8bed17fe3f1c643948524b6497cb8c8bc324ce59dc9359157180659e4a408c9f24da5a2cb8a927501265aecbfd8967007a459491991232b7e4a5cb8d937d12c24edcbe6895f2d7624244a28819282622a432786430c9645a4a02921b0d2a3de4a04916f21d647d49968f35299a3d9430e81b91e8e04a483e537d9b8a342c6708cdb19da4ac4ac38d5b1d1e49f47ae8961276e5f344af860f0c1a2514a4989091b2e511cab597572536329c65496390eaa4dfc9be8d0b1b2e204440d90cb1ade54e4ad294452ee14df645494052fb248bc875581b88c6257a880c965128a4edc88097b912d144065b4948524b65c645da8bc317962f644b0896322ca2fbc4b297092d4a5754b8b8bbf22be3014b3c8bf717fe3f1cad9925f24ce49a47da8ce118fe321c8808ca12e2a49b493a896912c25c244ae8967007a31fc5fb96a515c645944a28d0b176a2da49db890912be2df4bc693d31f7e48cca4997fb2f9a448c57b96bb2b7e507c91e971b2eae335c66d956b19d233b4682927d2b0e3d74ada981b1b8a2064a0988a9269a2474a0288b322d24e743568695242e47d4a668f65037207540db937d1ec5606e4a28d97288d606664397beb02f5f8c5f55815873e0aea75ecec51d7a25d2c09c95f16fa4f4c91e57a1af420d4ac08c87d1e95603e797980da8a24feac05c2572431602612b8f32aed3097cbb451cba3964b3275aceb52399601e1e1810d0691563e4eb958eb00b2c340988b0ab0070254b2f538f927e419640c9118a2ef4204927905322ee3ee48328fcaaee33384bb89551271d60061e59796afbf1f5c2ac89090d921e2417597deafff52f48d857fd876a25d2bc3ced32f0d5fee3e687f10f915fd60499747217e5fd2bfcc6af2fd55fde1309072afeb0d24a5682611e86402439f55bbabca56eabf9c12303a24712bf8c5912fd95fbe2b695aca7734ee47bc57ebafd647d2bf6c69b2f565fae5019190afd325ac4a0972eafcf3a5479757e5a60e4cfc79a55dfabbe2582bf1d16517995f8603d951eafbf275c1a957ddafb624244b457db835e52f485c4f9b92c6089c04989612e8e38e40dc81bd0356533485291bd242e433c7408f9aafb3089c34094cb1eb606e41e79746aeab258c11380932d0a3a2cbaa9747037a4292b9ac6dd2e695f5e5f08be32fab085c7cd5313a626437abe9c227022547b697081e91f4d3bee77d91ecafa3) (q (ReplayFast.packedGroup 6 0x605601e9814b0ff1a6c7b6587d84c21b9cb05587b8786544a98bc7fd0d624c1c98b50898b3a422298bd009262e14b48085879917a21bc8d75577816255dac3bd5b3193d48960f49224a3fb087c8fe58759fbe547a87ad0bd21e94dce3d09372aba724f43ff95d2b0e727bc83558718b4261be2cf90cab0db460cabb586b91ee60daa89c4c32a2561a62f590b8a4675d84919586792c65dfe26181e72efd61969bf9216b0c7156434d919cb0c33f14c0b530fa8124c3cad8985fa5ee453ac18d16f3061400e0f39002b06702b4c19585d9cfe3cca986c5a10b3e54e4986985b8d9253c2b81c967050a5c0a7d7d37f0c693f067e08faeb0b353348ce5857a2be5dcac2ac3fd07ee484a8cac9db23293e964b0869b1f495c7e40d971eb0a70644842585182524302c17c4a9305d3ad64b3844d1d694d467d89248b097327cc27ccb52e31611e17e9846a56f5acc6bd929725164a6c94e92a3307f35946bb8d9124a242047e0983f1f5d48ce919894512c948cebf493b72466259495b97c8b08700f41cf91d8a46748cc4b2984312ce5fa4c14984f2fd24edc4b2984b0ae2486c4b0584f92c62584c27895f1366089c9a89726b09f4edcbe6523392ca4edcbf492330b3e612ac26d37f2411612ec13979caf8b521c67f97c51b1d612640e85e50be65a5ac23c4bd24256116bc9971b2c724a5ca6c96b2b08725944ae97072fd160a62199828b08335946bb8d9124a242048298fcb307f5ddc9278d8d307b356c952583b98fa40aac1cc2eb1eae0d3ac04d809243160de409961eb06b1fd4b185833811e046ac18d4091e6960be4ae8325065a129ca509462b05360a44b45593a822564ac16c261215d5c960499574af7324a49d4502ba2424554bc95829b0522594bf493b72aa240acbdb92b78b3e5d52815d3b7116a40aac15c9632e163cbc7f8c1e91fe14cf6494933cb05325a4c14895d2aa25fa49db8965305618344af8463256e259c1cf89b312c2609cbdc97e912ca2584c1598270ae2486abdcc963044e4d448dc973b1daa02c41c1953924365ee404a95750226048485f95a7275d4d464b184bf304e153cb5d95bf26a2444c3409724a56f5d7495b8968b05725949db97cd12d160a64b297072fd14d46adf82871212609c79c945125a24d448ce5827a56e3de27f8c963044e3fc2c12cd832a123612c11c923282549d6a5d8fd71e5d3ed6ada9446a8030c24a0053dd87564f72a7ace191c2a53d2af8d5f112b93df670c8e1b1ef9571e7688ed72b8d5e1e7669786a70b160c9c25269a4d23ed2b3bd6771f6949ae934926a9f7359dc9355053a0a63ee27e0d0531f815c56b8a9274b0435c5466d5719ae2a33627b4cf692e31496e92d9718acf33014b3c571797365c5ab5cd6b912b95b1eb63895cac431ddcb10517da2fa258aaddd5bb12c9560eadd8964afe35fc44b2565faa3a597abd5d7ab12c945368a68964afdb5fb44b254e9919a53a29d5c81527555c7e3b1971e9eb33d644ae56b7ad6e259ab53d6a712c54c7698e8962a0f741ec4b54edf9dbe560aaaeced12ab938ce2c88e3312b94ece71293b2a5e74c949795803b0062592bcac76d2f295d3e40b974eafd75fac4b25295815e4a52a95d52b12d15b06b60895cad873d94b6154c387c2530aa2ed45d12bd4f063b893c0a637205c2fb931a9f2352f47c856d99cca5b62c0fce8f288d4d46a5e9474afff5ffca3a4f9b806a448e09181d1008a4712764cec92245404e809973caeab1f4ca1f50dda94243744ba57d9a942516a852c24d23dd4b164a297b4b03b3fac08b537dab6247cab85c2872e1556fe0f381e928a148ce4a28fcead1706040bf8f2ea907520c891557faafe3de2b85c1812e15606e4a2889ea2032fdcbb9525fa226395c8dd57b98ace4dea7e3cbeb2475605ec0b9636a46f48dc7e3550daa1a257277dc969116a1b4c85c57f58fea4e2a78cc6e7202557767768f30af771fd4a87538da50a4e32845d08b1f893b265da94829f2f24fcb4dc7d30f91427649f87f9213945de7478d631af635dc6c78d8b24a245daac7c81112d15fa64b297e92b1e25acbde8968aecb5a4c80d57c9af6e5e72ac7d58f12d15c260d6898903553ef67de9716abab5754b8b571b99665c6aac7d7e912ca5ef4ac7970905fa5f2425e97652fd22594bde970905fa5f2425e969b1f2e4edc45a978310365e04369896112120bf425e8ec92aa2136cbce96bb1ef2257c2a795ad2b3e115423180952f7657748044f97ae1e25149db88b52f06206c369896112125e747bc895f0a9e56b4acf8463012a57747cb569b92c24edc4b197ef2f6e2514bce576587865d94908969b01260c8490e569bad3625149db88b52f06206c78c979caecb4edc45a896105fa02c41e19783103612f4aa8979d1ef2257c2a7846313665d9478c822722fa5194bfa4f199e32258a7cbd0090642597aaeec5ed23363c4490457bb92be41ccb2f8261215e0d247608eab079e0ed4bdd873d25da42fc8425221a6824022b4dd3b7116a2584bde82fd2f9212f4b4d8963276e5fbcbdb89452f395a6e1e1978310365d94908969b05fa3de4340937b012a0c8490e569b928a5e72bb2d3b7116a0bf405883c32f06206c764955109b65e747bc868112be4dec22a8095243a55d40928f56af6f22d430797b6af934edc9928969116a5e0aac7d70912ca) (ReplayFast.packedGroup 6 0x419c4ae993b237e089c7999107006a53bc746914eb347667c4af54d58eee5352cd0c61f2bd1667e0c192cd2a3242bc22d815b1e660114a63895d1cce00d48a791c5043a3adc7ab54c792ca1a6ca63599b90e223e44b2999b333a4c443e29501215566764b286950d5a47d2ccdc6b3202966664b488f91e7a1684a9c92bd0bd64ffa758c7dd20624862a68c95f0306117cc995997a43254c481856e9add20914ccb599192d21684a9c859f257a17ac9005995a15e257ab74c48d332e3a44b748485063a4862b74c96509ca649c4b3599789ca1dac79e848d090a123c4b284d909be2774aa88961231223ec4ae99970fa6649cb74978f0f865e2c7b299953322531412e803529a210c420592192eda257c0e88045238a3ac475b90dcb32f123470e8e1b13ba259c7fa92e6b32b20b4b0f895f3327258c0498227327652b2cc8c48d090a2774a62825d086210042058e7d2939663e77f8f0f1e6964aec95896ab31b56c434d95eab3175afc9d9598992ce22d4386598794362282cc2c95d00fe0e9409a91dcb30725741d594aab303397c729834eb2ff398c72a834eaa7f54fc198597d9cca54fccb9597ba4b2257c5be8b8531d965e65df946b17b64f1acbbce251c3e022480d834ea00b25742ac87d7200965d63fa86e70e7565ce7328e5d0661512e186944ab2e356c48f9596f85d2097490c596d86ba02240909214b2d713241aa59699f12529acb3c3bf32cb097cb275775aeea25a2cb1c95d12ce00f4a559334b2c352f4ad8803f0c2a069acafc089243a398c08a595daea225d2cadd49d215d605e7dd9259170a5e7c5e09231302e2582b7ac25d07be5bd2cacc25d294d655e6c79257a4a2495acaac9411ef247caca9c96b12861dac8cb5951873a55daca7c95f227653e4966594d916e2282ca5c1d1006a5f6a9d2c5eb2749479e3a691e6ac6f58dcb3c57e3a46a5f8aba6c1212e99520e5e69482afa70234be958ab837262aa8e8cf2f257e4742ca4caf7283e492aca3c9432f1d651633392baa87331f4c4b5257a4ae50e492a95511f815ec61ee97b0b2871b84985594192d640b449f9196b2130f74a8c53e7971e2e444af93e7321164fe04a85c1022564f67448e7d237964ee4b1815922e14b2e17392caa13b1f743bb909cb273406ca8d5937861e0c6ca929935869e0f3c39d593383a2011c84859318dce201439d592f92c223e4904592d9aca50c2ab1c7d52ac560f66b78d651aee364492b8fc124aa4494c1e8d8cb25712fc8145929a652632a896c96302ca44b29ccc7612731649e3b09834b1ef3ea4c7b53098b3a4c22c92c09131b161ae3b5986ab2471dac90f5921873e3fecabb53e1a8ba54eac78d8f127c1647e1168f6ab23b3cfca22591b84aa0b2416359198306645e96681caa6d73c44c39936aa21b153c886585b902a616a9b3d36712cd64564b589432039644e4b588fb318d5946264825f2ca1644602382d5058d643e49190a1044e258aacbd59712d564360b2953cb21751f48f9590983b63ccac82cea53209641e20c841312e9641674c8402ab3356644b55903aa723d6ac80c15b1fd563fe7908112b1fb3ccc7e68047058d4d4e9a9839f072563ee1139020aaf3167cabc58f98ff216743e0573d9fc65cf2c67c18d319d3a1e73e8e87296d63de7af8f80b1eb1a64a4658f1882263c2c79c159041d63c620b90dcb1df258c11398d8b1db4f4cbcf5659897a5962c75c5a12a723d5490158d1809e089cc6858e9895a056c20b840cb1cf1ab48cf51e3824e478aab6c9452ad9559eab38d82b1cb056c8e358e3928a1f2ac70c4b912e9637e66b8d5b2eae33a4ab58d052b0e4a04c0f58dd897a50aac6dd06310d95b4e25c96d2b1b3258c25f8165222551b64b184bf28d9635e34c91f2b1ab2efca8b9772b1a7112489553e3a4824f8cb8b581da1f66072a7ac4bd29e955be090956eb1a30f2cba3517799c25d5c958956b1f3a45dac67c18b1e5d63361df8392b1971a64c615713916a2044b895861976a2efcc308960b1931674b7758c7a33228748cb559d82425672c62c0b1044e024c1e194acb18747cc4f9919ea7cb1a6c2c891f2b0c7618c4b05637af1a58da937cc9324e649bc6538ca92c72327c3aa948127ca63065f59678ab1f5014ac79782af375e6c79758bf9f623eec57b980315c5612ea40984ab17b4a34be558bb9ef25d3c79858b9916a5e0ac5bc5852fd9469e9db89652ec2469c4b498b58ed21db4c59cf792f9962c601e839f23ad62bea508975044a047a982d30512c5564e8129592a4671ab490751a7a34e48cc4b458ada5661f2298bd31712c562ae0db8116a3ef14748fb51a792c625848d3845b12bd570e4b589212b855b364b589432d993ece4ae8ae31f65469e4b591a70ed65fa2c54d58722c6340ac53c8e311c2227ac52ccb52e29628eb59916512c1525e91f9496b13b25847e1989cb143455463f589f9c3e01fcb57589da2ca5aca774ca0d1dd23d52ac4d5892359626e3698716b1331efc3de918eb12f324c8aa9736b12b0fbc6c15893850a5c9ac48d16f2011623e7a2937eb11b2efc8af540185165002c44c78905ce6222c45c321243162261af921cb10f5eb46c74fcb8ad241aa829d0531f9562164a288a2ae0b1a6cb8258838112046ac40d00b2c3d5f169408ce9250a5f12c3dc2fd30f55f8e91d97e3246d))))) (q (q (q (ReplayFast.packedGroup 6 0x259427295cd0b3a257c9af859112ba3d94ccb848d08fa1214aa8951127365d341e79499079e16444ae8f65273616843b5963112ce4b0c7978f3b12d23a2c72f549986ba01fccb683330cc6526446d94b91e763cbc01792af2b6225a42f590eaaa232594ae6859112ba123cccb95112bce2594ae6859112ba257c21e9410abcf5ba479758f192be4b34799815b296d643e0b28227041d5abe4ae8e7f2d5d5736b138965332e123423e8485091e1394aa8895f0306116cae6895f0306589cccb848d08fa1214247896509ca554434d895d321e1a6c4ae95b112be116c09098f10ed61f0c95987d312ce00f486091dd2a7666040b08101020a579ac78c69b12ba63c4b48835d00fe259c1e795310f89643ea8896e928425f8479792cd1c5a532aae6d1f51f52442488395cd2566643c959895f2aa247d4b13848f332e123423e84851d6e1f5c3e98967007a4b0ca8f895f08b6060ca998161299252dc97b8195229d547ea9d8f2f00f6547a75bc95f0306116c7d4910722125084cca8eb71e65643e4ae990f28426654b3e8f3306660f3c97b807912d2580c7bb94bd2a664f3c88855cd92ca1f0c3be877f32a93ade03f83329d834b3489d58f18d3663c44ae589fa17e1ceab14d4930c1a183c81654c5a98a123423e8485091e1394aa896e92c523cbc1a79511079e01fc3e28f5b25660ccab57cfeb255d48a68058f31205a48a289ece992431643e3b591889d634acca31597d9cba65f2b13d1ef09ca2594aa8848f332e589c4af8eb120b2060cc878968ab3725740e692cd1fd63df603f9462b21f16444ae859f12be1ddca9192b9321e3df4a9c80492b353ac63fa87770f8163c60c18449007a532c7b3d2d927b966460e69990a1fb43f4adc85eb205940c681695d0b323056489d58819ef24f929cdc0832735548e47c92bd11dd5316044808f2989620e09098829cbf2574090876b1eca167ca9c9463257a1b2472f9522b2031a648874f7d811e3df2b08c07b28c560d604791deac53123cb74835d298939f613086df2cfd47beccb848d090a123c4b284e513ba55444af818323de1dac47d918912ba39f4b1487c30b423d942ce859f282260d4272955112ca47bc3b5918912ba39f44af96290f861674a08859f1eca168447d8183332e1234242848f13ba112401e961132026204bc5974d2a22656c79799912a3d6406272896512be47bc3b58e7d2aa246244ae96290f8658442ce8f65091a1214247978b332560d64b398352f16664cba698812a22656c797845b011e52dcaba90cf3201664697b9990b2b707340e8995b259939f6aa884e523de1dac4b294932ff610c4212918912ba23ec4af8183332e1234242848f09b2137c4ee96e91cfa4acc18b83ab074a5264b428e8b2062259c3fd99932e9a0d3ca899511012a3cbc7168e2f1ece07340e8967c9ecf52dc80b8f5f1f5241ac7b3902f31e259f4cc88f3f12d23ac489e4e7d891e1394aa8896523de1dac8c4895d29265ba44af848d08fa121473e81cd03a25abc03f9511259a3fd44b39835284139f6218895d12be060c23e94b71cfa54440aa989e9cfb123c4ae96e90862109447d84e50ed6257c0c19997091a11f4242896509b2137c4ee95512a763cbc7fa8e2d1c5e259c84887d327be258cbc5999125ee38cca3196af06723accc78986b12d1656e12b995a9d6322f445f939cb32366444b456e9811e3df28f7c43d2aa247bc4ae896527ca5ba43be877f1ef15ba6aa884e508fa12344af91ef12ba259434d90691f5216440c187c32566442c19b51ef92be665c246847d091e546c1ae95112fc354eca0897e11e5d5316a888f2eb32f665ca6291ef2aa2277427284df09b2121423e848d2dd22584ccb82831d2a1094218843b12ce3ac42008f5f081639f4760961d12bd3b064af896912ca3b0480d835726023adc79e88e30eee237c1ae88f912ca57341e78349012a666488355cda0ce257401a94cb332a47d48cf9153241e54e47828efd2a1257a275bce3d12ba00d40228e67238a3adc4ba822522153ac6a8d8eb112b966567d4910ab3333ea48a951efaaa2139426f84d9090a11f424696e912c2665c4b291ef1d2a1094218843b12be66641e787f506920d4c04a80932602258ca5b89211ebe454c7d4910ab333257c14189671e7a419c4ae951b06b20d74980999911c6236ccca895f26020d7c1ac895d2a7252dc7af95a12e1252f473b91c320363fac3428f3f006a441c0228227238a57343a786dd1f0e25a2ccac7c525661f6c3e7832f25ee25a4cc88989006a3ccccca919d0d321a54b2e95e9202a44eacccd06712ba546c4af9301214e52643e0832f0b4254e4a5b92f720163d7cad09709297a470c340960312d147be4ee848d332e47ba80ad0631f524052ccad4bd0bde06b2cc8d4cb233a443ca6656219f524b528f7c25d23dd535647c94d4b32f2584246847d090a123c27284d909be2774aa8999712c225a447c824512ce3a4482c89651e7a123424284e513ba554497b831b06463ac44ae807f243258843fa96271f1e429c79899911eee6654a6d963cb32f09144b3896911f2090c7488965332e0c441ae99990efe167c8538f8f079e0d240498963306e667c4af5999862209141218e9120b22594ccc99a312d223e44b38965102661e4a77999b2d3153be4af81831f1e258c049967f079e) (q (ReplayFast.packedGroup 6 0x4c0ccb893e523b22574cd48961268a25944a2838706f20dfc1c691ed33c2386479c81e9071e679c98196dd12d138ee0498227022655d485f8e3b23da25944b08e491e5e3e9c79d8e731cd6079c8078f5912d1403e4b2894527ca257406580c9201e66944b4500f834e5014450881912d138ee71d896512c2183c807860d1cea079c7ac8968a01f3cbc79c81e9260538ee71d8965128a4f944ae8f3903d2403c41788311ef654e47b099711c8138ee79781e7201e20644b44e41807e4762807c965128a4f944ae88a112d266acb72914f0f7e4df2981cf7b128a18347bc902d32824684981900f20b2480c13087992d39679e4b2859d128a3b3c768860f32e24f948ec895d007e5d2acf0c9650b3a0e1c1c691ed268a25144b08379071e3cbc7d399e10c1e65c49f291d912ba00f44b396dd12d167860f38f3b071a0e1ccf08968a3db47b44b5534592ca0a5c14a838d070e4d144af816533cd4d164b583dd25c1679e4b0894312be0de41c799e72bb216740c1934525ea533c7208e3b1c6a532c2109090a68b257ccf38183086a38daaecc2272bb1679ecf38961268a0dfc1c792ad318e13244a1859d050a259c14799e712be0e1c1bf934512c24ab496d99e92036060c4b488f92d7208040f9829733ce25844b48387071a0dfc1428967268a4ab44a199e9237a024404592bf1f4e3ccc79d843510323d64b0f94f8b18f631c47c8968b18f257c0499575044e060c4a198c7044e1ddc7bf58c7b18e465c8cc9325099a116c7bf994f12463984a2456b98ffa250c1aa834f04c21ddc84491990f9e1f6c850903b217e1d2c3a0561f919a4932cf4c9430b3a406c0fb81f925ba0d3c3bb896911f24f5a956c95f030607344af845b296d679e4b4838f12be0a144b399e70316057c79d894306f24ab4a9c99e90eee1fd43e587dd12c2535426492fd2a66116ca6194f91cda653c79992cd25ea424471a94ce9cdb257403f99c528c644ec0789090b25f23e44b059e992c20e1c1bf828f050a259ccf3837933d20f844af922b325e1eec736592f92be057c0c5992f11f2257c0c5815f12865b941f696a72c3e5ae2c97d32510265ae2736c8f912be062c0af94bd1cda5ae440995e910e664bc40988f904c221649ab900cb25f2334a5e88f90e861cec3a690bf2cce663c823992f2b621a6c0cb985ead73257c264845b329e022ccdb834eb3d3089c4af4f598c1e6782be9c8cd2e254ab695694e6b3cf0a144b3828f06fe0de41c3838f257e526c04891df12be4bdccf3895f0122477c97b818312ba16443ee95752fa638d485f82271e72250c4b0869b1eb267a43fa87fb0f765ae4a538f7712d1529e79894a70e7e4edccc88f7eb3d325743ee8f590f9640b47bb8968b3cf024479c89430ffa1674a4d895d12c21f74b38869b0efa4bd47ac8f3133ce1ac489659e792c2250c3069644a26b406cb5854a784c21b7ca5356b992ba1d343a587470e92024c4b096b925ee154c2ac90091e86406c1a795130666132c8639198ad7325844ae96c12d72175489a5061a26a4182cf2c95d024201dca3159e3b0362592aecc0932bb167864b5999910326502cefc8192dc9434e26590d2b07760ec4b358d792ca1824c6b59ddb1ae2592cedcf4321293a1689d8e371d096766c63896aa79744949c393caabbb0d0c1a291bc9e0f3c1caee59d79cba394c8de4e599cca39648de5389a0b20cba9e8ccf727a24e22ceac8f92349674e75b92899af64a22b57c95d007a5abace8c245065d673e6b18d7d286166f6cde8960b39b258447c90e70bd6672e31b90eab393011c80b59c7878a013ca5f532f8b1a4cbc28c905cb38b065c0ca91d8a557048495559c3abee57e4203537592ce4024bb19374b383090caf959bf93ce46a2cdec55322d558067bc96009e33233478c59bb88924542c5bd8b712c966e64b2869b318566de7328e59041d576e41295da9c6f44ec71b8f80b36b16743fe8f5aa11b2334846981ab30f661c45159b3b1ee66c64da91c6b35f0d7419959ad9ebe3e02cd5c8b5335300f44b359a782521722cd2c8192df954a6aeb9529066d513e4b2894331ad565e4b589430eee565c50c944eb2a723dcca9528392c217bc34c9282ab1b5634797599b80f64892887d2f7221d53be35888d12ba561e632190eab3474b44ccfc2552c1d4ef630493bca4ab1de4bdd525399de49f4ab9928524a6414c92a9251202b363c6bd8e8f2b0e597683f8d02a21b44344b055db927e2334aed4f879c3a385c7ef84c30691666686388f92e1d4f3e1e783c30f895896b128400ac0725748fd95f91fd5547e3d287a912ed3ade6b795b51af664b2a98c6c729e1579e13086e70699397e09383bb02315266810913b1c6e4fe29cdc2412be544f63649538aa23605cbb954e1879e1fd41a754c5a50a45dab13d2f7233940e63fa9038b32f257412282492a763ccc7f58e6eaadf089cab75901b2022582851d53b1e5e01247b151efa3de2582722ce45214539ee4af8f33259a39eca5b55cd92be060c22d9421220e63c28f7d55109ca25948f790592b9a1124b19999712ba589c4af599792ce25a471e88e321f9589eae6844912ce25a447c84252c66589cccb848d091e2594a0897e11e7654cca6294bd29c15736b1391ef091a12144b295cd0b2225744af818308b65444091812131e23a8c89e5511891e) (ReplayFast.packedGroup 6 0x4cdac61d8c312c950561499414af731adcbdc540187ca5002b9dc7672e754f469e88cf4affb5ff478d52e19c5238949f356f992ca1a6cc61555b8c1e3de43068f552ab547b67d486b122255766aec838d070e47b44b584c321a2431cb7c8967050e0a04970838f25a202448ef949b25ee25744b2895f12c225142c8869b33c5576626496f912ce57649a291ed12be0dfc1bc8387071e25944b4917112c223e42ce893f0122477c97b99e30d36526c4ae5171a8a2024c4b0859d127e45c434d92f5213244b28b8c93f334a05fc79d896111f220642ce895d007a45c4358914d2a4e4b5430790cf308652ac81692cd25ee51dcaa486432f4545c60b29170b3c725840b292f5241644b4331820eabb325941c7837f2df2259c140828723da4d141c38969099224fccd2881912be5764cf1893f334a20644af80932e4a4edc4668165321e39847558f33259a63c4740896102fe5aec79793e51142477c4ae94053356032c0d259e3b3c622a4306860f2d765014816895f01265c94aec990f1cc238bc71482571c7538be4af8227012644b479992cd1d022584aa4970928ee56c44ae864b20d13aae12b84031d560d52b7cd1ed268a257c1bf8387071e5be4aec97252ede024c1138e2f127e259426489692dba4e3c40c90e52d764edc0b2912d321e52dc7308e7b27f2433c8ad89232c8d38beb7c895f071e0dfc049976f23da4d141c6838712d6130c4b4921312ca456e99288b512be089c4a298b911424edc306860f2d76442496883e7321e3ce48ef8e5d1ef2456ca729380adf34d14b7c896921ca259299cc8c72671418696d9060adf35be44b28611268a5be41c3838d23da38bc49f96dd12d138be2649213264a25a445a8e2f114225144b24e2f8c222592b7cc4c923da4d141bf838d070e0e3c4b289452df238bcb3896f91c5e4d144af896502ca13241bf8e2d1cda25a4bde94e704c21004a738261105e1df479e8ed709924e04b4e83e7325e6502736d34512ca38b4736902d128a1ff478a91ed071e526c4af87fd2df20b049a28965217e38bc716894502ca13249c2860d1ef240b44b488b52f7a206474b8f2f325e6504968931f20665ffc4b0874d1cf94e16b6e8968ace325ac90990d125a24c944b488b51142183430780910ffa477ca4d831f12ba4874a7296709e2b59c44ae4e6d928a1834b6e89689cfb567ca144e979d2a3a5c2004e2d928a183cb6e8968adf30e348f689650b3a4d144a2837f070e5be471682a91cfa39b43fe877d2ce2257401f896920ca22d478a94e69cdb39b430793850a5e43bc7b04e6da68a0e348f68965070e0dfcb7c8e2d1cfa39b4bde89689cdb257c1c6838706fe4d148f696f91c5a39f44b289451cda16740b291cf1f02065c96e89690c1a3de479c963f32824b44af692d32fcd39b640c8968adf30e1c1bf9345071a47b4b7c8e7d1cda20644b44e6d871a47b44af838f12ca0e1c1bf93452df239f40b284c906f239b49a2838d23da0e3c4b2838706fe5be473e83791c62679c4af859d128a4b640b284c91f023ea4cb58257259a022c1a7909d12ba4b54a55596b928a5ac4cb58777012225a496894b1232d39b671881d125b2679c9fc840101163a541a7909d12ba39b4a4d92d31e5d39f64af8965128a0594264896b2426434499297b125a225a49db8f39012222d48e78f81114207341148f790d8e12a473e969f23155be61c691ed071e25949a2894506f20e1c79b96f92ea6408cc91860d264a552c4b456f99e6e2594b7c8f3712ca2514c1c99e10ffa16744a2895f02ca1324cf38f8125ba4bd430695b1205a074496c967129564b349fc990509020cdacf0d0912f7a25a2c1cc95f02ca132490997b1276e089c7c0554b916a2282b7cc96b0b3a25144af816533ce3e0496e860d205a25a440c96f9232d38c684897bd12d147b69a2895f06fe0de41c68387071e47b47188e2d1c5e0a1c4b3976f2a9625948728968aa9713244b289450b3a552c4af976f12ca16744a28165307225942ce894512be05944b092d933c23e049db95dd271e25a2aeec95f128a1ff49db84612f625c3c25484a72bba073c0e984c92f66022ccad583992d6679c7c092d933c22582aa5d091210a4edc23084551f5207dc11192f5266256c40d489692a964194be4932512d65c3c4b084a9226652bcc1c51eda68a0dfc1bc838d070e0e3c8f6828b1d2a0a0474b89671cc647b41408967268a257c74a8e97203e4e3c4b44e6392ca398c87289689cc7257c4b584c312ca258473187fd2e1e407c70e939f2bda3aecaee9968b3cf5ef44b459e183ee4bd4cb595b10d36095ca5592cca0473d54ba955dd92be1154230894512d625a425497c90ef252bcb3892f712ba5284a314e63928a407caec97250126089cb05811306aa1fd485f8e63263e1ceccba874d0f1e4e7c0b28eab2db23ccc4b495dd1e865f24811859f2b4938eeaec8093203665aa80fd3b7119a132480f51eda68a257c1bf8379071a0e1c1c7896123da38ec1c3838d23da4d144b2894512c20de41c799e11c923cbc7d399e703ce3cec4b289611ce63d644b44e739cd639cc4b2859d128a65c4c6193e5319643044ae80c9034e25a422888191141679e4b399e703ce3cec7248fa71eb225a2cf3d6dd12d167864b2859d070e0e348f6894512c20dfc1bc838f33c2386479c81e933ce))) (q (ReplayFast.packedGroup 6 0x20441d59a2f05064352a36c96302ca38dca3698d91cae4ab28d7c03903a206a28d0d1a112d553fea9594ff235e50149675a198d366862d1cda3912bd690e4a297bab4833bd43a15a3f8d365192d1ec95f009e68ee4af81613473118c7c056e1adc268ba903d2f7240d68de4a096dcb46b25ac25f906ca14b090c8525a3388ce3daad18cf7921a946de16491b6b45f5014cd591d2b45b250c45986a30fc223cc8d55a2ba17e4edc7c051b3a35e27ec8d95a298f8a283c3e15a278bde186acc3c8b5330d6896a7297bab4472ed4bf1574f8c1a5d3ad10d1132376395c9665529acb654a2d0fc24923714ea649286b511964ea2cd6d9ad2b01678ecf1896ab43b547c67b50d5919a606a86bc3bf21ad57fe26595fe9d0b3a1486a5a1ba03654fad0cc5532d8152ce3ee8f65128a52cc50787c4a46f010c30b81a6b393257c0e899c8a477152ca5753e3a8862ed47df8fbb27c661844b0923b246e5caca6c8f4527cd685e4a299b4b42b41648d75a1387ba50b2886c9610d324432d08d5872ad652867ae8fb49ccf399c20884172941683e3a782db12cd6836b26967cb417259c224827d2d6d425e4b28609212d66be03f99aeb41328148b65925b24a258ad03cf6703515d268e3818f1f01513e9459840a6531df43bf89652652513ab6bcfa912be0114b6b945d2e924582d01c96302be5a9a7fbd45d221603ec080921cb40b23e44b453d792ba56c401e91d8b3f305742045a01b40210f4cfc896112ca16744a1895f27ae1dfc3be99291ef26812b80d6cb2f254f5e4b0896512864f5c30498caa7af67e44af896112ca250c2ce9a0512d223e49eb5a0192be25844b2859d1286259c0c19a0108925c0414482852c5265c49f2895d007a542c7358ff51c9a3fdab80c96712ca250c4b09a01089216740c199f92e02680cd02c967089225840c1997127ca25741d5803d2a16658c73f8e6b1f22393488e81f103d5680e307860d328223e44b45a0192ca1824c6559ff993643bebc990ef19513f165da896117aa3f145e699fdb17e5e32cfdd72b2d5964a6c948964b3f3259c0f381e91fea1254247896712be1124c2159f79af64a1ccab59f592ce0924ad19494a36f09248db55ab8ed656aacf9c37b25661f22a4cc95f02ca116cb7a808b319e5262cf8c95f031a0124c7d5331aaa225942ce9330b3df257c96c985eb3db02c47b287c0b3d73ccc12b8969081623dc40c963d2ee9452e22c83dd22953dde175901b06a9454e4af825d203d3bf67aa978ea0df12f4837520fa41e3bf48a954a792d6204cb7256ada2ca53644b18f3f2d5a3cca99fc94531f14c5e4b193170d624cfac2fc95f227626548234e559caa39848de535792ca25148a6588d92c22ed4c464f7f9e621b7cb5456b9a1964bc2cf1c81933c53b1e4ae81212d553afe84a8f3f27a1642e4b2894132153a367468ebf1d8e25d2cf4c257318f0d641a652ad9d0a056c799542d889250b29d8c83b276150b613e942ca15342a47b14e35897a0baca104e4185d6465aa3dc9611eda436c48288bf28f5678e47c99e2a01f432c92659a9873a3df2981c8c9119e4e727acc0451ec539ce14b9410b2d3431c46d92109cc73cd47a292ccb3c3258447c85eb33c2439aaeec4491fea610acf0c63f21d551964b0855328c9461e8c3912ab073431caf45923a1463cbccb58feaad3f259c224803d1d4152c6863847d2349583617e960ca75b1d349d6558992ce1f4cac4509dad764edcc99596b92be0604113804922fd521ecde8f34a5c34b84a2b501599aa33bc93e9573250a4054a4359e79caa46fa718c825119a227abf3ced11d9a4b4e41288cd286d58fe1fd8f80a343247c8d050efaf2661143aa8ca69cfb402497f85f510d95ffe83f8cfea70b0a3c8ad4f159f52463a87bc96b103243da8cac96b232a4342c97c7c12a1e1f247b292b31ef9585e8639616ad3b02fc062832e9cdb130c0498227219e0454cbf8f329c5b04b490a56718b2224f43fd94a2ac8f1a6c97a515b85e665427a8c8d11ea139ee85f94909efb25747f58f7d1e6538be2718e2e9ea320247a8543b92be116ca1d59bf92ce66fc8f44e3b9ff25b0402189669c5f0f047b558e1895e6382719d2f71c653aae022895eae5f25aca2f972eae4b151c2b19192af47079c0f49186b087060ca05512d9c4a387c177901b2a3945c68f991f512be3ea402781851f014d16a9d93e512b9443e1e1964a9ed33da45c7925b290a2da44dc8b909f27259c0218f929f2b257401f8f94a65f4cbc4b350fda1fa25a2c0bc969299a42e44848960af371ac496b57e3afc62582c90c27b32413e267c4979aa61f5034987530d8ec24c3291bcfab246d5d2e7bc974a9f573eacc0b51d1b19e4742a88cfab2a216556caa8964b0cb61944b058238eee608ab00cecd2c01449e893910eb28b1ddc17799769e5b3cb4ca258fbb1f6257ac99d93312bd6646cc8895eac532504b145943902a650a9b5c8152a61479e8f389669e173c2c9b5565188c65942c65d8cb12c95d563b09754b16362c44ae53e5a7ca2592c69c27d31a5563e224958ea3fb0ebc8fe55d38d6a574a801d00312d5611ec23896aac8b1ac4b2255fd889257f2a3ac3e703ce51d2836c96b20da484acf1c96b234a28448cb599b85f2666acb6c07f32d961ce4b19873241d64fe7d4993ea72f0a449cb5337aaa2) (q (ReplayFast.packedGroup 6 0x46275ec3c301625d32759c32f066a3acc75e5ac1a0363ccc12b8352ac773b8cb1d50e992c21a9c87452fba64a125497d5abfa76e116cbce559992d61d94acc5abdb3623e02d5dc3dd346967de74799f69ccb399472e8334b573011408f5ab784563daad5ac81912d16ace40c88a0b563259c01e8449073e0a1475050dfb2f25ebab29d65321bd5c864ae85912e416abe45a86c70e195cc6b98896ab55b5764b93515f844e457ad55d0d113ba40a2d18ced11d9a68c2d54da9d313e54d2d53d2df20015ab69ce9a852679426e3ee909a9e2f0f3c3fe9534aa2f116caca825d08196a5e5da9234ada7119cb69585fb0be257a773cf791dcd6a8e70e8e1712d60f947f056f3ade625a29b0d36112c15aa637296a8b3b7676c9e84e9f92be4524af68e9f28d96876d0e8cf4b54b204ca3b5271879e3a2ca879462a4db49b493896cb193d5cae9da915aad0312f4b405a91976a65e2d50c4a7095225d2c30c1fb0402044ab32c24f2cca3a8c90c55d5abaa25844b2895f1f7a0614c30978d1f766a7c57152499f764922aead5d512c15bbe4a296eeabab57547dd8ae31f622bdcd50896312ca161434d9a912fd63ea44af804f2e556a46aea8fbb15c66a844b2869b1f622bdc2c29a91354a57547d88af70ffa6a8c7dd8ae33542258c4b2869b0b0a079c5709a91352e257ca0897eb2a2e3f7c2e28f16b54b6a944b3572b82ca68e278bd5ef25d5635679e982ab54b6a94bf55aa3abaa6a844b18fbb15c6259434d9aa31f622bdc2c281e703d26a443fe98d51f762b8c7d88af70ffa25942c295d934a963564b394512fd66a7c4a285c51f7a183430794930e7a1cecc6a94e51e2e5cac71a96acb54b171c2e28fbd275a1cf4c6a874729b16a8e7d88af71f762b8c4b2858503ce07a49da902512ce5fac2e39a54b54357547dd8ae31f622bdc4b286b1316d5756aea978d30c14f1625e82fd27895d8e0698f62a577136c2708974a11f0a0c144988c9e5b1d2c3a48f2d211e4aead49da9312cd43c64b3865d21e25d8ad4fc94527c96a7602783c52a696a6e17e960aa0a31644bd55a91b522258c4b084bf276e6a5c4af8fbd02ca089cc6a972b119a653ad48c9651f7a6184bc68fb115ee3eec57185850d625fb44b0510180fe0dbc1d28334abaf5bfc8d95a998b221fd4a515a579fd6399c12b90ae9c27257c842995b0242022408f5a93a0125d8ebb193f29c7f257c0b28e3eb52f4c9473a849108fe6a5cd498fbd12ca6184bc68fb115ee3eec5718ae11c26259c4af9411128a1f742c287fd34ae5764d4c89609c27257ca08802f0b0a01240c08e131fea51444a296ef336a4acca8d95d7065e03348ae92d92202501414e88a9238a4edcc78515d9c52388cc9c5a09b4124572c6acbcd176a2fdcc6a51e7a3ce1d3428e9a08a203575c19792cd01ae06a2d49c3e52a2d6a66c018962b52f3a4ca8b9a9735323a4c73a89612a760f744b2894512d26a4c82c8487264a44044b388b52232257cbc691b32846215cc5f896335224142d4ccfbd30c16a5e5708fbb2baa5e34c3055179f7a6232d48c165320944068808965128a1a6c2c893e52fd65aec4af978d1f6262fc57b89630b8e01240b29a9129a544065718fbb2f196236c469100a0a33ef4c30978d1f762b844af804915c63ec457b896517ee5dcc828996b044e2ed47f58bbf2a2e047a828c58512c61ac4bf65a959d323a8c1a9588da5be6232d49ce9312ca6a4c7d88fbb15ee2b8c4b09a9512ca6a4c7d88af71f762b8c570895f0302258434d810f02220f3c8429a9112ce0f0c8285a95a5be258c35898b6b523504479b858508fe1244b8582a1128a47cca87860d352209249665a93abaa5e34c305a919eaa66bad47cf552c616a365fb97aeaa2f08040f98bcd17c2545ac63ce99318d46ce8d98968a2bf457c8805861b0c22fdcbb95a8b9b8a12546e15a899eae546ad43d5d926556a16359939cb507167c2d08f7eb503439c4b45a7f9e66406c12b83371d4a42bad3ece3727f244eac31d4cd12c22424c315a7b9cce55d2d3cd96302fe06047ed53e3a7c6321a8bbcce1199a3354677965d250244147ce8e8f250e45dad3bc95d334e47eab90d72112b9595e7ab901b043a04dcb2b5627a99e589ca314fe592d6139496f8fe49f1f54e47c75a7592ca1ac4bf554f588c653d2d39d4bb1e5d5c068909700b4e325a42f68f110cea19c4a3491b0b4df1b6436196a8b4db24cc3f09a28b2d325accb4940cb4d72f645f75a6990f621fc4bb594da1966532b70c8b52dc161364b086cf107a6132c22cc9322aa5efab80d701308939a64a18e689caf395c732834eb4cf612479a5a6592c21a6c2a585ed2339698e1dc83572d6169863568692b4bf42f4c695a5d9ef25b7289ac2e72269696e82c936cb4b309149a45a57928a1f12d2ac9452945694e3eb9a198ab216e2b35d01b2cd659d2c3fd87f12c143168629a18ac7f0fdcb1f512d811644b2d28c3bb2d29693e98887c4b49b2334bc15049916e4122d25c8b5115541be837896a9c7725ac25e906c9e1b132c26191a4b0bf05640e6985ea2833d147148e2312ba0b9c1cc82492cea45044b092f7218e1a6c786919d218a52f471d92cea227258c045911312c2132c26199d4b49352f49674f89848a3e22d23d0a7245157064a195c0adc366aca0296e112cd691645a8967116a) (ReplayFast.packedGroup 6 0x5f3e72697cea78f25149e34fb19f625c5c5be9350a4c3498486f5ae99f7e545c933983535d145067139140ac4f589c4b059ad902e66b27fbc1871fed648ec91895eacaf595c4ae50f18cbe43c2b8cccb72e31608665b9820ae2b32dcb8a571b996a608288ad1152e354a6e88a929aab6756cc9365a23ab663282a40d48124d94976a408ca0acf32fb4b3c577397da5dca7b4cf6924b9496e92d8bc2aa2f496c5e24fbfa4b64972a21d4431f7d4906a218bc09f773eec92052599f7649627d8cfb1248169bed378f30b09b20ecc264e1b9c36545a74fce9f12c53e2670d8f88a8db51b44af5713928a5c4a7d5cfab344552660489498a55b4ab44af52e79c364b9ad53daa712d564f64b1993d33f163d6c7a8964b3e75544cf957e39f565f8a7b5c3cd1ed555de13d9576b41368244b35a9fb53e2592828d05112c96a1e1739a86b45f22d4d175953b2a625aa91bd4bd246d44b63bb912ca7af1a6c9eb59d5b3aa25aa955d2ab12b969562c89a54aa032414a80561f9022587aad5d5ab12d5677ecef896aae535ca44b25ae1b5c225928f8c56b23e16abed578966b58f6b1c4af5aabb55625aa9d4c93b2751580676896009e173c2c4b1585b8ec6616ab1dcedb2c7545763fc94e50f954f1e9e38ae332f667f434c8609318565ee5fb8fbb24b2496ccbd915d2cee5ebcb769760af1b2bdca0f9230ac8b5394c7c536b8eea4daa9e3c591212e67f2c49c4e5312562fe9669090addb2df44af8af7283e5bb29ffcbf716fa3da44b18bcb27fe62fcb3b997b278d6b9e7de8b7d1ed26b9cbb096452f196baed758965128267f2b1bcb7d1ed23ef45e2915d12c62f2cc1a96452c6e49a2cefc94133bd67f65be8f691f7a45745fb96772f5e6b9ccfe9760b5d76bac4b25aed87865f42d75dae116fa3da457b8fb132f64574d758b7d1ed22bdc7d8997b178a2ed4cbc5aeba4d22fdcbd753b39cb24eca86fd26721bd6ba6bd79676a1bf437cb3b53c7a78e5ebad73cbc528d5631ec638b7d1ed1631e92e8bb51786499c5fb8fb8adb73ec492c56459f623eec57b964515c55d865e28bc122ad3fce4a088192289680e1ee9842b06b258c5e5916534d54c264a29308a2bb49745e29266a78f2f145ec93c6a22f2bdca0f9116a9132594d22c6b1316d4ffe5e5896324ba49949339165176e2f0a781c16102fe0f9cd5f994e9c7338e47995905ab4664148e65a81892a64949685617ab62630aa41c28729054b9e96892e6b14748d4c515439a872259a805cc93193652d2a41c39d050200f47ea57298d325ca2c29c95f1efa566c1139693008a614ad54c227355147ee4ae83b123f566ce4af8fa91ebe66caa78d4f12a7168ce11683d13465628ec5194829fff3ff47ff90b2ab7325a445a95b89ed708b425c84e11ed5548e97b9858a38701247c05a89844a08b4d4455918b3e16844a1959112c2470c4b495232e9e52e2d23c45d079a3daa796c6b31e59572694f95c8ab2356444af5a87873a6a1aac8d35f12c65644d2395390b42167c80589610b2225744a188cd1ef222acb0b9a811e0625a447c93ff3489585eac88943119a16842cf900b12c6691c7bc859112ba4b7c9618967349625a283ec04520f9691e2c8895d1dae3cf43be9a4725bd56464b191c31282257c113959105d616742cf859125a6257479e877d0dc2666cb0b948926be45740f39922ab2320948e1959112c1470e8e1859112b9470e8e1892112c660d44909a0312bd60d6ccd88df306a54e479e8ff31e5e257c9618967328625a28e1c92112c63fccc1a88df2a723cf496f895f348f54e49618967328625a27f9d8351242258c2ce88df11ba28747b28ff303ce07a4a9c85a11e7a4b7c4af976f31a2089c85183cf07863a2c46681210f92691c370966129121c143a1940512ce65ac0178fe89fe724849af895e9fd343648e6599385fa6312c1ad83512d2664c2f58960b06b183484659939242258c46b8a1d1eca257c113999303d20c14c1a8fe912c23d7c7f986812385664e48f859d1242257c7b2818323de25a479d8ed71da6237c46e84cb33265f4c4b384491fea5d84221599392c6257c1138093092a0fac2408493217a664cc9196db318e4572b6dd76f25865b6ad72d03d21561d0ab6dc3cf2db5664e1e19992b5c7257401e83ab23b1487e3b5921eac37586c4af4f8f92863e3ad70c6091282632acd8c95f08c60594d698227009e66c2d6fd0590da65c0ac9cc2eb32716b766709104b5b756d46b78d7b1d6e5544c1e585d84921124c2e5abbb57625aa866c4bd219946468cf89f523215ffe666929f2ffd53764b094cd29b9698634a9a60b5b35c7cbae5a41b4821cea8f8c5570cbe1e848f8573192d63decb98530792c61ac498354b5a96a5e4a721c77d328538e671c8e4320ed65fe044997f2ae96b5e4af95e3030652da886d10d21956b56d5591ef07ba129294bd7932e365b2c94b5577873e55dab69c2292da556161d9821f2b096b4e4af804f08c638fad68c9212a456b3e12d960eb59b25943049568a46723e48ca4f2d92c63cb4919903ca7b3356c6b194472aa24f62d65c37106da578ad64c28509ca110ad63c1831c523894710845b31e155a64b285912ad163761ee98dcaa1b25742c8950cb58b25acc8a8a1d2d99551e4b293292b4252e2a15d595285555965868b0b2aca551cb435ac38786)))) (q (q (ReplayFast.packedGroup 6 0x6cd694f95c91a0a3e7494099f6a943341467f8fad1f3a52827e2cbf712be4f4c7de977b1f8a5dcad99c3372a360cc44ae92f727fa1a6c8fc59d9ab226762d5cd01b1fd66ae2d98cf2f25a24794d97c1bb206565d64669974ad0b0f3c3fa8093219d393e1e797d0b65b5e14b8592d09d4b09247528e9912ce4464bb59325097a42ba90fcc8920164a64c6f59398b3a0e7495996eeb54338a471198b92f06259ca0299ab04920eacba891cd05ae0b647548e9b081a1184d509938af6f5f343078e271c5225143fa94e50f921f04959859f2a72432c7bf97b70dbe5e0c82c89670e865014cd58fe8b3cf3984cf34e138c1a22827f6c3cf06fe1f028e2c1d1008e47129c1d68b12bd686634d9a18b47f68fc4b051db9e625394372930ab5eb0d2c4e98350abe75544af951fba5ee16b48fd4e2bb336619c79750798d3a1a5483c576f9c924afa77bc3c31ded6a964af896333e26c3aca1d2492ef25acc64997372aca48f27a6cf4d12d14b2e70a92df24554316862895cb5a31f74a1f4ed79dde46a27a6cf4d12c63b5c768902d2ba225827a6c96512863d3437094e712ce0e641428ed71da240b476a895f23de3cf44b09ad12eff5dfc9655229a0363d4a7a6c96512d23b5c768902d2b22250c3e08f4d12be3b54a4980930f8648a482c8f3d32862584d528921361e259c95983cf05125dbc715844923a53d364b18ed11dae40b44b495d112c1513e6bd944ea7571dac9d552138ede1dac90955c9ab925ffa73bc40313b6101ab41c16105da5a0a73cce791cee06aa9f3cce120fe5a44a108fad27ce48faaf9c4e50f8146de8db8966a467431c919591b88c6013c1e2991a9fb33cbc7ec95f2a5731b1c95c514fa40a66cc90651ab9b0622046c2557d88926b22aabcce12ead659625e9964ad1f5a3caab58a9b14a5b2cb8a57f98b0a1a5cbfc568d84be13241e5968ca4a735bc9295719b09e5c64b65d6cb193557062ce95c0a7eb55cc9fa938d19c262a47474eb99d7255f44b24eb992c63ae44b2557daafa25827f3c2612ab955f6abe8895050a10f4b9f918912ba3f9c34c91aa9fcf2254142843d2afa224cc8a973f2ff610e425e8fe7112e257c46488cf0882272c9db803d27ca46acad8869d259e52f49ce920925ee453c1d98e8b323e0e9c7a6573f8ed60bbc83751ab887a224c1429915087255f425e8fe7112a225c446895f1192233c8f9919f1eca16848d594bd2a663fd4047905aa3571ab487586610c6e3ff4b4b91ab1eaa42ac3e4557d912a0a14cda8893112e257c466844108724edc4b0991527ca12f44ae957d0ed21d84177973f12ba23344af84410872272c141843d276e56c434c950b235e00f4d638e6b2ea2532caee953b1c925f3cd7a91db07660e9c1e68feb0242095c9c1573fa3e6467c7b295391f523d6480f8ec731e155f6142889511260a0c1448897119e23244af896127ca25744669915097a110421c89cb276e5fecabe95b10d321a5434e950b2e7e4e7401e9ac7297a39aca6592091fbe54ec7f693a329f21f6474581b303625d14709557d912a22344b0957d1126225414288cf1192225c44689612ff6467c35691f30b42645446684bd08724edc9ce89772bbe485c4b493a50d9255748d982611102102ace5c9610bce672cad0501fa9f23d7cac08968aafb1f54abe4eb985060a244498eb925be64544b04eb9919a13244498895050a257c21c990d276e66d42208165296e3ae41139a7d087a6adc049901f243e643ccdb91891cc239744ae8961322a6cb444999150126132444a895f33da53847b282fd2f6a259c7278303319e0f7426481652d0a46244ae8093044e54ec96189a5361e079c8f2820f297a198c90b95b112d200f4484962b23b96cb6ba6912f1cbe0d1c7469ad4b6574edc4af822702ca0114d5e5b29a40a63dc9065b278bde25a2864d0c91c7d3d660918f58b64b1c948f457179f52463a7ddcfbb2e2e2df492451f1ab62532ca0297dcb57b6af44af5773976a5dcc4b0585192c245bcc2891f0aee75a24bb99165179a5de2d91d4cb30b16c86afb95f908053e064af8f81212208a4d6592ccb49356c4d245b1fa18e23e48685b1d92c25c7c79885eb242d6c6e25884bb28816c669e9979eb62f0efc711825322696c563f987cf0f956c4e9e99778a1af07440e690d6a9fb23dc3b594fcb0174b34c0592cd06c20d94af15b119f526bc2d7ed4b735fa0da49665575aa7655d2956d2df25596c3e4b192df31dd6c36cc0914ea63b258c96f931cb617257c98094b6b61312f412f9800b60f01fc8a75b05897a0f2c12f967eaa5b48444b090c70bde54b27f2c25d1fc96c0ea8b946aaf4f356c666984f2e6e49e4bff957319de5974ab595872f4d6c06cd792ccaec3561cbff9760b56f0f34d5b52ad844e4be49565affae6e637abcbc16107fe5e5c7975afd92be52dcd6b836106c64b32956c4bd12be05940499513041e433ccdb92acb5f71394aa88f5ab5f30f3c3fa9680b5ef1b4c3e991e8b5eb257c7258e4d219e65fcc785af39d1e4f62d78daf112bd470e8e1930135e344ec80b815b008a406a8e1c95f32de486479783ff23856bbe3fa87790f815d86747956b27b15bb64b2859d2131546622d99189d273a4c7489519048a3a4c4b397bd080159de4b29591231d67e65ea98c0a4db0594819569b8ed65a6a86fd4c928e9) (q (ReplayFast.packedGroup 6 0x675280bce6d1dde3ea434d90bf202e5b044b48e5b218e699435899bd281a3cd47a292cd2ad21184b2d5a659cb6431c34d85913312259c4b49017276e1f747d490bf12c6116cbe491190a9669949d88f6f28f65b1cb3886b52e8d396e34d85913312259cb608969202e4b649db87dd1cda3bbc72d8333066e4b3497b8f4504863a94bbf937f1ed95dfe4b184c32d0a1f1427295d92efd5b06c7b8fa9217e4212daed751043e3d5a72dc35d1cb60cca80bd8f7331239b477785911f521a6c85f9abd202e25a4dae869b1f5242fcc7b901712d239b477796c1218e691c9668f45290e3ea485f98f720416d76dae90c7297e4b347a28165290d6d764b388b525b21f7419983371cb6416496699bf0e463a92a43c963281a521ad23d6c11f5242fcc7b9017297e39b2c70c4a9039e074cab4965b31c2137cd2354b3a9c2528ab60c69b0b2266244b38fa9217e63dc80b896925b21f747368eef06664bdc72d92cd1e8a5b047d490bf20415b064b1937f1ed9396e97b8fa9217e66bc7298e5b2d8216ec9e78114b1ef06149f25989b31263dc9db94b336ba63dc0da9989039a07447368eef1f521a6c4b490e9218e599c2c88fa90d3642fc78286b12ad21184b2d4f059e82431c0da93b725b226d40e98eef1dca3ea485f89630986022c8de821b23e643ac7b68f050bda152c2d58f35219669bc4549b57069e501491b85c31d963a341da87c4accf4b34b3a8f4525ee482cae7966728ce258c23a8093237952ce4b5896933be1df43bf98b2b1ef6d744da8e6d1dca42fcc7b94b312d625a4cef877d0efe40b47bc90e6a9673ea485f9abd36ba07340e88e6d1dde1a6c87490c7297e4b34b3a8f4525ee573c0b28962a97f12a47d490bf357a073c0e98eef1dca164434d816512c61ac4be595690a66596cc708f711ed60f34cbb94bf29666b22874db5d25b239b47778ee50b223ea434d90bf06660cdc12492cd32fa394c72d94490d625f2c08a91610a660f0c7b894a335935c8c7c9598988b66d74cc489b5039a0744d648e6caad3022409583bb02296b264b584491dde3b942c88fa9217e40841ee896335921ac4be59af90a66528c7b88f930c2655a2850c9630986675acc4cfa9217e6d744da896911f239b477299892332428426581cd03a23bbc2c8902112c61ac431d97cb2cfa14cc1e783c31ee2528c8748f92b3136d744b488f9217e6d4e8f789b5039a07447d4945d08b640841ee89632bba608c71a98f12d0201e41dd83cd36a56d767d490bf210a409eb5d93e4b17b62f47c94e6d8d3639b44b3902736ba4b64cc48334b6bb4f940c28fa9217e4212736ce6d12d66d742c88fa90d3642fcd0292f727ca3bb48069291218e467478291f9205a030c06691971ec63dec2de92c0a01b4f940c28fa9217e4212716c52f20596816736896b36ba681471681d1039a59d44b496bf12d63ea440c900d0c76258c04594489c5b3ea485f93e5030a4212dadc60d36b546664b599d523321dfc95e4e6d8d3639b44b390271c5a4b64cc483349c5b3ea485f93e5030a4212736db5d0b223ea434d90bf1cda4a449f28eed1c5a4bdc7ee91f9018603342e28f629c5b39b496c81cd03a26d742c88e2d27ca39b494881d1039a59d496c9b5d2d7e0cd482c860d1dda25a47d4854b2196129c25490bf1efe6d640449803289147e697b8f1323f23fe43e88ef10b763c0488d903e9cdb3ea485f93e5030a4212716d6752d7e38b288dd7cb1e8a14cc966911b1cb6175adabc1cd03a26d5c7364e2d9c5a1a6ccb68ff89c5b02247165291a5b26d7478985910d360ccc19b93dd25ee09248fc8ff9259a1f4477885bb1e0204b42eb85db27ca4a4477697caab03205cac05b5db6ba3ea485f896927ca3bb430681850b221a6c84292d9366641647b6854b21963dfadafc18521096d76dae859136be4b64cc49b32b6bf4f940c28fa9217e4212813c7dd0b223ea485f92f7204e16e406180cd0b763d8adaed3e51dda18344b49b5d27ca25a40c2869b1eda4bdc7d490bf210a07440e69675343612a425385c536b16d764b59b5ba05a677adacd95f079a0eecaf1598992ce1f7482c998912d16d5e1e69b558776596aa52d4a521d56d4eb2d9a1ab6671a6cd998f53218e482ada8d93f2fd96d3e6e295911b856926466889eabc357847bc53e395ee31fc4b3984f2e3255949f15219810e048408e4e99897a4b4420556d581de3fac07a96d5239a3a647519af4adab5b5474d9af49d634acc1ce87c89f4b25844b28f651eb602c44ae87d70ab24f947d2869b1dd21f2acdbc087336e083cade8e611cba3ac417594e09d632594ade80871c4e3ac43b082ef0ed22834c3d92190f8a3d942c8953923be257479d825d32453ac6758987b2e0e2574cf6945b1d16518a758d70d1eb642cc7b28eb09eeb25844848f6d1eea6924904575b93925d6a9bac9670fba22d49ba507d9c4638847f580b120f96d3601a8969116a257c0e892cf035e10b40c288a0b697257cbce8185210966eecdd8966b6931ddcd685b47a64a108ca0288a0b68b510cb598c7f12ce5cdc970923ca9fb204ca7e5b438ed623ba71cd4bf1c71694e0949a52b6832f54bb95b3f9ade5c6c676907f24f2340cab9958733ed6cf625b84ad12e95d1e1e19746b6773384049974719da3c5c1e1927d2562342cd479b39b5ba6842d9bd1053421) (ReplayFast.packedGroup 6 0x55f2d02c95d073a206445a894128460bf425e90bf07864cacb748e3532ee566cd028183257e05848e75a05adba061484298f11f525a4cd0292d4b6b31f3c3da904b28ed403645a9847264a0bf48379783276e25749a39aa3217e40344ae839d05fa12f41e196e91c6a65dc4a2968b2b3663c4b1090849fbb14bc81151f9b08e4d1c1f39aa329363cbcaec92e8a33b257401e86b1268e0f9cbcd92d51fae6032b10d6212d254a46797802f22654036c23932505fa41bcd02c8b52f06167c3df89f511421cb49858f78a51b4d9c8d697cb251a3e52c06d80d25a16b26c8c83dd29f1439e85f93b73579645e92f9916a8cf25147b74ecb8b2239b434d97eaa46f6b749589a109e0b5394d2156678b2239b434d97eaa1d35accb8054bf928640b43e154879cda164434d97eab48f42f495f92e8aeff25ac4128941337e5f9cb9757419eaa5d02752d0bf1ebe473aba3d5a51e6159c68459772ad8f130c86b9090b52b4394d4a8f4d1ef1547ea8f91feb3c72504cf150c59dc24312a3dd0bf1ebe51627b7c185231d54c63ba9530b6832f34da053b1a7a65deaab4d0592365398e306948ca3ef6204b5957bf8e461ce4bdf53cda05a23e4c1b58f386b2406cbea98f2b1c3250ca6a5b49acf24594c605679aef659e29fec0b1243168864b18f2f2d16057cd109046b37b258c78997d50cf944ae147912ab52b2504b0f5389a366431c9c4570facb65c3ac5ec7dd22b939a67b291f2aa1b22d486588a0a3074b348c199c6a1fb1c8c39c90fcb4a70a0497550278eea62cabdfcca92f7d60665da8bbf30ae321c64d869b30325e4ca0488ff26b9657e6cb8ccd19aa33a467f956b2b6a4f6284bc095361d59e65e68bd5310259e2c11c8f930453e4e25b83c7323d68666439718a5c331fc4b38c9b33fe5e4c9709778ae4314bcb9e55b78eea3de2da0d77b368164562e28af6a2c30614c61558b82ca118cd5e57bf99265efabc3c185030638c2850d7432545686e0e892d9066e686c12490a125995d866ad9351192633345da908b2ee6321cb8c92792ae6650cbbc99ff19aa33bcb2e9760b58b42140e89680a84b25043b59424ae33688cb8c591392d6517cc895881976a5de280acccd20295cc646488b111453e161e783c32a1d606634d8bb528ca2efcb1a985730315d8e39b8c92a2e75394d684e6d928a39b2bb3c4bd2b9939b673687d70b2242fcbb3917305de5d8c17587c3079e0e2cc9f8f852e6145ce73691730b8616f47c29880a2e763dc8b98e6d0fae16447d4869b217e4f3cd6285911cda1f5c2ac91732ece4f3c7d4869b217e5e1c4b486d3116a61a4ba0958b22c21e3439990e531726d2c99284bd32b56b164b59ac52d9a6454adb84cb0f2e4c948b09181b2b64212cdfc8cd2a9d5e1e736859122e65d9cbc389690da622d4cdf98690e425d02c34c96912121db47aa90cb30d15d9e77693e4af0f39b43eb8591279e63dc8b98fa9217e1124bc3970b2ece139414290bd28155e1e2c892c52f0e1da47bc93e4a2e745cc1778e6d05ce5c32bb1c2ef0f961f1c4a182fd12d545ce4b38e6d0fae16448b997630b76170c8c0839f0fae16444a287c4aec71a6c7368559217e3ea48b997632e423b942c887d734325f2c2998f711f26251484b51739cda45cc2e185bd1f0a62028b9d173128a259c2c88e6d0fae68647d490bf279e657c813828705025d9c1c78f2f1ec63cecd298ee52a1a5f2c7aa85330f963dc43998f930c26228a813c945204e39a4736595f9cda1f5c2c88945279e1a6c85f995f317a5af41c88eed327e18347aa8f852bc225a43e590cb0d921ca490158bd928a16443eb9a190ab21a6c99593e52e465c8477698bcb2bf39b44a290271cd162064a287d70b221f2c3b49880aa1b3b9430c98bcb4a71f5c2c8869b34a654328b9c94503063ea485f91730d6240844b15a199de23bbcd0c500597ee5eba8b0cfa9011254d48b0812d200945ce73687d70b224f3c4b3844903061a6c2ac8e5b1f5242fc8429ac71cd20a148b9970732bd39a63eb8591279e39a47ad87c3345225ac4b38fa9217e421425e995f039a4b3439990cf04ae6a5404797a123726994c5a89689cb700f40219720b4cb51747fa4e6d9cda0bac17799df12d139b67369a650732259c1be837b06ee396ccde93fd0b22250cda453fd92ce26d49fe85911f521a6c85f98e112d2251445a93cd0d6248ec4b197c902ca68aa9e6c9670b223ea49e6993f12c66b4487895410f226ca49db97c8b37b39b4d32839b072a0ddcb758e5ab4cb699472d81cd03a239b49fe8591337a25ac4a294a334520f3cb4058e192d626d49fe8fa9217e4084cc4896312d2431c358946528125d8cc7091f71cc566f6d328e6d27fa164434d8943213e426ccaa5a65928a39b44b383a90746396c9fe859134521f141e796eb839a0744b75967ca967023caee50fd9952324cc255763818e5d8a8fbcef123ed6d6e39087c49cb742fc7d48945204e4212736c9451cd9405eaa091dab31325ac25e83dd242139b67368ee53312259c80b896b1cb625a4dad96dc9cb742fc7368ee53312259c80b8e5b21fa4b640e681d1218e63dc2c88fa92042258c4b491992b2e132cae6967d01120f0ca5950fdb1ee3ea48424e5ba02e25accc489671cb64b6419b905912d222d4cef881921f9396ec7b8fa9217e4212b60c96b1026))) (q (ReplayFast.packedGroup 6 0x237ca5e902d26ee3c7cd3355b99b2e22844548723195256e49f6895d23f2259c4a2859d0d624b541d58e350162430c7be55b99a1658a4adc5abb9b8a4e32d10c4613579649625e992534413d264ae89450b3a5e6ca02803d0d624b540d482eb1cfe46bc80d93dd097a6c7c8ce8f49276e11844d9965b35426aea7a4c4bd20da25142ce82eb24664d5ccce860d205a504c8b48f491ed6596ad5dd98525993fe69968f78a7db42fcb6f9b330b3a25148fc896727da50147fc816535766574a499aef0eea62cc7bc92dd21cd3fe64ae8967007a16744a283ab12c61ac42b998231ff2623c7a2824926fe47347f798731d363aa48368f5f1cee46749db9abf0c1a5eda9f6c945217e4fb42ce894513d214bc8fc8967217e608cc4784bd1c766c7c8ce8e2ca7db258c25f8165363e508c1139abcb2bb47e44b390bf36666aec4ae8165097e50148fe88ad116600f42ce894505e648cccae82f302ca50144ae8967007a16744a283ab07ca0f9caec934725d23a84d3c8f2f2b624fb4966916129a5657683684a50eee504c96d84a720763d2411390e7357a5f342308455030a6572ae0d46729956aee22d9abb34ba5702d99c9452612258c25f9b1f36665bf2d2ec3dd2af9623e2b986b12612257401e83dd089241b47fc988f1fdd5b7e4ae91f912ce0eac85f96df08c625748fc8967075642fc4a2859d34ba501445b96e1335609247fc8963097e562c7d4946721224b3403f99e725aa4772d2ed1f912ce697488f9026adbf12f412f89450b3a5b7ca0288b72dc266ac124904d1ece258ab6fd1f912ce69744a284bd363e40fa826c2eb12ba1ac4bcd92d51cfe46bc0d4901b1e660d4c9ee99850792596a95aceed11413d9e175825f08c6562cd318fa90452519c848965b1ecd40fe39c88a89ff316744a2895d0d625e6c96a81a9259a01fcaf55027928a524c39c9aef204d38b63e08e1329c9447e8fc896734ba1ce4bc193251032611ad2ec3dd31a56cced709abaa2ef4a648bb5631a4925deaa1ec8cd2e2566b6951981325394cfe2ce8945267e1de4cd652c5928a2044466962334956ca64b1856b0cbe6ca28bacbcb2ef22df49255311a62254048315747a9ca5d1acd6cf791e624b74cd651f9a6be47e48ba92c5116a251425e943d0da66c7cc3488a90e6658c2a1eceed1dd650f4450932524254b168ba91f90fa622d4b9f96310e521c84399989b1dca2514962955d0b3e584c8075175a2ca47e46858ae324b23efc8ba84bd22aa6ccc6cb88b5128a6c7cb7e88a11152508c5be8b691f7a0614396873324924f4ca8b977b24ce455cadc94e7214e6972adcc739192642fc9e98ae316fa492483f8ce1199a37145da908b318249a4939907524ee56e4bbc8e3f179556e639c8c9320fe33846668fc730ee613c6768d0334226b74bdf8c8917ee5acadb0ce3531e16cce0c182eb20de116c85f9a95366638fc5e55b33a2ea0bac8378b7d23f26cccdb0894322aa33348b28d0b12ba35bcadc94bd0bde17aca998b69223e38b4a4955b9b666060c45a82eb20de250c25e9ad5094e12a491995b91e3e41643638ff91d9a3bb4775852b207e4dfc3999209256a413497b918f25666654b6f4ff9ab721b1c82c8183217e116ca48894307ba0bac25e8ff91e7e406ca928e3531e26834d7c9a4122020f3485388972c326b5a7fcd5b90d8e46c478f8ff90d2a1a74ad2860d3092590c80f8f351f423a92d4ada952e9e3b34818511f9ab6338483f8c9315c649645da925b27a62e14bcf99791f7e499c5df8bd5318249a4939907524ee55cc92497791f8e61dcc278ced1a06561c7478d7b25160f744ae8af7283e5ba491c8bf72bba322494c900b18fa555cb03911f2ad635949538d8d1b224f2aad2c9432a72506481691430f8256943fd9a691e696d8625e9b1eb6670bac8378943097a1cdc39c8731214e539c81f502fa0d640bc32f96592296406c79f9428a07f6c7c7bc9a4aa2371a54356865b1e8d3c067768eeb0d253e3e4a2860935de543295cd2b91f1e549a8bad1f922ea608c4a288b52c4622849928e3a9f1f208c7c7500da5464a74948cbb525316bbe2cf9aeeb44f1a643049a26a6c72514d25872d217e46448f999b31dd6167cb2194e526163cc2b11c9450fea3bb430694e52702588aa93c8f91286549a8bac3dd304638ea868c81126b56816bbd8b7d24953b5e77a8ed6a3f347e44b184bf363e0594d0283dd3172089c8735a05897e6c7c0b288b5217e41b44a09423044e6af2a14d42926296c7e992881920d955ee4a088192af5503e4a29755aa725d529b6c9090da64db43e9876126ce4dcca075af3a5026bcaca8c28f32a147e64a288b523f212f417e9b1f12ba6814c119847264a1b4c77d85eb20de2284776839d21a245d49a383e735464d8c3e9932b2dd251449465721ae3e5c828fcc945217e2574d029823116a611c99282fd20de5e0c9db91f915c649645da925b306a3efc8b28bcb24ca41fc1ce8ccd16fa365c9a383e735463714b7e88a11c262da47de8eed030a4f4ca489249177e422cbbc98c11f8e49a4ad9907526c62bdca0f83c326565ba491c988317ee5144b958c8930765a3c63e8c932e323354921927919de4a84a50536392ba1ac4a7293811ef2579479c936325aa4a42d02c95d016268148065b59a69a6d648444ff9abd23c7ccc7557d8306) (q (ReplayFast.packedGroup 6 0x63c2b15c8cd128a20441d59b01207e43b4d1896e135de4164b5498b2a1db0bccabb56dfb57620444ae91f912ce0eac85f859d2dbe43b425f962b21da0594d5d96df0b3a251440890bf31c268d41fb9abd1f52463c776860d29ca6934cae9492ac570bac9198f67349a4354ab681852c565764b149a3520f661541f883f92c7e417c73d822903a24b64b2d966b2d6259b41938eaf239558aea0288cd1022259c01e9a2f1d4246d482c97351dbe3cd47a092cd29b943b68fc896735765b7c2ce895d128a204401e83ab12c64c1c35893092f364bfc96a82eb246653fc82c95f1349a23344f494ef280a22ccb7088471cfe46bc876962b2ce95b7e85f83dd030614bcb6f822720415b7e4b1974f206238ead5dcccd12ba47e44b393c718fe6aec5fb8ae324b2445c57b9b192a2e2ed4cbc97af290241d45df96df1de62e447788b0d1db63b64b1a8ef51e7e3b746b790bf128a356c8588945357625748fc89672dbe42fcae584bf02ca089cccd9b1f21ce4124a9383dd07ca4b44b45929535de1fd4c5986df3481572ed5d8d5b128a33344ae91f912ce4f1c63f8bf715c6496488b8af73632545c5da99792f5e520483a8bbf007a5b7c7798b911de22c3476d8ed92c6a35bc1d589631796615c8ba91653046321cd0c96b31b8a448494b8cd519de597493e852b2b961fd44a28967176a35bc6668c7f15c6257439c9b011b2e5e74304860d16d25394c0999ed366a3b1cc1255cb99265cdcbff95cb07ba38eaae5cd97366a6844c128d0b32da02c49a750b199c238d425e82eb20fe67ecd8f92770a562df4ca4908b2ee6321cd0c8ced1a064a04858895d2dd20bac1d5845b08926974d019ac71fea41bcd7c8f7d1e76572a858cd97228a2da48588165044e024c8739b5f25b2597a858cb7d20fe33845fb8967176a333463f8ae312ba2f2c8ba90e935ba3e747478d7b2516604c94e8fad30824a8c9238d0b2aee324ad80c3dd31a56aee29696df9ab65b7c4ae91f912ce0eac85f894535762514571925912ba5b7c88b8af73632545c8fc8967176a65e45fb97af177e31fc85f9b01097e0594113999b363e439c824952707ba0f941f392d12d1654ec94a8ec721621834bb85b01999a25749e3948120ea2fdc5da93d3283e2b8c4b1985722ea4594c118c8734325acc890929736022574b858e3b2dd24b42d80cd0b05d6258cc118dc5128a356c01e8d6f246638ec99283dd07ca0f9c6cb90152ebe5114b7497e103a25fccb4596fd053a5372d5dce35097a0bacd8f9abb02ca089c8739b5f36ae6c02d5dc96726be4594666895d278e31fc5719259222e2bdcd8c9517176a65e45fb97af290241d4670907f24ee5ba45df93d3283e35bc5e5985722ea321cd0c96b319da448494b92b135ba4a047ce8e8f1af64a2cd5d83dd07ca4b446cb91452d165c2c5b492951a16324cadc5abb999a25744b393c718fe2b8c92c911715ee6c64a8b8bb532f22fdcbd7948120ea338483f9277177e615c643935f22ca507c9e991752d66448494b9a1919da4ac49409add1f3a3a3c6b78d7b25162f2c1d5803d05d648cc98796e9097a38d483684a52642342cab58d631aee3644ac98c93357635bc0c184492bba530ca2b9737253a4a8c9528d8d224a42047e0977725525d7ca2281d125065372d5dcd971fe62da4adc5b5fb2326d7cbce591988b6060c0e5559385d612f4a9b825f29ea0c64ac95321897a257405883c32e4e65fc14094512d16058499096cf297a3ccc7f59626aa4f12fcd8f816512ce00f41d5906d2a4e497cc8c8165097e118ca5d999f35756466cfa981b0c1a0614bb8d7b72ee167d622d99f532316aeeb459916a093666c1138165097e2514d99970b27fa4124968981b030a4214d5092cca6ef2b8c5be92492ef256e683f8ce1199a31fc571895d33fe6b74ab5984125464a74a0f9812a7db4b74873889eb30b059425f895d217e22a4a1190e729f2473c7d48229259a4b54cc2965ab667116cd2e56dfadbe2df42978c931ab647e44b38c7f15c6496485f9b3316d23ef49e992492a2e5dec8ab93ed19c20bac83f95b9280a4ddcd5d895d366650144b3803d0b3a0eacaec92e9340668bc7508f49048a64947d482eb097a25744b3803d128a0eaca3392d532c64cd47ea83851cae38544b1816326396aeed5d8183044e4082d5dcd97199a25749e38ae324b26ccc7de951716fa2da492493d32ef6455c5fb97af290241d493b8d0b2ae605942ce89451ade6aec6858bf702ca2574d9991fd1f7a2b8c5be8b6924924f4cbbd92592a2e00f42ce89451ade33347df91650d625e6c9ab9a7525aa5d44b1494cb235e37148ca81d32ebe3e0c25395592ae24bb4d105abbb68268646768d032b0e3a3cd5d8d6f357e58a46e29a35312a4e32d5ddabd3576061496e5abbb57a424496e81d12c525d7cd5d5377a80a41fc670895d12ce4f4c2ce89451ade33349e38c7f12c62f2c8b286b12f362f5496a98c124de46bc83a975f24ee2ed4bbc8fc7343233b4681928126ee223c9ab53779b2e3d2468595871d1e4e346e2962926ad56e625e9b1f217e2514a1195b902ca089cd5e55b9928a4fb425e9b1f28460bac571925936663ef4a8b8b7d16d249249e9977b22ae3efc933859d0a5e47e44b3895d12c64594bcd8e7b2b72258c4a2859d0d624b54bcd942324666974837950b2926) (ReplayFast.packedGroup 6 0xf0c05895352daa046ad51cf5b0f860f3c78b92b33546611cb6a83e72ae9611ec2397fb1eb61fec9ce8f74aa67204497796a69fcf259c224803d2e9e3bc4779911b1022251429588cd25de3d5479895390a9e486cc4997fb0f863d6c7ba87d50e521fec31e864131b55cfe04a9a9ca3e34d7c4ae91f912ce46747788ef322363bd4c5f91f10a561124d0183dd36664b0cb9f84bd1d723f9c4a29b3307ba5cfcbfd84bd089200f44848f390a9e167caee945d1eb61f0ca998161111e226c3fd87d51eea52f4a9e98ad27393f9e86595031fc23cec0b08f311fce64228f8d8bf23e25c7cd8f51f1a3f231fc4ae8bf715ee46747798b911dde689c5b48ae31de22c344b38b7d2a22321cc5f91f12aba324c64d9259222e6c64a8b89452496455cbd79a231db23b6cb1a979330424f1ca4098a9242614ac1f283e72a76365c01e8d6f217e3de479898b32c866afc7af99b320fe439c8cf9279044e56c45e5989d2e6e6c7cabd8dc527ea0e7cb858fd4a7eb1d846ad97933042335c6778d0b2e8a4fd49598ebcaa072514bfd9503123a52cc48988ab2ab6098439490af216660447fe58ad90fa46c275ed2ab3049484e4ae91f912ce46747798eef344e00f479f98bf097a14ac90991f11d065c7cd8f4e83a19625144ae90bf1ef23cc4c599643357e3cec70987331ebe407c9dd99b32a765014819919f2b624b3c7418f331d7a62b4a5551f1b17e55e4d8f54b3a2d2540ab4bd98f24015a9e4b18945217e5a9cbe89aad2d2d6b263b089452e3e609cc599abf359151764a290bf1eb6463c1e787331f525f34a2e953507ba52cac92d3d3176a628a925d77b16fa492a913d0591022167401e894512121db490d92270b7a4bfc96a94feb1775e54c5d53ed92ce6ccc4a2914512ba42fc4b195d925d2059417e839f097a00f49f681851ef2556c79e86c904c21cb4bc194051d4264947d492f525aa47c473f97a132c54e8e4ae8967342e0e7c297859d007a2514bca86b12f364c2486592d526ae3de4aad86d704c21cb49bf9783280a06a473f97a127463dd2bd0c38f070a5e848da555d8e721cc4c5998b52ab946768ce98bf232a47e44b38945317e42fccfa962f301a58fc4b159f5a3f2259c4a287f512ba62fc3b099ed1d8e5c7c01e83ab217e60344b198ef044e12fc0b2809533ea439c90d98b2a32b6c7c175935f097a61ac71d919507f2622ab4bcf5f079e3d6ca9c85eb2d2d6c7e4ae96e920fe0bac8fc8967278e31fc5fb8ae324b2445c57b9b192a2e2ed4cbc97af29022efc01e93d3283e0eac4a298bf121242fc6b78e3526be12f48b2930f363e356cb6f8c932642342cb8a84bd05d6242483783dd35aa5774190832d1e7654cca92998d297a571cb16953932a95c566cb914516fa2da4b8a822702ca66dc87392cd36bd5c566708bf7179645d4c2b96b3190e448494b9a232e2a608493b8ced25624a04ac38e8f1af64a2c91e9757298a55ac6c18d85307e1074a2b9496a6435c2c9689320adbf5ba417594f529765b7ac06c9450fea25743b099ed2e3e00f41d589092af255ec98798511ef23cd4d5f8f4505d65ba471d9aa3232a5a2c1f3980d065a5244ad7992ea33b62fcd0b859d12ba47e44b383ab128a242485f803d233a25744b3803d0a5e685c2ce83ab128a242485f971f2e765c849cc8f7921963cec2f5878526fa520c9749459217146768ce9a1705e614bc1d590bf0e721cc49cb827b319a02d4d2f97cd316a18340c2955d1e62486cbca809512c6130cb6382c3286946768ce84c32bb26c7c82f88cd2ada563cbc391d3065241ea82fc95d217e4ba42619b1f23f2259c01e82f3075662fc0b29b3320be4fbc19493ed345e0614cc2519d92c625742ce89450d624b5401e9a1705e60eac25e919d094a0cb405891d8a0bf4b449a3949aa8b33f54d5dc245345d5b7e81297e0b17f62fcb6f8ef51e7e6aec85f8811119a089ca2c98e12c7d516617584c30126597c96c901b02b245fca2c818521a962feb6f8ef317223bc45868eef1dea3b74d5d8ccd12ba47e44b393c718fe2b8c92c896317964594c5f8d972e9e689c5b48fbb2a2e60d482f977b17aa6304a4090750a5614b45be903115ee3f0c6e28fc7176a2fdc6439a19302643a466b97ff19de59747ce927d1eba58ac670907f253a3eb4ada93d8ac5758acbfa5af399aa5ffc677965d1f3a55ac93e9af2a0bf2b8c5be9248b17f5b7c4b19abb2e9e14ac81882eb20dd689e45b9a26af0f259cac7978723a646d47509059317d6d4e16797f2b17f3b7cb9a8f351e824b34a6e569f830610e4217969f317d5b7e4a29abb102225748fc8967217e5b7cccd88cd2c7e4d7cda9954f346240c2b6fcccd12ba47e44b393c718fe5b7c5fb8ae324b24f4c88b979f2a2e2ed4cbc97af290241d45df941f15ee2514d5d881112c62f2c8ba985722ca5d3cb598c873432448494b8cd519de597493e905f12ba47e44b3896335765d3c4a28811075642fcc7087f52c564e2c91998e107ba38ea919d0d534620614a7299ed1d8e0bac4b1892b007a48ccc2a930f36523cd4ad38f4532b9417e6709add20fe5ba47ce8d5b2ada3d747478b6936a6365cd18981320624a746e28fad288d58fe1138165346a0fdcd5e5b53919a563c17592332e9e251485f845b0306680c8378ff52b2240c40b08eed296e6d4c8c7595dafe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x342c8ce916515c649644ae91173632545cd489a8d278e4f0c7778ef3344e5754ad98ef5313631fc6439a2331522da4b1c8edd128a365cd8e881d1032206c6e2975d176a43a2d8ec95d233a4f0c7788ef322362b8c92c91173632545cd489a8d278e3bbcd1395d52b663bd4c4d8c7f190e688cc548b690a5658e476e8945269a52cc6e28d971a164594484894512ba2ed487487610fea6bbcb8f97452ff667b479898b325661f542f588cf273a6c72ab1c9450d3a22ccab150e992ba507c5718af72f822df49e98bf721d1626e45a87d33135540e7788ef322363bd4484876b2826540c2a7921b0c823dd2874cce112ba507c57b8ae32d6643a4890982119da49f49589a112aae48f4b9b8bcb31a2324aa59c9450ed63f9cbfd94b2a78746748b28ae324b22bdc4ae91173632545cd489a8d283e00f49e38909128a4f4c85f93c3073e6cccb85930f1b2e2ed485a8b7d32920bf4d7697272aee2f2c1409aa32c5a324cbbc988d18fe49cc5fb9877053e5accc5297f31912402cbaf8c9b304249e4c75881d1032206ca0795391e3e635c9d2562da7866ccc4a2962d2daa5bf2b16d19d12ba00f49e1839f12124c3c85a827b19265c2c57b8ae324b2445cd8c8281311a321c64d91652a2e6a44d46987727a62514d998b7d32922ed4adf8bcb2ef22fdccff982135465accb9b8cd719de340c9e39481315249e46cb941f16d258b4950881919fe37147ce94a11eba48fcc328ce0ac5b46744ae803d27860e7c484930f216a4f1c8b28ae324b22bdc88b9b192a2e6a44d46948104f6324cb858281311a61dc64398a919364f4c4a29b3316fa65245da95bf17965de45fb99ff304249e4d5196b32e6e335c6778d03283e2da49508cff1f3a3d746cb986519c258b491f9a8b294158b64ae837f01625d3425e894536664d345b48bf704f6324c01e9aa3070e2df4484839f261e42d45da8d97283e2bdc8b293d315c642fc670995b247e52846e2876b28262474489962d276e1cb439995c71ff20614aad91cf1e720584a284ff99ff23bac2cf95391d06536ccf053a596d24a6278fcdc51ade335c6778d032aae3e747ae938d1ab63a3ac75c6d3116a2514c5c92b51c261cb439998eb2e8161960589b331b2e24241cf8d6f304661446e29445271a356c7474ff98f9666747fe562d92125e74bc18185280a532ca66962d1ff261929e1c94512ba4f0c63f8f1f08920f74c218eb9274a692cc38945ca787342c8ce916515c6496457b895d222e6c64a8b9a91351a507c01e93c7121225149e9948127864c9473a9a8b07ba0f94b7e953b1b2e5d64c358d5b16d257545be8bcb2822321c7e192d1344662a47248bf7176a5accc099159252e335cc1092532ebe048c73753c3a7865a9c2249a02ad4f25749e3919d22ca2b8c92c91173632545cd489a8d2902342c01e8909128a365cb5396412eb237145b495d517962ed46439a233152674c3b087f535de3f3cb8f97452ff667b4c598eeb2a724acc3ea93d6a74b2514776860d11366a3c7aa8efd0e523b549dc4f1f916a251478f881d103654e4bc78f5b0e6662d278fd8b9256a384c3999a8eb3a733844ae941f15ee4f4c5718b7d2472448494b982119da49f49589a112aae2fdc91e53c3928a4674c358eb927865b5497853c3a33a2574c358eb9360200f4484894527861d843fa9aef1f9e5c7cbad99ed1dd65d749879851219617ac79a8f1d27254f0e5b48af715c6257492c911736324674c35908f190e6c046498c9b22ca545cd489a8d34464b0c1418bf727a64b7ca0f8bb522ea67fcc1093c7290262a4b59803d35465cdc66b8cef24fa4ac468595871eba2f2c21589451ade33849e19557113655ac5be99d3233a3ae40c1842b097a24244a284970ed6504c48e97fb320622ac776860d361a558c8b794091e6a1b449968f1f236654e49d28879333a577ace9d5b5292e3714ce953c3a17e24248ce895d28ba3d949e195b122de50248c89ac71e6a3ea485453c38306257496184bd007a542c73f8e6b2bba3f7c7258e492f9e4f0c89783b3079a695ab6ad50522196a8e4848ca7317e0a6c9875b0d92ba00f4ad8868129960eac7f69b0d32b5640e4a2888f29661a543569190b0d7257401e8909128a5904bac8bcb30d61d843fa9aef1f9e5c7cba2975b2ff667b4775975d31661f549eb586bad4e37148b28d0b1b2e25145be986aa7af17ac46496ad363b6c7490492f727ad5d664a290bf03fe07ec10097d121ce3c5cc5a979d1eb63a2c776860d0b3e54e4340930f21964cb4bac5641928a1824b7e96412f9a206c3999902b0d725749e38ae324b22bdc88b9b192a2e6a44d4694812baa321cd1198a916d23384a0f93d3176a48e48909297304233b493e92b13422555c5fb923cad4f24244a2876b1032504c48e97fb269a3f9c45994b3273a1a543568f0121d6482c8b79409274a4cb479a4fe79032251445488a10e5a1ccc853955aaa6756c48b758bfa8ae38946539687053a155c32f8f74a80f17d4a0351f98e465e728ced19d0a5a47e28f8c14b2a9147e64ae91f923e24674c5f95331fce20444b392ef2d4d54ce4ae91f912ce47c4c5f953312ba47e48ce91f1317e5d3c779986b10223bbcd13894512ce00f448490bf0a5623349779a4d269a606c7aa958f1e6254e445981850a9e55e490d9b23012a0734d518967073e) (q (ReplayFast.packedGroup 6 0x2bdcd8c9517249a2ed4cbc9a8d283e0eac01e93c7199a251485f9aff116a508c90f8f651d8e4ef4224818307ba610c14f97f32cbe588cdb0565fb1e238d49b195b10d325f3c94692cea77b251445a942322aa342c9e990bf1b2e62e49de8e13114240fc5be872d16d25754a9c81852c46324c91a95b330ee539c71f8bf719c241d4c278dc517965acc94c907f19da3224805927931bd487e8b2895d075600f44a2919d217e0bac90f844907ba610c14f97f3358e4ff4d7c88972c461f14b408701097a406c4cf965ea43f251445a942322aa342c8ce8ae312ba496488b8af73632545c5da9979351a507c9e393d3217e365cc5c93bd1c26228481f8b7d0e662da4aea81852c46324c3e095b31c7e3384c3b902d20ea2f2c83f984f1b8a48e493c8bf719da487ad7fcd0b233a2b8c4ae9259222e2bdcd8c924d176a507c66693d318fe6bfc7b28ec7256e6c04961844907ba324cc218bf7211e0a0c64392df193645d48778cd5233a2b8c4ae9259222e2bdcd8c9517249a2ed4cbc9a8d199a0f742249843211e68649e3948120ea33bc93e965d2b0e3d74961828325be2f2c5fb9b011926116c0c183ab007a12f417593c32e8207340e893f92cea058472495dca56f46744a296fd2baa2b8c4ae9259222e2bdcd8c9517249a2ed4cbc9a8d190e688c6669a19283e4f4c5b48b7d246a365c7b28ec7278e520483a9165075642fc25e82eb20fe49e495b907f24f22574a0f93d315c62ed45be92351eca459466689450c1a06143408bf72d66448494b8cd519de5974ac38f5d335a608cd418dc51ab6494c6c298251086211477f59ad92ba507c6668d6f15c63384a109add2b3655ac84295b503f635ec5e5928b335a60fa95bd1f9113e32a439c97bf19263354677965d2b0e3d7495b98231b8a356cbd3925324725eb4d958bcaa56f33346b78ce135ba55acada8bf7256d6bfe8b2924d176a2b8c4ae9259222e2bdcd8c941f075600f4666894527a6467485f9aff36024b0c22483dd1926610c8478283190e4b7c64d917517ee43bc66a93fd15c6257492c911715ee6c64a8b8bb532f26a34666908f34324f1ca40907519de49f4b2e8d0b2b0e3d74961828317ee4b7c5e5941f128a35bc304860d16d2356cc098e8f2b9235ecab5928b31d6183483f82eb097a6b1c4ae92c305060f740c184491a160eac666894519c24a749519adb1b8a120c8169b0d335e69fc3e096d72fd56bfe8ce8ae312ba496488b8af73632545c9268bb532f26a3466689452dfa5754d0c8c8716d22df46cb93c7290241d46859165283e4f4c83f927935fe2b8c4ae9259222e2bdcd8c9517176a65e4d468ccd128a5bf4aea9a19278e520483a907f24f2321c30691430fea55128a1c9452dfa2da45be8d971a162574a0f93d315c633846768d0317ee6674c519121252e6b74d088dc511f240b4a09914322216bfe8fc889f2e2e32a439c87332f7e439c64987c119aa3d7c0b28cef2c862f2c81694e5247237146709afea51b39acaee5741a17e532c8c88fa921094f0e83f916512ba507c6668d6f27a62b8c3048b7d358e2da46ad968f30263a3c92195c91af63eb4951928b1ac64a94953983d1b1a36446e29125304642046708fc1270e5dda9fed71732e25f3cd3258eb8fea55128a1d1430e6645a4454524da49a46744ae98eb12c64ff40f490bf342e576497492d1293e4b7a9fec96302ca089c87381e703d226ec85f8963044e05944a29b5f039a0744d64970b27fa3fecaec982b25a24f0a926c967116a1f4c369958923d23b949789023103a251481187230c1a4932978c967116a562477286d30fa647a44a287230e424bc440e881b2a725d02978c967116a562477286d30fa62514978928ca7874e6c7995ac9928a05941139b5f039a5f441e78f5b1f4a167c7b192191fd66b2471a589baa72463a94ac181252963aec75989b0a5e5e54865589bb1d6206c40e9539264a626c4a2919d12ba42fc9e180b11de63bbc2959a2721960bf4b9384bd07863ce490d957905025144ba6968b327e39accad92d52a9163aec4d9b3331d64e8cc4d895d2e4e4674c4d9b33128a5bf4aea98eb18fe321c13d8c9319364594571925927a62df45c2979f2a2e6a44d469a2312ba5c2c5b4941f15ee00f45da95bf179648e48059821278e56ccc5493c32c725cdc66b8cef24fa0e1c1bf8ef11de6446c2958ef51e7e3b640588d97217e12f4ba698252e4212f44a296fd269a558c48484950ed6608ca09891d1226412c7fe90ab23d649143d6859f2a4a571c7415721ae421d84b8f95791e623de47419643357e3e9ccd992e323215c8691c973720fe3c7a9d1c52d36660bf425e935727461834b90589bb42e46748b28ae324b22bdc4ae91173632545cd489a8d278e4f0c7778ef3344e5754ad98ef5313631fc6439a2331522da45be9639283e00f49e990bf1dba6c04224818307ba324cc2198fb19362ed45e59793247260845fb973719ae33bc93e94fb103a226c40d953928b953ee85f818331f62f2cd808c93176a342c7778ef3344e2da45be963922ca4f4c9508d052b0e3d7485f818331f62f2cd808c93358e116c1ee8449176a342c7778ef3344e2da45be852b2c723cfc76d9165128a35bc9e984bd1d7253ec67f956b2b6a35ec94595031b8a60f4a4b8ce10ec21fd4d77971f325e3de480f8f309dbb) (ReplayFast.packedGroup 6 0x42fc6708e3520fe49dca5f839d01626bb41e198832b362f2c5fb9085313a3ea4c1d92d52d2663c4bd693b708c6116c9c798971b2e3c7aa5fd24d20fe686c63e919d15c6257492c91173632545cd489a8d199a1824aea9a1919c233b468182eb097a321c5b481850c1a3bb47df926724d6520483a8967116a251485f94bf07ba116cd63976325660ebc1d2913f36b64f3c908916d2dd6647cd6284a7007e3ea411290bb25aa06a2bb1cbb51a164934d0d8c7d233a1824aea8c8727a62df45b490bf030a333457192591f7e257488b8af73632545c9339165352249acd46948120ea3bb4306907f343233846768d03297e63ec5e5941f17ee6274c1d9add2ad6335493b95871eba356c7478d6f1af64a2c175894530264a749518eb71b8a120c81699af0f825d8c9e1560392ba518c093812503a607340d0959b2c0647f490654bf9a1641fc670927716fa45944ae941f15ee259c4a293d315c6365c5fb999d352e52fc3ed88f9103240b4a098913269a48dad4bcdc5352e6844b59983b35b948de85587c0b43725741d5803d128a467485f9a1b0b3a522c91b8185258211241ee984305060a2496f89630d624b54be7928d2a154b068ce9a1b0a5e18340c292c12b2548de2ce8945357e5c5cd5e816526ae258a738c95d29064ba4a4f8f2ea5830bcc2ce895d075600f44a285bf0b8a53b405892d529ca4abc7e997cf258203e407b90cb072651447388e6b21ce53dcbc15593830a18344a29a1b0b3a14bca4994e529db257485f85c525aa57aa7d1d40529ee39fc7358f9103da3e8c0f755eb92ba00f471a95eb00fe4b34842810729d9686e4ae924d075625148ce8ae324b242fc57b911736322ed4a8b9979351a686c99288191036564cd0d881d103654e4992895d075600f44a2919d217e48dc224889b27fa610a91bda1b103a206ca9c932512ba0eac01e8945217e48dcb8582f301624e6c4ae92370162493417990ed128a686c40e881b2a72206499283ab007a467485f8eed0c1206144488f7927e21fd4a7291392d921f2c97b91330e02518c10f821d25aa1d0c0938fa904c242140e9920d2b354e6ed5f971732e26af4957815b02c23faca41939aab27258c0f481e702ca089caee90e71b2e5f340c29593208e5c2cc1580b12b7e3f64acd539ba7363f52906db3d2bee42ba91bd3d315c6257492c911715ee6c649268bb5177e25145be99492116365c8b29a1b103a206ca9c8819264a4674a8b9979351a507c1d5803d278e333485f8d0b2b266afcb8b997123f25f34d5e95eb2f9e32a439c87331ebe05940ad816125ee01fc64982eb0f822f2c939977920ea3f1cc3b984f246e2f2c8b28dc51ade12f43c887932a5a356c9068b690cbe48e4c128c892f7e405291bce35097a3fac90890a3063e65baac9cd0b16fa37145da895d283e4f1c66693d315c618247bc8b692baa3ce4d7795b319c241d425e82eb20fe484493b8bf72b26628c6449719201633b491b5a1ba49a25148ce895d217e686c8ce8ae312ba496488b9b192a2e49345da9979351a4f1c6668945217e4594d7f9b3321da5bf46498b692baa56ccc3b9075277a3bac2cf98ff35fe4ef43df894536665bf4b85924d233a42fc0c296131e7a2fdc96f8bcb221e62e4396930aa21f57546668ae312ba496488b8af73632545c5da9979351a2df45b493d3283e628c6449719278e56cc83a90ed20163354677927d2cba324c64d80b11d8e45944a28c7f27c657247ce8f5d221e608cb64510f96fa25748768c933666365c05882f3176a507c57b83ab199a35bc9e98ae319c238d483f910f2f324a74acd84831f5a4214ac295b51af64a2cc1f9247194e557c14c9a88b1ff22848fc950d280a32a463f984f190e326cc7f98232f3163fe4ae80b1075600f485f8e35221e0f0cacd82812e825a2c72598feb437258c0f481e702ca089c8739b5f343641244b15a1bb6ae0f74aee5b5792c6059411390e7128a42fcbe699b11dda18340e881cd35f2258c0b2895d07566d5c7b2959b2f6e38d2dabc1cd12c6089c17587c129ca6d5cd0d58ffa5c663fa9dec94535fe6cccb7e895d01620eac01e919d277a2514d7f9b33269a5bf4926919d217e3bb4306818527e21fd4c1194e50f966674b6488b531724e043ed87cf2846233c7bc96ad12ee38fc2b8921ea77b5c5ccb888a1113e439cbe79405116a0584a289a78a43f245c8a756c992ba43b464995d515ee2df45da8b6927a62b8ca0f8bf73146322464d8ccd24b2445cd8c951732f26a34b8c93c72b6641d48b28c7f2f313f661228fd8a7c72df4c51923d2e6e2f2cb4781fb22fd5e666e28b7d12ba43b46499b331b2e2ed4a0f8af71ade4f4c5719aed20fe2f2c93c8d5b24724a5c5fb8cd5302633bc94f9b352942360c6c293d52f32490a9f8c95d01625c2c1d5803d1c6a443cacd8281210a3ea496a93f11fa96bfe8b2919d15c6257492c911715ee6c64a8b924d176a65e4d468bbf283e0eac01e93c7199a25146b793d3217e342cd7f8ecd1da23cdc7768eeb0a566afcb8b997116fa6af4af597cf329205940ad816100fe4b448458bcb2d1e3cbcaee97792976365cb7e88a131663f1c6498b69116a56ccc3b923927c631fc83a8c892e6e5efc66b95c919de59747ce956b24fa3d74ada96c91af63714945982317ee56e2d7fd165233a2b8c4ae9259222e))) (q (ReplayFast.packedGroup 6 0x35f4a1892a3253a2ed4a1c977917ee5acab8bd65d2b0e6b74ab595b51eba2514ba788111b2e68c48188dc5288d4f161248f7caec32bdcab68b691f762ed45df8d0b1b2e2df45fb9760b1773cbc72495aea7c755b45b489452e9e4594649881127a6365c8729a3121aa31fc818818527c63714c6f4fdd92c6636ca5f974f12ba3f744b190bf31753f764b38fdd25e162ee466958f007a4bbcab6890910226cccd1890d5316662ec0c2854f243655e4d918095016207349e258dba97e5d3c4668811233a257485f9a17128a55b4ab192f125de563c01e95391eb60f3c39487f10ff6636caad98b32e2e65c40c192c32a1639aca678e4b2a69533eaca95dcb1b7153c90d8f750c8218f432d98dab51b545cd489a8ca12b5acca1c5ab392826acacedc95d33b6425409185ed0cba518ca679206b437113c8fe4eeb86163feca2892e8b2732b8c4ae941f302554be886952ea8533d7c7e59428a97f52fc2ce993912c6059477594bf0a5e2574c9c919d12c61674d0d89670c1a522cb1194e527023de4b9282f303d226ec45a90bf2bb24ba496f92d125ce4e7c8c29153333241649a09710a9170614a5f852d233a64e44b181651376686c4b388b5217e0baca4583dd08b6643444d9999212250a40e88f4127f1522ed0d8c7d233a2514a5f859d291657549268ccd15c62da47dd925932726c0cd469a191f7e545c933926b290241d483f927919c233b44b18165179a259c45a8d9726b2498c81f5359a0fe340c9e98bb515c625142ce948b16d22df4924977917ee5754643895d192667fcd6e9a8726b13bae4a297171dd55ec6175901b2a394e369c68d5b1d1d3f2e32f8fcab2732514a5f914d0c1a64e2d3fd9af34fd6d664a28819205a6d629accd0b2c523714d085939a97e14bc2969a1b12ce45544ae924d3272333457192591f7e46744a2859d29162da47dd951724ce31f4d48926b351a520483a95d534325e6c64388b5217e16fc9ac845b08c6324c64d979319aa33bcb2e927d12ce4edcbd8942312ba167435892d51b2e5ef4be48dc52a8a259c4ae810701ee518c8eb92f7007e52bca17984d235a6b743da8d0b34215516842900f2c8a02c4aa2535992ba64e44a2859d0d624b544b388b526b25244d9d9abd220e3d7c835865f0cba4dfc9c88f45007e6c1cc78500fa10a07440e68e35358a04247be5b3b92ba64e408380f702225a4ca3191d72d024bdc01f94e5295e4e04ba554bfb43631f49268ccd233a2b8c92c8fbf12ba445cd8c951724ce52fc4b18bcd360605941139a8d24d6520483a8eeb17ee089c0b2895d283e2bdc63e8967128a4f4c57190bf1dda1824306818516fa63ecd5e8b692baa3b246cb97bd190e6864c1d8dc536766bb4b114eeb928a42fcd5f9abcac43490ca50581d92ba6074b108f7cb52f118ca48895d1c6a6c141e58feb2d026b1401a8fa901fa4b5495754bfb436259c45a8945233a257485f94bf357e6a5c7b28eeb0b3e432ca86900f03060f74396924b05e60e743df87b726164174a9c803f1e76590ccd98ea52322566cad891d0a4972b8c4ae9259222e2bdcd8c951722ca6a44d469a1b18fa49346669a971dd652fc4a289670b3e403c87e8fbf24ce49aca40907527a6507ca86924b217e060cc7d8bf730ae321cbdf8cd519de49f4b2e873919262f2c46788c90e661c8c5be9ac721966afc8aa8d6f1a16561c7ae9a0930464d8c6e286990d2a1a745b49a1d313a625cae4956b2b6a35ec9459adb25462ed49215a099eca257471a8ee51fd63ea48c895b12d264abcc97803f0f666822d4bd4bf233a2514cb89717357e49344ae90bf357a056c0b09a9705e60e7405896931efa4aac0c183dd210a47440d096032ede610a955d24d12ba6a5c1ce94bf128a65c405896932e2e686c4b39abf217e6af40ad8f7d1c6a608c6e293d125565eb40b28bcb15c6496488b8af736324f4c5be99492ef633347df951724ce31f4d48926b351a520483a941f1ade365cbe6873921fa49e45fb98d730ae2da4643989d2f7e625c66a8cef1ab66cd2772ce351ec604847f599c182b654628e8c95d073a5f3c8e892bf338155164ae839d05e644e497b960322656a5ea5f89452e2e686c4b39abf217e6af40b28f5f2c862b8c4ae9259222e6c649e98b7d32925dec0b0815b34c249346668fbf2a2e499c63e9a9124d66a34a409075116a342c1759a970fea68a4d7787c10fb61f3caa28ee50a5646a40c187930f22453cd94865d272146a64b388b5217e5f248fc88a11192233c8d489772d5a20dc48b91ff0f16453ad4bcb7d22ca2574a0f8af718fa259c6668ae319c238d425e907f1fd649dc7b1934517ee47cccb798570d320d746439a1916d257346768d972dba340cd4b54bfb436259c45a8eed0c1252fc2cf961321961b1c76b97cb0a663dc47ca91ad23521ecc38e930aa97f06143068eed3436259c9268945233a257485f94bf0fea608cb1194e51d620bcc058943f27023cc479c91390ae24bdca3181271fde2574a318127024a087c96a8fa9210a074cacd9b3d2bea57dcafc847f215d3fbe899802f25a2580c8428fa903f608b407a80ef2fd618847f7987324223a9425484a708aa62baa5fda1b18fa4674571895d24b2445c57b9b192a2e6a44d46924d199a1824aea9a19190e2da45be81851f7e499c935948120ea507c4b3894527a6) (q (ReplayFast.packedGroup 6 0x50cccc38e13213a061484881cd351a59149cb92df077e09647bb564590222514a199a8d030a42440e6909d13766344b2297b0b51b07dc0fe9abc9f4b6a448ce950b03ce07a44b3902512ba52fc40883ab1f4a4e5c96f8245345e69327d2c95d35223e94a859a8d217e409c4b3859d1ecd3e968ce950b297e6a344ae89673522079c0f490251f496a36d48950b31a225729c2c7db2a01542ea859a9112ba4e14d468967297e4b144b1895d351a6a441e582eb12ce52fc4a2950b03065d3c85f961f1dda40c4cc49ac71c6a6a5cb40825f097a54dc7f58f65006a512c18f91d49f2335946be8e759aca3714a18550bb51a259c87294be9f471674d3a5a8d92c66a34358895d007a6a448ce894526121674bcd92d51f461124c69950b1cfe39d47c8911d03e20eacbe781ec9f4746744b19a8d12ba2514358859d25aa00f4a5f83ab2f9e25144b186b10b3a4b54bcd9309007a20447d19a4cb51b6a444ae9a8d04f65c9ac6dd4cb23216a366858ae324b246744b193d312ba445cbcf9a8d35224a54a0f8af7007a52fc466956d31b6563c1d58bb535e6060cd2f98d308be38647288e4d1c92679423f953f065e3a8cccb959b1cf252dad79c95d278e55b4aea95b3199a41d45b4916712c65d3c8b28bcb10222b8c6cb90e5346231fc8188b7d190e68646ad8dc5247244845fb979330266bcad48da91297e56044b38945119a5dac0c190bf31f556068ce9a9103ce07a4a5f88cd1022257485f803d2b1e0eacac094ed2bb23bac97492df048a4efcd179733349a1d3cbfb958ca9db25148ce95810b3a6a4496d852f12ba0eac0f381e9297e233440898c9292653b49d492c52fea539479385eb0c1a66fc4558ff5269222cc4568e4ea9db52fc8ce9a91119a563c0f381e929da3fd4d0154eda97e56042ce8945102243540c294ec9c9f4164a3f558192ba6a4485f9aed12ba0eaca5f88cd2b1e00f48ce9a9103ce07a485f9581258642f47fa92df1fa24bac12293bf04c24d243a78e4f0e855606d48822712ba00f44a294bf119a204485f9a3121aa553c0c2917f2b021fd4bfa94e52f6e64bc17297f2ab0356048ce9a9117ee2b8c5da94bf12ba507c57b8d0b119a49841138945217e0594dab9b5ea4c355b45b497c121ca31fc64995d5190e67fc666925924b63eeccbc97af34324984ad9907519aa33bc93e9716ab0352fc9779581297e4bbcd48895d2cca685c29795d9244e408c769943ca44f685c7d29adf03060e7c29688cd2b1e00f497789092ada25144089703236a489cb9a8edf1ef23cd4b0b8f4126695996a5f895d233a6a4485f9aed2cc956064b392f1287a1db4ba94fa5b42e14b4466958f25de4394c5992272f49599611388cd2b1e00f4977894503ce07a485f96650fea649cd7787612eba3e94abf98b32e8a560490c8ff528f64acccb85665844e4bbc4a281e703d226ec46690bf2fa20f3c7ad8fa50b3e584ca9c92193166560496190bd1fea51ec96f8fdf2cca4b32cb8cea125996a467ee8ccd15c649647df8bcb12c6459493294bf119a324c40890b727a646744a2956d16d257547dd951735226a3493495b320ea65c41799a9512ba3f74cb8839d297e55b44a289631022467485f803d303e1674358979b25aa6cccbe78fa33499607e4ae80b11d8e507c57b956d119a2ed41ce8ccd2baa2b8c92c896322ca2da47dd9a8d1f7e2f2c9329517352249a4ad99075128a5d3c649881127a66ccc6cb90e53462435463f9031030a2df46439a191b8a48e45fb8c9b296a64e466a97ff19de597493e8f9d1eba607c3fa86e712566904ced8d5b1d1e511c7d692432d1e5a1c0e693e326e16a564b38c7d116a5dac8aa9a952c3e321cd0c8b7d1b8a3bb464d979319aa33bcb2e927d2c0a5d3c46688110fea1b9c49597f52a626904bbe8e7cac0b58142969307262e4d6c1ee90d2ac0b2574a0f8af7199a2b8c6709add20fe3e746ad8f5d176a3a3c5fb9605248e4a1cce7577daa725d1a9f1cfa92109607e6e28ccd19c241fc94e8d5b1f5a607acb8cfdd199a4674a5f956d2baa2b8c92c896322ca2da47dd9a8d1f7e2f2c9329517352249a4ad99075128a324c85b93d31a1665c4a5f956d128a3f744b188cd1022257401e958f27c6167429686b1260e5e6c17592d50352069c0ea92d9297a5df49ee8f35218e1b7478e9072a7c746744ae94bf2ada2ed47ee8ccd2baa2b8c92c896322ca2da47dd9a8d1f7e2f2c9329517352249a4ad9907527a642fc7d9977927c602bc5fb96b319125c648058cd519de49f44a28f651c9a2574466958f1a165d3c40892d11f1a3934d0195dd34ca39aca8396c29f1b68c4b8b94e51f194f8e7ee8ec7233a257401e94bf2ada23341d58d0b199a5754571925912c645945b48fbb351a3efc5e592652a2e6a4493495b320ea25149e990bf27c61fd4373892b29aa4b14bfa9a411b8a31fcced97610306116cd9495a7292a5fccd6393c4a7c73f7476393d3179646744ae803d297e55b4466958f176a2da47d99779283e2bdc1d58ccd2baa2b8c92c896322ca3eecd468fbf24ca545cd4892692b6641d485f8ce11c6a41fcacd927717ee5acc644900b2e3233b49f181832586116cad481ab1cd662ecc78597192ce31f49629155352a321cd0c8b7d19c2371464d8ced249241fc93b8d5b2f26340cab99add2b0e55ac7478d63250e) (ReplayFast.packedGroup 6 0x47e439687392a221f043e490a71952324cc3b8c870b424accc528c9b2f7e6494c10973719da49ecab994c51b06361420d883f108210747f592032742191cbef53c992ba25a4771894110325b94247935f1e4a51dc489891d08fa123424588f9279242fca598e8b2f164d347a38af72db62da47d8951712ba507c571924122ae3efc9338fb327a625a4771894110325b94247935f1e4a52cc1e183cb16fa48c4da49269079e3a2c3e08d0b19260eec1e69165091623e49e48d5b1ade42fc6cb8ce10d02584c5fb8f3d265a5a24ad9987723ca206447c895d1fce222ca0299ab281245bca818f34a3cb333483f8e352dd2566c83a8f9f24ee47948428f2f044e089407a802f179649c48eb992523ee4bdc10f8bb52812402c8b595212c6a45da7a3d74103a207340ea9a7f1ffa1a5432d86ad1e8e04a47904f2590322504a3b80b11eca6674cf687c31e4a45a439988a8a9673b8c4a0896910325b94246848b11f24f244ae90bf3106656cba0895d128225a440c96e51dc6123cb748e35091a122c47c93c9217e620ccad90851f5252cc1ce97d12b624b548f2838d2c263cf4bf057d1ad263cccc7896cf2f7a39c44b354b3a96641fc6708ccd15ee2da47d88fb327a65b6ca8b895d283e2b8c9209157217e5f445e58bd536923efc93392691dc625044b488192dca123424588f92792620ccad908522be56cc83a92771ab6123c9af916517ee47dcb8c8ced1a064a047d48d6f1a16561c7478d7b25164bc42cf96132d4a42fc4ae97d117964d7c8b2881927a62da46b78af71b2e5b7c5da8c9326ee4c2c3969064ad4b259c985872d2f9147964ae816123ca5b3cb5294c8a5e3250440c94770f821f0ccce91f51e4a1a749a6904aa9673b8c4a0896910325b94246848b11f24f244ae90bf3106656cba08ee3128225a440c96e5091a122c47c93c912ba42fcc41995b296642fc8428819128251dcb72848f26be244c48e848d11f225741bd956325e24d3401e972d0b3e1a04aad933b0e5a03bc454946308a2548aa59cee3128225a440c96e5091a122c47c93c932b6123c9af895d2966167cb09955b0d92098485792f1007a3f9c2289adca96720644a0999d29655d0640c89412dba22844b3845133565d02991cf390a9e3cbca649322ae5b6674b965addae125374a84952a9dc74a0c34d8e6d20d158ee5f1963b17c13b6e7148e272d1d3b6676c8edb2c693b867708ee32c69645670f8e212d1d63b67d497dea50725a4bd1d57703066a444b5957712820614b6e957735225e8c0bf8181030a25ac4a0928312ce257401e839f05de4cac3df828126fa3f52bd1da9133c625ac4a092832aee370c571925912ba342cb7b877d0efe3de4b6e8c7f278e5e8c2ce979b16fa2f345c298ed36062df483f8ccd19c2365c9e98f6f17ee6b84c8a85bb2f5e2da458694812a223b2483a8c873432448493b8ced252e340cd6e9a10af472574d48896b12824a0c3be877f1ef25b749e38c7f33c65bdc83f8ccd1a16338440c8ae324b2445cc7693d32a2e2fdcbd18bb5276265e484597af2ee65204d0c8c8720ea33b493c8d0312d625046cb8dc31dce5efcd9c5283b522677a7cfd84f31426862abbda91217e68140b29577044e4082be5d7cb0a663e7c9418f9932016546d489a0502ca55dc85f98faaaef25accef877d0efe62cc1139a2aa1ef2f2c5ea896322ca3f1c5da9778b40b68144b19a9112d61ac4cef877d0efe3de49115a05b40a43dcd48896b0e720b9c4ae957712ce65449c750f7b40a6a444b1896b08c61cdc85387392b2e0f2c4b5894311f2677c40c82ef0efa593477399771ef25084d259a0b31e1678ecf1896ab40b68144b19a912b2e0b9c4ae839d078625ac4a180b1217e677c87b87bf0efa1dfc2658f7928426afca48981c9e433c847b15a05b522681295ac96b12425b028fbd1f71911654e4b5881932a568166498ae324b2257488b98ed2a2e60d45fb97af283e2bdc4b5894312c64f4cd02985730ee65ecad997a32b2e338468588f91b8642fccef95c32b7a20643be877f1ade33347bc9abf292241fc83a8b7d24ee6b6c8aa984f19da340cac38f5d1ab63a3c6bd928b201a2da434c90353366551a806d07f199a3384649895d283e2bdc4b1916517962b8cc4e8c8920166b74ab5900d1d6d6b6e83f8ccd1ade2fdc6708c9312ba507c57b896322ca2f2c571896718fe00f41d58c8734322ed49878ced22ea4b84a2b8d032d666b74ac397372ad63d7494e95b5254635ec9459adaa97f250c99487c0b5ef6bdc4b35215af2a4bbc7984e5792c645945e5977b17aa3f1c5da9778b303660472b9214af472b8c4ae8b7d3291467694c929ca6374c6c9e6550ba8724a727d2c6830d021f2ad48da911f4a117ca85919d2f46060c0f381e9137652fc408895d217e4ad49cb8ffb348e4b7cd2f99992256259ca029091351a06840ce8fb726da0e7485292cd1e8257c49ad90591dad4ad64a29a911f4a117c0c1919d2a16079c0f489bb297e20444ae90bf256a53448489a8d039a5ec4a6a95312a6a167499f8eed25ba562aa9ac227282a68cca9a8fd1217a0ef4b8752b5a56a6a447d2950b233a257485f896731a60eac248847f335e5a7aa19d5e32cb64b3403f837506654ad6d48950b12ba685cc684fa59f4a22d48ce950b13766a44a5f881112ba42fc4a2976b256a)))) (q (q (ReplayFast.packedGroup 6 0x365c6708b7d313a322480598a919366084676927b2562356c9409421176a566cb5795b122de5a1cc129299250a5d5c7ce8e8f1af6363c928908120a65ddc9278d8b1aee358c9f38c7f2f7a22d436998f1302e011415697f2a33b25a483f8ae324b2257488b8af73632545cc1a8bf72f5e342cd75941f1ade324c4b19165179625046cb8ce11fe62da45be93d31f663f0ca88989d23ee2ed4ad99877201662a464d9277304233b468195871eba467483f8ce115c649644ae911715ee6c64a8b983517ee5ebcd75941f16fa3fcc9e98b692a2256cc649987712c645945e58fb323ee62a493b989d2016326cc108ced1a06342cac38f5d176a23e41d5803d261e250440c934d1ade365c3b5956336865fec8258695333a45bc7b296351d8e4a64c128d5b2989467666691052ad656d46bd928b30824674adc58e78d2a639ac53c941314e437c736869b0b0a47d2c89c2e7078659f286fd0df2bb6644ad8bdb171e65644e4a090df104a644c4b398a70a5e2334aa79663267222e44a08f51104a167481690890f9e4182c89d913314e2504b0b860f0c1a437c412896911f265044ae9913314e2504c1890df12d25e8c79295b122c24c1c85f8f80b063629c4a0895d3226585c307860d21be517cc188f79275625a2c89d0df128238c47928185322625a4bd190df11f2183c306882532820b9c4ae882508fa681ca029a4cb40f00f4d0359138c1a250430790df32263c944b497a309b613844ae98a7260e209447d82fd1e1a061401e839f21ca5f94aec81a903a62574ba8933532c6022ca298381069d5f96466958ea60f25044b189210d624c1c29697e51e8a5094ad896eca84b23344a0942512422094b068185113d583641289412c1a257401e839f12d223e4bd192ff296266bc9669549035252f4b7150dfb14e250486f86093195437e4ae98a7217e25044b4881921be25044b48819369a4464b97895d369a56c4792860f030a18344b4881911f25e8cc5390bf21fa3e04ca050fd92825bb44b1511992ce446487e8165044e439a87ec941314e43f44b150dfac2e2284a0299ab259e437cba493b730355d260b282272e91437ec538941229a258a87fc95d073e09147ea4f8182ca087c10e95b1073a0b9c23e84e1335e3e0422a8f57066643fc97b807b0182437cc07519da54645548ce5b4d92ba3c94b97839d05ce06144a08969103223e4b2697a3217e6d34848860f0c1a25a440c88f92f464ccc2459940a66725a440c88f90c1e18349999940a123259cbde909129220744bf7847d091669fa999db4d217e3c944ae803d02ca5cbc1ce82e7030a25044b4881911f25934bd1847d09b666bc7c093b728466a84a0293329f0342447c093dcb69b2574792972f073a0b9c4b4881911f25e8cda698a7217e183c0c2860d12d220644a088f9205a57aada6c967369a122cbf75b4d830a42fc4b497bd292222d4c5389630d62183c3068941103223e4b26852d2fde11f4d3f81d1369a3a94a5e8fcb28325954b7357ef8c1e1834ca055ebabd6465ab97c60f0c1a25044b488192f463c944ae98a72e5e517c24797ef2eea60c47bc95c70e5a44642ce93ecaeeb629c4b497a30c1e1834bf789630a5a05944a088192e5e122c0c288f912ba5dd4307860d1e4a25a4bd188192fde517c4b198a70a5a2504b97848f02ca122c0c288f92c9a257485f982d2b5a567c04a91c11e720bf473899e928ea52f49b0965327725f52c16c185305a3de2bbac9672eea22d4bde86d332965bfc81958318b2e56b42de92d4a77350148d757ef92d25e8c30789410c1a2064b97848b28be23e40c2964d12ba629cbf78f792772259cc16852d2b624cb4c1853b992d2446439693b8b05b25a43648819007a53fcc1691af280a652ac16c52d2dfe60b4ae350fdab625bb2792d8a70b3a2504792877d0efe3de487e98a712823c943be877f1ef2453287ec96325ba0594873852f1ef6606a792d8a71282524ac53d8a71e4a25043be877f1ef238c2b57c81912825a4cc7897bd2846259ca0296aeb14f629c1e18f2505de25043be877f0f7e3de487e895d01624df4b49989912d223e440c979d341a056c873537fa6fe453ac4ccfa93131629e792877d0efe3de487e98a7128266944b450fd9cda5c12c53cf250ed61df43bf8f791a162504c538dc312d22bdcb6d8b691f62545c9e98fb32ef6455c4ae941f15c641fc6668d9719c25e74b6e8c7f16fa6bacbc68bb536925f8c87e9481190e33b483a97bf250749ec6819b36b14f25a457b96db16d23ec4a8b93d31f665dec8ab8fbf24ce2b8c4ae8f250efa1dfc7bc98a716fa5e34da492692506123c9af916512821dacb748e3508fa122ca0f907f199a342c6b782ef1b2e3384b6e896718fe5b7c1d590fd24de1c8c6498bb5335e33b483a8ca92fc64b3493d8d03190e5d04ac397bf2d162fdc7ae910522a655ac5e595b52c0e513a941d7a312d13c967928e6d0d3641a2792cf25250625a441289412dca5744247935e9e4b3c944a099a512d13c967928e6d0d3641a2792c95d1e4a25a49e4818512822064b729a3712ce05fc0c08ee3091e1234245838d1f125f82792caf72db62da47d8951712ba507c571924122ae4f245fb97af128265ec0c289691dc62064b72848f26be3c94a3b8d5b27a635bc6cb8ce11a165b74bce88a112ce31fca408b7d0e66) (q (ReplayFast.packedGroup 6 0x42048299777249e362c6c18d85083a5854685941f16fa5f8c4a08d9719c267b45fb83cf1e2e628c7558c8920165a048828dc3342158564ae8f591ef94bee3b5924502ca4bec4b3896933be58548be9a37030a5cb297dc95d248a4bec4b499df333625a4cef8819248a024c11384c902ca5bc4d5e804925a24eecd87968b2e594bee4ae92450126089c4a0818512d25cb4cef935f333638d4c3392fb32463cf412e949f1f0e584c7f65971b2e26162b96c96933be4914049822712ba250447d8819368613240b2972d05ce6bb41e180b133266564024933b28b6073496f990f1d123a04d9894751e7261d494792ceae5b250447d896910326d0c48e92450c9e244ccef84c92436558c9a697fb12ee5cb434a98e71eca3de49478f3d04c26b2417583592a496b26049822712ba6b241f3849520b6648ad64c95d12d258544b3803d12822064da184c902ca586c20088a9280a61e4d6481b9299950de79e9153286d6d1e04984c9361e0974d4d52cf8196032496781af368e6cba922d2451fe625a2bdac04f08c64424d625af1a5b247d48f98fa9030a6bc2922d2452f6a2504c7b896911f22064720964d08c6013c1e5969128424b34a6357b592c62504bda89692e9e40c430788cd2f396266a7a9274af6b25044b4881911f2593492297b505ce505c96c825f077e0d24231895d009e02c4c4c810d238e6bc40ad91612b625d92c4cc95d248a013c4a0881911f259341739417272e118cbc299df12ba02c496c89410efe1df43df8f7926fa6264c729764af0b097cbc280b1009e0efc23194f51ed64b4474c93b52c4a5db4a4e82c71eb20b4c16a8225257657eabdac94112d2206447c964d1ab62da4a428ae31f76545cc1a8bf72f5e6ba4922825f1ade25749e98bcb12c6365c6708d0b365a2bdc5be804f0796507cc4e9511191256ccd1198a92f6a333483f967f2e3249dc044808f19da55cc68195871d1e35ec9459b53009e20644ae894129ea69cc4b39a3720ca183430781850e5e40b4d4b930b2a716d4e6e19a1124ae44146c7983b2f5a00f4da95a73a52a69ca720c2ef1c815ed692283cb128220649a688f92c9a097c23189632f6a5bdcab19b430ed6259ca7a9801123a5fec94a939d20964b447ef86ad20895ed63b589412f6a3e5c2cf85a10e561cd47bd93c11dcd601e5718fbb24925decc2b895d12c645945e58af7283e47dcc4e900aa1e720944a08e3134621834816524592c649144b493cdae9e2094d1893cca48b491440c8968a48b25a44b1924521e56d6647c9940b16f1ac4c5b524591f26a7caa9c60f0c1a25042c89a2d205a554c9a694131226412c3e89244a907257401e83ab266a520c8e69abf02c2568a879d0f3103225a2879c96321e625a4dac8963128243ccc0395b12dd9601e4ae803d12d2258c8799b2d1282601cbcd8181030a05fc7b29a373566520ca028fdab00f258c8798fa512d16d664b39b59346d3e964a0914d0c1e18344a088f92c9a6cb4173895d314e16743fe96ed328240b496d934d1f4a1a74a09904b1e4e1d040588ec7300d6d66307860d365a25042ce938525b66d62d96c9412c524532b7dd6fb2fb5601e1e182612676601cd96810b230143ce879919d12ce250430488bb2592424c41895392e5143ce879907f19c246744b39155199a324c63e8ae324b2257488b8af73632545cc1a896322ca2f2ca0f8b6924822f54c6096a1309e33b46818fbf24ca49ac939907524ee35bc5fb9857190e326cbc991051f3a3d746ad9289248d61064a088f910325ef4b26910935814a267479288a48f43cc83f8ce1233a259c8aa8ccd192631f4571925912ba445c57b9b192a2e60d44b191651796507c5b4924117aa6304b50984f19da340cc2b8c8719365e4c8828f9d27a635bc4a08d9716fa6274a1c929d176a3eb49239840a1e725a447d8963233a259c4a08819116a6d0c81b896711f61f4cd7b936721e641e48b75615ac2a167c2d08f7b12825a6cb6e90650e4e556aa5acc89193652d28cec96912ba4674058981720fe33345719259222e2bdcd8c9517306a2fdcbd783c32e9a0e7cd75941f1ade324c4b19165179625046cb8ce11fe623e45b493d3007a3ecc5be989d176a4c3c7e28c89201656ccc3b8f9f3152441467692772cba3e747ae8f1b030a68dcc769b452f5a4a749428fad2b6a35ec6c792512102414cbbb8d5b27d13c6e7f9895d073e02c4173894111f22064b2694212b365c2c1e1974d2d5e56c410e821f1e36206447c895d12823cfc7ac812331da3ea4a31860d23ea4bdca5c9539265a573a78dc2e728420f0cc78991308c21154a118f1b2f66501412e808f2e12052c797581792d2605c47d8bf712c6250440c9b43030a244c48e98e7356622cc83f935d12ba467405883c32e9a25041cf8ff3030a63b4bd68c9315ee507c5719259222e6c645b4924130ae68dc63f8c8719365e4c6709517306a5ebcc3b982119da4ac4d7595b3314a49dc9e98d6f12c645945e58d9716fa6274b9b97571f3a3d746ad8e8f1af64a2c6c792512102414cbbb924f1b1635dc6b18fad176a48fac20cd652b6a35f4c2058ed92ba3d6409198ecb02f25a46498ae324b2257488b8af73632545cc1a8bf72f5e507c7f98b692482615cc3b9aeb2b66258c4a088fb103200f49e9964d233a0b9c05883c32e9a0e7c6b791651796) (ReplayFast.packedGroup 6 0xe64a0281a9030205fc87f9451345e25a289ac3cf22696d76922904309926d7470f8e2532255ff6448873ab6bb4becc0a8585248a250434d92f5030a410cdae9405089a113c4b497fd1032508adaedb5d25f660542c281850c1e1834821924512823e94b3796b1259a066c12497e922815ac64b4966f007200ccc0a8941248a4bec82181851f4a0b9c0b296b1006600e422a881911f24becc0a8585248a250434d92f50c1e183482192e70072406c1ad83570066206447c92fb302a161492289410d364bd4307860d208613240b28e930546592cbf792df30065132973d2e732820cfc80d82e709924fac24a92d131e652948ef53eb867e0cec17384c902ca694c9f592df1d12083a973c03920360d6c1ab803308aa4becc0a8585248a250434d92f50c1e183482182e709920594aec994125ce592ab58c3c32d615fa6a2f97e8ad635ac490e825d04ae0fd41f980911e663cbc0a596cf03e64722a52d2f72415592eb25994125764b7cc018211237559beb3789691282491497d9043030a605447c88191f4a1a6c96c94dd03565334a5297ef12d25ef48218399248a3d4c1ac93b712d223e497d8585248a250434d92f50992059482c952b1e1e54247918f351e7e5f547118495316e46ea7a9d5d923a559be4b49245208623e440c987b2fdd388e26490af30060d04a244fa58b0a1a6c97a84c902ca3e92daed24520861324dae8e1f1c4a644adaed2fb302a161492289410d364bd40c2904336ba5014226844f12d22064a1197fd8992059489d8e372212073c966825708065ff489a5b5d807a4becc0a8585248a250434d92f5030a410c1cc82e709920594c5389691f4a4edc23084552f7a6d747118e2904ae092489a91cd079e59badaec969103223e401e85850d36250496681ab03525334a6e9b23300647d4dae94a51ea641649a6952b1e1e5424791998f1e563cfc44399bd252622227d2ce372212644ac0ac95d302a02c482157fd882a0f04bfe581592ba00f40c29043073249140b29815280a3e944b488191282508a7d2cfa529560674113913a9f4b491482198151f4a113c17384c902ca4d0c0e881cd039e4b34d6082570782582a9a1d24502ca60542268185089e4d0ca02969712d2206447c895d007a183c306904305ce4bec4a0913b1f52167481692d521124bccbed87852a35582e1da912908053e960b2818504924b34113913ab02b5a5c4b4881911f2061482182e725f64914c0a8e2706ba59b41fa97ef092a3e94113946cb02b5a5c82182e7248a1324c0a83f52c1560564ae818512d2206447c860f0c1a410c1cc92fb248a2504c0a8185248a059412492cd044e44eac0ac03d09920594aec902d23a6605484495a31f924b1ab4bc96910322504b4b940528465a5c227844d280a25a440c88f912ba0614821839905ce4914264816508124d0ccc1808b2d5601fc90e8133026a0f044ba99071d76685419c5983a48a05940c284c9044e69f2b4bd8a7248a410c97d8969103223e44ae803d030a183c3068399128216743fe95d9205a4c7c3e5870123a669e48a890592b621d7c3aa922f2d2d410e97d9245099205944a096292086089c4b49a3735666afca029abd330625049f259838206660ac82c10f2cf9660e4ae803d2c2e660cd3c99051fae3a5c9669383227548b6380922ca5f74bec7f98968a5f74bec4a08f850efa1dfc7bc93e49f0b4bec4a085910d3647cc92284c90126250497d8f852cfe0974c7b822712d223e440c99df1c82544c96c90850092554cd8752fb95ee5b6c5b48fb12a2e4f4c9228093044e41fc2648c931282365c670895d15c63ecca0f977b22ae4bec666925105de5084d759a87078602c4b0598c5243a65fccac835b25c625740588227030a664423084552fb2087cb578968a5c74b8c24583f51b8644245be968b17ee65ecbc6807b2f5e5dcc5da95b330ee628c83a8f9f1912402c93b8ced19aa33a4a50929d0f7e50e49be9ae2a5c7024c11384c9128225a440c9a3735666afc4b399ab221264f4b45999b25c66754325919eb5d74914264925105de508497d8ccd15ee5b6c5b48fb12a2e4f4c7d9977b22ae2574a0f8ae3044e41fc0b28d6f1282365c6708d0b0efa1dfc7bc89691ab62064d1b979d357e259c63f9b2b357a2df4d7580492f1a2ed4da497e32902686483a8ced24ee340cab995871d1e35ec94599452f5a63c46c792571b86666c96894372d1565167638101328952b6113895d1eb2024c79994ad2c2a65b41098219079a509a928c94124a2259c82996dd12d1414e928896712ba49140498227030a414c17383c320fa02c4ace984112d1414e0c2925112ce49141138165128225a4cef97bd1c6a38dccc89052a4a3257492281651282494492782e707865c2ccac896933be6afcccd968b2559493e928895d248a089c0b2894112d2677cbce9abf333638d4d959abd00924b448a9968b2212414ed7c992ea4a325749228093044e13240c2925105ce6a1c1e180b1318a516c90e8e5f332204944b4835b08aa4aeccef5251a0fe338497d8ccd15ee2da47d88fb327a65b6ca8b977b22ae2ed48459b4919262b8c4ae941f16fa5f8cc3b8f9f19da340cd7595b320ea49dc1d592450126089c6b789411b2e342cac38f5d12d2356ccef8e8f1c6a2fdc6bd98a32516322480591052ad6358c6bb8d9124a2))) (q (ReplayFast.packedGroup 6 0x2da4a428ae31f76545cc1a916517964f4c5be92492ef62f54c6090f730ee3efc93292692b66257401e839d20fe06146b78dc512d6365c67080b1283e3b1c71a91f72b362ed49878c9b31525de493b96b3296a60846768d03250254cc94292571b1e35ec7478f9d2eae6d1457b8fa32f2a4224ad890cb0f0a3e94bee5533af5a6094a9990c2b68b324cda29155253149169229a9f128a49144b49ae71f7a58dc5be97cd1ab6342c9e98b692086258c8b28bcb192637146cb8ce115c64924bbd8bd5318241fc83890431b2e37144b18bcb22ca2514922963735ce3ef49e98b6916fa2b8c924977b17aa63046859b171b2e410c6e28963179645944b48945248a58dcd738fbd27a62da45be8ae324925dec5ea98c112ba0eac01e907f1ab6342c6b78c9319c2685c4848af7283e3f0c5da930f1f8e48e4ad99877191252d464d98a9304249dc67695731a06637cac38e8f1af64a2c92b8d8f1b06361420e945717ee4a62d8bd14d362d41c64b38c7d22aa22d493796a1314a228493b881b103a54e4838995731023f1a838daf70e3e3d6a922cd9720864f4c922860f0c1a25142c89071199a25ac83f8b69290a3ef4a8b983516fa356c4b48d0b1796258c8b28fbf24ca371467098051b2e410c9e992450c1e18344a2859120e22da4a428fbd2a2e60d4685896322ca2f2c6e293c730063ef45be93d316d2365c57b93512ef62f54c608bf7199a41fc9e98c9319c25a24ad998771f3e41d467692771a06684488294b52d662ed4bbc580595c24924bbd8bd5318249a4c02904f18fe49bc83a927732ae3f1c5da9778b00b3ef49e98b6916fa4924bbd8bd505d612f45fb8af7199a164483f89451a1635bc6498ce12d1256ccc3b8f9f20ea33b493b8d032ae6655cd08958718fe441474794a3296a35ec1e7989d251665dcc029886abb735bc685907f19c23334b468ced1a06561c7478d7b0b222514ab9995718fe528c1e79977259a42149458045310d5a3664998771f3d621ec439256b2af55cc64996a1199a35bc6708f9f190e33b464d8d033422561c8828e8f2f263b666bd99151db24a2cbaf9956a48b41fc5b494851f7a545cc1a8b7d12d225146858bcb12c645947df9265192637146708ae324925dec5ea98c124d249145b494851f7a545cc1a8bcb12c645947df926516fa2b8c924977b17aa630493489451a165a344ae83ab007a2b8c83f8b7d1ab625a44a28d0b1ade258c8b28bcb19263384d0b890915ee507c7e18bb5261e3f1c91c95b330ee3224a5a98a91936608493b8ced2ae64ac4c6f95871d1e35ec94592571b1e360c6c2841d28ae2fdc94c568d97ee5a32922c96718fa4554a4096a1314a49dc77e8ccd309e33b46819a11220a5e4c64d8c871f8e2ed4bbc4efd92ce22d4307860d128a3d5477e9a8f35ee206c38c930aad1b2da46668ae3249241fc6498ce12d1256ccc3b8f9f20ea33b493b8d0334224414a5a96b3176a5de2d8bcccd15c6257483f8c9319c22bdca0f8fc3176a3f1c91c95b330ee3e7c64494b531524a0e6769282abff022c1ae951ca38b3f348e28f32a1af0e7417390d703a20734aff99af362d410e821968d2489410e82195db12825e1cc7b904312d220944a088cd11f249142649787314e089c0498e412bce4b64cb58045210965ae80d996b0126089c4a097e7119a553c47c84c90d362094ca093cd3276482c24a92df0a9650da905ce2902b246f4bea920aaf0f410c4a09787030a38c2bc3c941208620944b488f91c82491426488cd314e5e1c4ae896921e6598c82188cd12d243944b3958f12825f9caa7882511f239044ae803d248a1324c53977f28be56449d592d30a9e4decd91809525b2579ab31d043104a250446690e52fce553cb3188f9248a629cc659940af0f022c1ae95e6b19725a447c89410992209472098cb119a259cac783ab007a5644bc38159039a5c24a658e8102964bd484c95d9237668bc24783c3048a4d4abc3c9672b1e0eac01e978703a24b3412491cd05b63a6c89a9010af0f259cac783ab12d223e4720803d36464bdcb3a8f3f2bb25e1ac65c8cd12ce563c01e98c5044e024c0ac81cd31965c24a6e8e812b4e46f410791512b7e570a879c94120865f9c466954f2cc638c441290e512ce0eac47c8e41248a1324b1490f3279a6504cec82270126619cccd87c1079e5a14b3f99231d223a54d1755e7abce64d2c65d0110e7e0f3cbe152fb82ca45f4c628301232d410e821896725f6491426481651282632c34d8585209e4584b2389692f7a38dc8849912b197410c4b3894131965b744b458cb92ba632c1ce82e72086259c92298a733d23d04045835d2cda01fc90e8261079e1d0439d97fd2012222c4b4903711f2696c19a59e9a48a0594821896712d25ef4c65818505ce67a496694b6b3d3132404999e8b197410c4b392fb128258a4b6e8968a0874bec4a090430c12632a821d2fb1282410cb379043248a1324dae81d1039a644adaedb5d25f660542c289410d364bd40c28103210959beb3796f9295559be92289412df259baa55c39912ba00f4b0b80b1295559be26489412c2e59bc4da92cd12d209244a09a3735665014a41566f92822574b0b803d07320594b378f65016e02d496e913b02fe43fca2895fd12d159be7d29ab312d157f6d179ab2a27706a489d93b72bf93e964ae803d1fae) (q (ReplayFast.packedGroup 6 0x62a4be098a324ee67fcab9982119da4ac4c6f95872e6e3a3c76c5a8f9eb61684d4759b9878661ec0589ab8b66f33846859a17366d5e3e3069a9ea8c35184bc7546f97ee2df4a884f17879e3c5c024946eaa9b2514aa6876d0ed23de4cdc4f55b53e1834b865285a50a3d5434c8609211a5c8a7aad2851eaa259c8728968a12b4254bab4f5592c64a148218dc5179625ac7aa82fd27a62fdcc0c9a45078657845b48af712d22df49a890e518fe3ec4bbd9857190e41fc67094852a2e60d4bd78ccd2d1a33b46819ae9290241d493b8d5b250225a48728c7f1ab6333483f91651926365c6708bb5347e5de4b5999ff220a3e7474793d91f5a4a74b9b96912d0d57864b19819250a25a42ac869b1eda23342c89a9f2fe24bbcc5a86392bc160668218dc512c62f2c9428b6927a641fc7aa8bb5303233845fb948515c63eeca8b98352f5e2efcc2b8ccd2d1a33b4681895d278e56cc83a927b1ab64a044b490e518fe321ccaf803d119a4594649896b1b2e2df492497792d6667fc8828f9d1d1e4f647d6929d1f465f34b9b958f2b620614c8a8e7f097a644acafc96921ca31fc6ad8ccd15c625745fb91651926365c6708af71f66507cbbc99ff220a3e7474793d91f5a604c94e55c18d623e8c2ce95c0b03325144ae928512d22334ac78f550162242401e8399208625acbce818525de62cc71a854f2b366c8a90ad74f102268c490a57c599c2335495897c4b68b2f2c4b18c93296a5e4cab2989c9eab4a147aa86990c124234b914f55a50a3d544b4928517ee2da4a4289631f7a545cc1a97af208641fc4a293ff16fa4f4c6858dc519c220448729189349a31fc666948120ea49dcda29a4520a22bdc35686b326a25decc2b968d19da340cac38f5d1a1641fc67094852a2e60d4bd78ccd26a25decc2b968d19da340cac388b312c6324cc0c995eb68b41fc6708963250a4624666894527fe2fdc5b494851f7a545cc1a97af21ca31fca40907524ee4f4c5be8ae324925decc2b968d19da340c68595871eba321c8218bcb192637145da977933fe657a7aac96721ca25a2b86da9f2e1a183c7aa5189919a563c4a299bf10224bbcc5a9563269a62cca9c91892ff6153c3e0895d0ff600f49ce8f74a50b4a144b4986f8d322514b91950530de4512942c969128a4a144b19b45248a3d0e1e1904312d612f417e99771c6a4b3434d98f720a23ea4842804532263d0ca329374a50b25a44a2907f19c22fdc5b49485250a2b847dd9517306a5ebcd7493d3368a258cc018af716fa4d44bbd98572b66396c666907524ee5a34676904312d638d492283c3097a0bf4cbb92cd22ca2f2c6e28d9731ee41447d48e6d210a0114c8998f11e864edc9a8907f192633845da9a3f2ef25a1cb5994b519aa33a4a50929d32864a6463f8b0b22061d1c07697c30e7d396e9429b45248a0f0c821896b097a0bf4cbb8e351212156496683c30d3663dc2c89a9f20a21f5c72d860d1f52618c7749085280a01148d3528592d241fc5fb8b69290a258cda29245128a3ef4a8b98352f5e4f4cc018af716fa4d44bbd9857192633849429b45248a410c4b589451c6a00f4484855912c602c4c0183c32e9a4b34c7b8591353e41443eb98630c1a183c7d494051eaa3d648d35285999a5a346768d0320fe33845fb8b69290a258c82189451f7a545cc1a97af278e4f4cc018af716fa4d44bbd98572b66333483a927701620f0cba68d6f22ca2f2c6e28d9720a23ea46ad8f5925025eb494292571b1e35ec7478f9d220a52d4b598bb52ef1469ec7891a72846416440d9889012a5782da2c945368943de5be9248b68b25a44ae941f248a0f0cda2896722aa324c5e5896322ca2da4a428fbf24ca2b8c7dd9517306a31f4935927327a643dc5be92492ef62f54c6096a1314a338483f9277116a228440e881b208625ac17e84bd1b8a365c5fb95bb15ee601cc4e971b287233b4bab8d031f3a3d747da8bb527cd6d164ae9245073e258c87b80b1208625ac25e8ec716fa4534c7699132f5a3d0c83f8ce1192625748218bf717962da45718fbb176a2efcc2b93d312c6459492491f719365214a8b983517aa6304c3b97792d6652d4c108ced1a064f1cad998a924ee507c6b78dc51b2e2bdcda297571f3a3d7494292571b1e35ec6ad8e8ea1ef365c8218963179645945b490f712ce41fc670948515c63eeca8b983527a62df4924977b17aa63046498c7d2d423efc932926924de4554c52927720463334c278ced1b8a2fdcb448c8719365e4c66a8ce929424a74a1c96b3176a5de2811cbf7208643dc4b3907f19c22da4a428ae31f76545cc1a896322ca2f2c9e98b7d24925dec5ea98c1192631f4b508fbf24ca49a49379155314a49dc307860d1b8a365cb4491f719365e4cc108ced12ce45546498ae31f764924bbd8bd52d1247dc64d979312ba507c63e902315ee6274a1c8bb519ae48fc67494a0a1ef25a4821924516d252145718fbb2a2e60d44b1916517964f4c5be92492ef62f54c608fbf24ca49a487b95b320fe37146cb8ce121123334b46907519da49dc83f8d03199a2da4571924927a62ed4bbc895d073a35bc6498ce10162507c7638bf72d6652d48828cd51f3a33a47ae94a1253a356c7478d7b2516495c6c793d52f5a6d148618af72b623e8a844cbf70c1e18347aa904312c649144848d5b1926) (ReplayFast.packedGroup 6 0x409494a82c725a23f7cb2c97689d873b0c10a82193011664e4b4986f128a25a4cc990e512ce58c48218ed9250a5c2ccac5993ac623b646ad896916d252145fb92851926410c6e2896b1b2e33846b79993199a41fcc87896718fa45547de99fd24e641d493b8f43348a1614d81970d2f5e321cb468c9b19da5e4c68195d90fba441494091e71f3a3a3c6bd928b24ae363c9ea9445218a5044da34f43b21e25a494281652c623b64821896b1e8645f2c87d2852c62410c76c970b32b3024c4b584c305fa0f0ccac92df321e61ec96c835b06ae059434d859131ee6bc4a6997a908aa0114d53991304224aeacc9d6310d363b644b49285208625ac2ac89093326573c4b496310ab24a1434d8ed9208625acaa69752ab9f259c45a87e70da64d9c8f487472b9e161498c9a930bda466c7888634ab9f0594ae7917caea7059417e84c322fa024c1e1970b32b24b7cc8786631ed9664e76c9285208625accc997532c62410c4b592851db2664cd229aecaea75d4c4b35aedae166d1ab18d04312d63b6417e8969250a130c4ae9631119a43944b3839f007a6bb4d24822701260f0cc3d80b1350e433ccdc958f06ae0d6c8bf99912ea24aec85f80f31d6a64dca315aeda1ca259c01e88cd05fa130cd768227012661f41e1987b350e42fcac7873f06b6138426d97d921c657648a85a4990220614d24563196d252147df8ae31f76545c933895d1db2356c9e98bf7250a324c8218dc512d6365c6708d6f2c625ebc934907f28e2259c63e915529025a84c52927716fa49247e28c8719365e4cc108ced1a064a04c5a947112ce410c9428ed912d62574ba99992b16b44147ce8e8f1af64a2c92b8d8f1b06361420e841b044e024ccdc575392d21b4c45a896b05fa1674ba9876d0ed262d4c348f79276e3b3c79b88a1231e560c9928fa922a66a9c96f839129365a2c74f5471a08625ac9428ed912ba0bf4261822701260f0cc3d80b1333638d4b85995928e26ae4b4592d125be5b3a770cc932e6e64e477099faac6352147dd951722ae2df4b18599382ca0bf42619aed3326089c04983c300920734cac945b25be643c7448e813662489406480cb259e06140d74ed99db25704d22904312d651bcaea935ea8df410c4b5896928de43944b388cd1db25704d229285044e524c1779a171c6a024c6858d5b20fe338466699fd18fe2fdc5b494851f7a545ca3597af290241d493b95730d3663245be93d30986324c6e28d972d1a321c6768c9b1a06561c74793d92ad64414bc999ff322a637c924944915c25f542d68f6cab83342c6ad8ed9342e41fc6708ccd12d267f4a3790e518fe2fdc5b494851f7a545c9e98b7d15c64924bbd91572f5e520483a92772ae6259c4ae803d119a563cbce818531924acca4982ef208625ac94284c3192637146cb8227176a3f14b468c8719da326c68195871d1e4f64ab591052f2667fcc8a9779179a403cae081cd320951be76c9a1720fe33345b4948512d23ef4a8b99fd1a16356c5fb90431b8a25ac6cb8ce128de413cd228c7f28d65ebca40907524ee655cb86d5d526bd51be5fb8b69290a25a47de951727a62df457192492ef6455cbd78ed9342e41fc66699fd1a16356c8218c931b8a365c670946f22aa49cc83a92772e1a342c6ad8ed9342e41fc6708ccd192625a4cfe8d97208637145fb8b69290a3ef4a8b93d316fa2b8c924977b22ae5ebca37915524e641d493b957312d638d4942822712ba35bcc6492b30b3a3f14b468ced1a066cdcac397931d1e326c6bd928b24ae363c6c18d8511061074cfd8feb23ee2f34bcd8fa3201e040c860570d98fa3f14cab546f96d22df4571924920fe33346708c7f29023f1483a927732ad3b666858d5b12d267f45fb8b69290a2bdc7d8951727a62df49a8977b22ae5ebc76c90e518fe5204942904312d6130ca3782eb337e5c34666907519c241fc93b9573119a259c0498c931b8a365cc0c8c872d1a326c6768d032b0e3a3c9ec956b220a5e4c87798df976a5de45e69051347e39b4b43835d2bcd51be5fb8b69290a2bdc7d8951727a625a45be93512ef6455cbd78c931db2439463f96a133fa52044b38d0b1ab64a148218dc512d6365c670895d15c6507ca378c87193662a483f9277176a55cc71a97c1314667fcc108ced1a06637cac397371d1e64549ec97d72ad6604c882918917993b665fb8b69290a2bdc7d8951727a625a45be93512ef6455cbd79285044e67f46ad904312d6130c6e28d9719c23b6434d82eb0b225e3cb868ccd20fe38d4c0c95b320ea49dcaed818523e53b666b78bf716d2521457b8fb12a2e4f4c4b48b7d26a25dec8ab97af33fa342c6ad92851926410c6e28d9719c22574571941f2a2256ccc3b907f1db2455445a98a524ee3be45fb8b69290a2bdc7d8951727a625a45be93512ef6455cbd799fd12ba507c57195112b6641fc6708c9330ee365c8218dc51a1635bc76c9155314a49dc9c2896b1c6a4a141138d5b07562ed4c518c89296a326cc109b3f19da360c6c295672562637c441841d11026844cfd9615220a4a647b28bcd211a3d6a77ccc7d190e655c64d86d30fa63bf4bc98ef9310a6cfcd95975eb0332da457b8b7d26a23f12846d99d21553b6683f8c93290a2bdc7d8951716fa4d44bbd91572f5e2574a0f8ae32a2261dc6ad896919c231fc6438bb51936))))) (q (q (q (ReplayFast.packedGroup 6 0x490491591f7308a4ac4ac38f5d12d2356c9b29369274e35bc3a78f9b2ebe5714ab5975728725acc5da9174b00325ac82184df293a097c4b582eb07ba12f40c1804f282a0f2cc008e352a6e65dc9668321063a0d5c1ad902921ea05847359919349f5c2411290bab23f0f34c8f54efa9de1ff42ce896910222514b7788b5333a693c37c91b2a70b24d49c251fd888e47f27ddcbf7290a3efc92d92671f7225ac272859d1a16554483f8ccd1b8a324c3fe9155294649cc57190751f7649dccbc8bbf2ae65ebcb50984f19da340cac395c52ad64414c228c8721ee48aaa30c9691022225c8d995d3262150f6a4395769df71ac496a550bad66542ad2cd55109ca66d2ca8d48732a13fd6ccd83ab1fea696479752ef92d220444a292ef12123beca1e85eb0eda51827bad74f25de54e29b2c9690da61f4c21488b526d24d94bc485570cbe3dd2989cfb12ef62df49a852ff92d22304302860728315ad64b489092d6a4bfc989549d92ba52744b390fb2cb2410c4a193e528aa23e44b454558b221a6cbc794550c1e6502b2cd0430306116c34d90691f5244244a193e5089216441ee91ef2afa680cbc7860f05120a0c81687c12daf5b5cd7c50fb928a25742c8869b23ea43ec4b58e6d27ca596417590430306116c8fa8fa92212441c4b584bd35f26bc4a9288970e7559664a29658a93b25144b4949d12ba1a6c8348fa92086060c22d9109220e25743ee85912c9225742c893cf11f22064d06549d92d625742c8869b23ea3ea4821818308b644244ae87dd0b22441c9e79680acb3410c1ee84bd0306116c8a5825f2cb241447d483cb220e0baca4e50fb92ba43ec4b5894327ca25a4a53877f0efa3de287dc94521f56a964b18093354943ee87d904312ba41447368183119a65367d482eb097a6b14cca899f2bcd48ae5da9670b58b0bacb489766aed309f425e9769210d43ee4ae90fb12d6250c9f2978f104a183cca088f912d143ee4ae90430306117c2c897ed1f52013c1e590fb358942f679790bd029648aa821d0430c121a644a297232a0a167cca68968b30f2514cc354178fe61f3c3e25043a08625ac17594172952664a958cce12561505ea0b904312d65e5483f8ccd2aaa16744b186b1128a4fec96a92d712d2664c768825f08c645945e58b69290a4f4c6e28d9719c22fdcd2293571d9e2b8c3068b7d27fe3ef492495172ef660d4c2b97af2b6641d493b8e2122ce00f4b68902b2f6a322463f9719224233b4bc98d03366d38862ce86b1128a4b5c231896b12ce5ed47108e251c5263c2a0bd993208625ac76884bd2f2a0baca0b92d932ce4fec9cb907f199a511c4b195550d6225142ce92d71ab625a423194f51ade45945e58b69290a4f4c6e28d9719c22fdcd228ae316fa4ffc7de8bb52492545ccbc97791f8a5ebcb5995b3191241d4b8c927719da3f2cbe2992130753f2e4b198252f5a3f2c02393f6af2b5554bca9a16ada3056cb688e76af2b664c821896b05fa12f4a0b955512c61674358894527f64b5496b896926ae3b3c30692d92f294fee4b19555128a600c4ae544792c65554768904312d6664ca2393fb2cae41fc6708ccd17ee2da4a4289632aaa3ef4a8b98352f5e25149ff93d3348a2b8c5be92492ef6615cad9907524ee4d5c3068ecf208625ac17599651a1616743588ed13326511c96a92d712d212f412f846322ca2f2c6e28d97116a6264bda962502b64c9423c8e772da21074ab4969ca7f740944b357b58b3a1ac44a292d525ae0f2cd9d97b4a0574924b598bb52ef162669e9989918fa41fc666894519c2321cd0c8ced1a066844882902b2d662ed4bbc5899807a6264026827f27f5595ecb29a172aa96596aaa859d12c61ac44a2904312d6664c96b84bd08c60efc17e941709b60e44270838d32ca69141ac96571c4263c2b2bc25f08c6595cc88901aaf2b5e544848f3121961b24b7d803d007e66acac45447928a600c4ae4ed1928a3b42958d2b12e3633b2b65cce120fe49dab8dd71b2d966082768cb69290a2fdcaaa8963348a2b8c7dd9ae92a2e60d4bd78ed118fe5204cc9896722ce356c5e593d319c22df4924977b30ae321cd1198a9288e2da4d228ae316fa49245fb916527a65e4c89096b3176a5de2a23d71b288e33b493d92b12501511e5fb93d316d255544b19a4515c63eec5be92492ef6615ca429517306a5ebc7688c7f190e688c4ae86b10b3a4b54a338967007a664c8b38d5b208637144b58d9719c25c6c67692b1288e55544b1921512d1511e88282eb07563e74747846304be12f4a5d94472ad6342c1df939704f6505ccb38fd5236e4b648f898fc9da343944b44ecf9d9e3b4430795829c4f389c7128e1f12ba02c4cd45555928a5552c8ad91531e14ec61678f9aaaab5554cc983cb208625acc7b90511f525ed2bb5d91b31e15556aaa88cd3326410c4b5976b05d6257423184bd361269cc0b0953702fe4ec2bb5c9672ed625a29d8d2d9296d5556cc9904312d612f4aaa869b05d654dc231859135e15556cc9955516d2521457b8fb117ee6ba4a8b98352f5e2f2c4b193d3208637144b58d9719c225745718fb3283e4ec4c2b95b3204a31f46439a23314a5e1468589691dfa2df4666989d20fe3e7cc1d9282af0b12f417e93972f093bf64b388b50da63bf43e99b252f994096d8484bd04be118ca7a83cb009e) (q (ReplayFast.packedGroup 6 0x79c0f4998933322ed464384a724b6410ca4e91fd05d60f7412f96d3230e698c22292ed33dd496ec2291052ad6358c6ad8d0b19c22fdc63e8b69290a3efc92d92671f72324c4b3915524e641d493b95730ffa321cc22859d208625a40c193d3293a2514b779a551f7a2df4571957732f2492498f97af0e9a1d1c37c9a2329b24ac4ac38e8f1afa4a2ca1892a3253a50e4b599779179a3bec87a94ef32965a64b7f990cb537410c8f49a9b29393c5e8f490a318fa259c821896b07ba2da4a428fbf293a2fdc6708af731a2507c11380931f62324ca8b915524ce3ee493989691ab66a6c6858f17208652748f49a9b12d6259c4b488b507ba12f44b3896935ee1d3c7cd87d326ce1b4c484816508b6060c977990d29f24d049f98f4131e13c5e666907f1c76666c83a95d503ce2ed478b9277190e65e4ab998452f5e4414b50956b2562358cac38e8f1afa4a2c4a29a551f222b8cd4892a3263e4a743a6874728725364be096b2b53725ac1ee84bd353639cc7f251e9a3d225ac4b39043214625a445a9a3307ba12f422d82eb3312431c3fe859d12c61ac44b48945348a3e8c9ab90f5333a6a4444b873d275a1cec3a4826128c21004a14840aa3d3356c8f4907f19c2259cd19915518fa324c5fb8b69290a2bdc7d89517306a5ebcb508ccd309e33b4681904312d60f74cbb8c87308a44147ce8e8f1f7e2f2c4b1916524ca3ee493998a524ee4a0425e90a305d62ed4a4e941f12d24f4c6e291752086428ca4e896b097a116c7c991fd05d60f0c058974d3016506c0c1842b1e5a5c24091804525ca60cc95f51759a1655ac6b189451afa4a2ca1892a3253a50e4b59917515c638f4cb49a3f26e947a64b582eb128a259c8519a3312d6410c4b488b50fa64d9c36991e9270a5ad46b7915517ee31f45b494851f7e2f2c4b1916524ca3ee4649927315ee3ec4a8b98352f5e5a84c528ce1293a1d3c7cd948f24ee5d7ca0f8d5b1b8a41bcaea8bb5190e61149589281288652744b39043030625a445a86d30fa647a43a78f9b08b602c41e1974d1e59510e6858f552b0e2b8cae29443212a55aa796ce3531e15ad64b486d312c62044b5a91b310b6217c4388f2d241d68ce85190433466527287ac89b26ad68ce4b5818307ba12f40279415079668ccd848e3b05d647f471a9691331254dcc0584a706ae0c6487a81611cd6693ca8c5651a17e4082851d0a32ca225acaa8904312ce1ff4d2c9241176a356c4b4816509b2137c63e83dd097a060c9e98b69293a3384113961d12d65274ccd82270b3a0bac82184bd08b6060c70e91c2ac3b35bcb0e990d1f7609846c297d720e668ac98f57d78e9e1d347cd96fea147356c4b5904309ca342cd2c907f19c233345fb8c7d16d252147df9241176a496c9338fb92ca2324c4b3915524e641d493b95732aa24f4c6e2949d15ee507c1138e351f6265e45df97af2d42613c6768d032b0e3a3c8518f650b223d645718fb32fae48ac6439845220a55ac6b18d7d251650c4951929d28725f04b5950a392d60bac8219241293a666c049822702ca136426f83dd097a116c0c190a312d6410c4b3965105d64904a4e999b044e136426f9551097a116c0c18e1d2385428eb7a990d1cce428c96581e730ce52f4c95820f218e129c33190eb24121a6c97b943b35ae6b147fb8ead338938764b48811270a25ac82198671c3a667442d885d10de215c43890ab35ca1acc8d15651a08649040c19651039e088ca1d565192d60bac821924107ba594412f9a63097a57fc26c84df08b644a4a6898e9228d5346a688f32a28f10444ba59ef92d2410c1ee91852ca221dc40882eb04be698ca4e8165030622d4a1d99ef2366596c8a34e1d92d60f7470e92cb03ce52f4c1c992ab4b349044b5904309ca136426f955112ce5274d2c8f5b044e3d947ac816520860f7425e845b0306666c71a8ee500926bf479d81e72d9e6be4d475afd9e5e6bf4cb74f5b8126059425e904308b6060c1758f5b2d0a6bf4a70524192c625ac4b3924112d2410c27295510b3a4104959914d293a3becc0181831d9e1834d639b3b358a043c807524192d6410c2728d0b20fe33844b3924122aa60046668c7d19262fdc5b4948515ee3ec4a8b98352f5e5a84c278ced1a06561c6ad8e8f1f7e2f2c4b1916524ca3ee4939907524ee3d74aa893d31b8a4c4cc2b8c87308a4414ab58d631afa4a2c5be943126a24a8c94e94392d662ed4bbc5977b0ae2ed45df524192d6490482189632aa2600ca4e859d1df665da920c96b12c660046ad8ccd05d641fc5fb8c7d16d252145e59165208613946859551097a060c9e9949d19c22bdca0f95371f626654a8b9051306a2b8c7d997af248248ac8fb9a1919da340cac38e8f1ab625ac82184e51a1641fc6709801199a2fdc63e8b69290a3efc5e5896322ca49947dc8fb12a2e60d4bd7948120ea49dcab9955120a22b8ca4e941f27a637145da91752d6660ec882956b1ac635f494594312546604c94e54619136225c4b488b512c61ac49c294612ba61b1c83197130ada4c1431199a0b2ef0bac25e804f079638d4d82953732ee03fc08699c12ec9600683f8ce112ce60048aa8bf718fa2da4a428fbf1796258c8b292651f72324c939904312d6696457b8fb12a2e60d4bd796a1314a49dca4e941f09ca1f4c685955127a637147aa8ae31f66) (ReplayFast.packedGroup 6 0x116c0fa996d0306470cd3e57d5a37a6a94bea96f51e7e4342d93c9672b526c9c9619aab1c554cc6821896b29461a64a4e896326620bacd939989218e43ac331996d12d60bac34c860923223ea4bb3552f8d3225a42f79217121218244a297232322541431b952f2c8644f2998c96b05d62fdc821896b2946258c9988af72db655445be8b853632545cc1a97af293a4ffc2728d0b09b2137c8b28bcb08b61a646e28ce121724b0c6ad99cb199a41fcad483ab1c6a2ed45df98572b6641d493b957336125a346768d032b0e6b34a51956d12d16b366b79acd15c66c4cb598c8920164414ab595c51b06182421f8e8731ea4cdc7d49614b61312f4d84953720aa3cbace5c9692946258caa895050d3224243049723221a54bcc7a99cb227942e685c896b2086528c26c84df097a116ca9b93010c1210fcd8898f4a1732ed46ad896b2086139468590b920fe3384666896722aa2fdca51896326622bdcb6d955116fa2e14d8c9517306a5ebc63e8c932d42613c6768d032b0e3a3c9ff948120ea49dcab9916517963714a4e8bbf30ae321cc2291052ad6358c6be9acd251664b4571950aa0ab116c0c58161361542e64b394a312d223042f7955112c6541434c87d312121b4c85c90550a3e50747d7854f2195542ed89950b254538ae4b192c31c556aae4b592df1e5e6aac0af90c7041e198c8755b13b2926c4a998c6b12661528ea5181652146410c4b583dd097a5274113809325860bacad4999b25be6c3c797820f32564b2c33190c7297a43ac90492f73319528e4b590432146116c25e949d12c6528c73f84df323d528e4b19165179625ac82181832146112422d9a5d128a527401e97511a164f1c25e8b69290a4f4c6e28bf719c22bdc9a88fb11ab65deca8b915730ae5ebcad98bb52ef25acc6449a233152528cd099a03323e324c80592b12e36561c6768e8f24f655ccab88d5b208625ac22d90a334ba342c6708bf716d2521457b8fb12a2e4f4c4b18183089225149a8977b22ae5ebca4e93c730ae56cc8b28bcb097a2ed4bbc96b31912688cc5494a33426402cb8d8ced24f655cc95895871d1e647cd01803d2ea2371414f8f9b250e527482190a3089225aca519a03054e116cd2e89630306684c4b4803d1eaa242475c8fdd261e25ac25e82eb33120c841969525331a624439f5287999a441483f82eb23fa55aca298d63250e57146be94311ade4a8cb4a929caae331fcab88bb51ab625a4a4e941f12c645945e58d0b007a4f4c5b48bf719c23d54d518ae32e6e5d5cab58d631afa4a2ca188b7d292d55c6666910520fe0bac8fe956b3312358c2538d7d2ae24a2c8508e749cff410c4a2859d1df600f42248183035239fc8d7845b34ba251425e9493336a0bbcd039b552cf9514e6c190e12a425eb473383bb0112514ccc054a392d6410c26c84df17ee2da4a428af71f62545c9e9845b214669744b18183089225149a8977b22ae5ebca4e93c730ae56cc8b28bcb097a2ed4bbc96b31912688cc548d5b007a5d446858dc519c210f4a518c7f22425b2c94b95732562561cd7a8ccd20fe0bac8a88cd519d25104649955912d612f485190430306527401e84492ea2137c26c9af505d610f4a5191512882116cd2e8d0b18fe2fdc4b1916516d24d449e98bcb176a5de4b598af71f625decc2b8c8922424a5c67091052ad641fc66694852a2e455cbd79a232562561c6ad93c72b6662a4b65957312d242dc466971d0b225fb4736994ca88354dc1ad9440aab33a3c6b78d7b251633fcab595c5325a548495195592e856bd64b590a32086060ca4e803d08925d444b1896935ea324c484845b34ba3d546858bf727a62da457b8fb1128a4d44bbd985722ca2f2c1ee8bb52ef25acc64494852a2e455cbd79a23294631fc89092972562561c6ad93c72b6662a4b659573087a136426f941f1b8a0baca4f83ab29ae3dd4987832b1ade66348b7963523d255acae29521304a0eecb485af5a08610f426c84df08b6097c02783cb058e0b241679441358e3ccc1b4808935e9528e821843d17ee2da4a428af71f62545c9e9896b08b6428cd2e8963030611244a293512ef6455cbd7949d278e615cad9916517960f749618bb52ef25acc6449a233152356c01e97511a16371467091552946410c851915512d62da457b93d308b669740c18449128a4d44a4e8d5b007a5d446858f5525de35bc81298a4a947333483f82eb293e5c6493b8ced2ae6340cac38e8f2946116c0c1804f07965244bb454a3a0164414ab58d631afa4a2ca1892a3253a5a546b798a50b225fb4a519ac72dad5a566499155293a507c4b191651796410c0c193d317ee23345be929915c61644bf68e6d329962965fb8b69290a3ec4a8b977b22ae5ebc9e398572b66324cc3b98a512d6136426f941f12c645945e58dc519c241fc1d591f724ee2ed4c229573256247a4ac3956b2b8a360c6c290e12a4210747ab83bb2d2a5a027bad04309b2137c0c1845b293a4b0c25e8f7535f60f3cbcb94b703a6602c044945329c15c76ada92872aa2258c8b28bcb1b8a2fdc6b18d7d1b1e5c746c592a7254664e494e535195ee2df49a851e995c6258c8b28bcb16d22fdc670975716fa4a62851d04312d60f7425e8dc519c2259c63e90a323d23c5c4b48d5b116a6a6c68595d53536685c78b55d5999a41fc71d82eb2baa))) (q (ReplayFast.packedGroup 6 0x4b6c86b907326aa540481e5703ae064164d0a952b348163161739043030625a4b4884c929465274c628227012651e405883c3350e073472f9ac3243a4cc4092835b289242ec7409708b687528c4a09043293a25a4d6f81832946204c47c969109926d0ca7e885b240246cca5e96332e12073497d9a41911e585ca7b58c585ce6312ad5c9432a0a204cad594a72d824ca43bf95470b221ee4433886334825f2c39d5691a9465a44d70969112c6528ca4e9043128654144b488f9224e4c6cb9494e329d640d4821845b07ba38d4799815b2066060c7435035a06a4662b94c96729465a4434c894312d223e42f788c112c65414b94859f28324bfcce6919ea9c75a442f794a311f2527434c896332da198c87554ebab520114a7594e327c23d6281ac699206a2064cef86472a8d612e63e896719264554c2556cd899612f4b665691a9462504821896329465a44b2686b1244643d422d8e3aac9b528c4b488f92d22410c40c964d34ba6ad47209421293a5b943be877f075656a46e18b6926a24b0c7bc93e5358e3fac7d883e12b2a54ecb084fb1a94623e45fb8b69290a2bdc7d89517306a5ebca4e93c727a65decc2b95b3199a41d4670907f24ee410cb7b8449354a060ca169843050a4f6c6859adab56b528cd5a901cb4bb2fdc5b4948515ee3ec4a8b98352f5e5274b4893c727a6528c82196f726a25decc2b95b30306112401e9751354a35bc22d896322ca2f2c6709b01097a6974b2c9a031926647c6859877176a44145fb93d316d22bdc7d894a320865274b7b969126a25decc2b9aa5030612f41ee845b34ba1124d01969b18fe321ca429517306a5ebcd808c9330ee326cb2c8ae31d7225a440c876b2ff6258cc8188ab16fa6d1495893c72b6662a4b658d0b2b0e3d74a0f8bcb313a23ecc8f803d2ea235bc8b28ce120fe0eac8fe82eb1c6a4c3c5da98bf361a3b84a4b923f22de5d5c7d695b51aca35ec6bb928b1b22356c9528d8d224a42047e0977725526474a295105aef23334b59907f23fa0bac71a91f720ea52d493b910525623e74ab58f5d2b6a35ec94593db18fe356c6b18d771b2243846c5912521023f04bbb92a9254a4a8c770929ca1c30eac870952128a63d5cd2853db87560a9414f8f9b358e4f6ab4dc45b053e5a6cbc88f9b079e5d34d6399eaad235a44d8294a312c61ac4b149222b60b6c146e193df20fe33845fb93d316d22bdc7d894a32d224d44bbd9857290a545c8ab97af18fa3334d0c8ced1a06258c8b28bcb1f7e49947dc95b3190e4974c5496cb1a16561c7ae949d283e259cb7b9aa51ade426c5718b7d313a60ec882956b2b6a35ec945983d25464a745da9812b60b4f7cd5296f72d2241fc6708bf727a62da457b8fb129464d44bbd9857290a545c8ab97af18fa3334d0c8ced1a06258c8b28bcb1f7e49947dc95b3190e4974c5496cb1a16561c7ae896912ce35bca4e881916fa6c14c2291052ad656d46bd928b1ab6358c6bb8d9121362b8c5da9386a1371a6c2c887dd2136427ccaa5b0585d66a948218183116a0f7425e94a311f2116c4b19b0531ba54dc04a8f5f332a40ba9efc9692d22259ca51876b0fa61b4c9ef90b30b3e168495e88b52de66bdcca3871929cd4e1e924896722aa324c63e97792d6650e494e92a3254a363489290811f825ddca0f9386ad230b9ca4e839d2dee6a949958969294623e417383c32d2252740589043073a060c22d842b08722064d63964d3226656c0918045006a5334a639626adef410c4b194a32aa247bcb7b90f58d62488c87a8ecf0c1a6d644b456f7a94625a447c8d5b17ee2da4a428af71f62545cc1a97af35d24f4caa893512ef6615cad996f7199a41d4670907f24ee5274ade83ab208600f4a0f91ef1b866a946b7896322ca2f2ccef881905de1dfc3be964d1ef250849f28b7d358e3fac57191f7176a4c3cb8c915928ae33b4bc98d03220a4a047ce8e8f1af64a2c8069551072263b4c89500d9a16403412f83cb2c9e4712b7bd5512946410c8f796f712d156f6ade907f19c22fdc9e98b6915ee3ec4aa894a326a25decc2b94852a2e60d4bd78c7d199a68646768d0335d252046439a2331525b2c4b3904323de370cd528d6f0306116ca4e843d085210dc8aa97231a16561c7ae89691ab623e440c99df1d1e5934720877f0efa2df4d638d7b28423de494593e5201a097c02783cb1ee654dc163964f341a3914cca803531b55c8e82194a323de55441c183892d2225a447c881933be59343bf877d0f7e57347bc8f14ab7b410ca5191ef2b7a25a2d52d4a312c6250cd5294a312c6410c0c19723364e250cd808f4d119a25a447c9837287a1dfcca68f792ced6a9695a89689c776974b145b27a086528c4b1933112d15c8ea51896312d223e44b38943306e1dfc3be97d2a66355448f792b4a947528c34c93310b3a5c8a998c96b05d6410c99884bd29461a64a4e82270126666cd93896b1c6a4cc4049822705d6410c0b283dd097a116ca5186991c764cc4a4e896b0126089c0b284bd2086116ca51869909be13644b49aa5294617bc4b59331293a666c049822705d6410c0b284bd08b61a64cf89aab32de060cd855aa5a37a6a9470b996f1c365b640228f5921924cda71dce3b3312400cd5b8969218e12a42f788c121d63bfcbea896b26625274ccd822705d6059482183dd097a) (q (ReplayFast.packedGroup 6 0x441c7e8971f2eba17acb218637242d3a7e4b1822725be3a7ab5cc18312ce11244a292c307ba610c14193e52f46410cd7787f508b61a642f795051cd24644d6390cb2d723ea435988c9220e665c79d816129ca3cc47bf94b72e8a5d6c36f9059033e48b43a059979e5e3f443b097fb2ac64e7490b4fd192ce00f41d58ec71fa201ec7be9997239a3a9c19a58839ab6335492997ad0796620aca8c07b3385638682198e112d665444088feb336265427f5c9632e9e259c0c18449128a00f4027827d08be410cd0583ab2976535c99a91b720b23e8ca7891f322e25facd6398f10c1e05847d48feb00fe5394a9d9271022d53c62d094e529e14cd634c95b112ce0eaccc6807f266955feabc957ea36316743fc89450c1a183ca7287c0a7134e248d85951a08663844b589670fea00f440899511fea24acd6388cd087a4e2ccdd90f910ea501a7fac96725860eac01e81830dce1fd44b1999b1fea079ca618963097e0594113925f12ce63ecc6790bf292a43643a05951a086060c3fa9951200d633e22d82450492633ca365235928a6b44bc794e49e03225c39d86df1ef167e64b18bcb22ca67e2997c967116a16443ee9ad10eea1de47bc98b3265e5432b00c69b2c0239b47804e478b0a4572c6cc963097e059496f98d91d3e51b49688e47364158ee4b181e724be3c0ad0fc9670732687a764cb7d30263b245f08be32c765cdc33d9634aacb324c6cb8ca927165cdc6b79b34b267118c02399332b163ea47b751518c1e4572d18c6e7119a2044bc796a33462563c16894e522a246e4021934b24765d2a877cc9315ee5e4c877956524695fb634d904304f6118cc8d8591128a45c40b289632a82118c027869b2fda47cc8b88fa9030a3de40b090851e7a460aa51d3af0e820984b0d518d928a164434d860f2c0239b48c6549daf5a5712d38c5ed34e243aa732ce652379410e821949d29465a44264918b0d32250c11398c5264a0f7497e954712d20bbc3bf877d265223e42f799d532523d9432691271eb2024ca1094bf215a43aac62d4a323161a64b488943044e541482198c52dea0594264845b293a6434a7c8e2f012625a447c85ef224e3a1c0c598cf2a76666c7ac919921d661e485694be9d0f53e434c8e8725f252fe80d8f33331643aa717d4a31c5e462c3fe859d297d38bea4e9691350e410c21b904329461374a4e969108b61324717918b318a6434d708227012602c41e18e670231462ea518941231538be1148e2ea317528c821918b2d2247bcd00896703060594264845b044e38dc810910929324bf41779904a9331674a4e803d2086060cc62969102ca132422d949934fa47b41078e611cba414496a83ab23b947be821949d23de060cd5889692316259cb2c99532946206447c919705de5a44264942108b66adc049822702ca38fcd639107296e63c48858feb2cfa074ccb696bf328a65f4a7083bb02021644c3f8e8d23f61f12b2cd18b12ce6ac4a4e904325865a44049822703066314b7a81650992116ca5183dd2cb24b7cc86820f1d121324a7c8e3f220e69f4d7c9945325d47be82194a323de5a44113918b12ce060c0b284c908b65274d639107296e074ccef82ef0ed60eacae6996d2cfa66bc76183bb079a3b1497659dfb3be25a2d58d6910126089ca4e918b2086060c22d9ab10162664477b518ba94625a447c904303066314b48949d2316578c2ce906702ca116c1ee90cd0ffa59448205067a0ce1dfc3be91a505de23e40c181650992116c12f9185326657fcd318403264a58f4af494bd0bd640b479b942b0122547480c967f25b2406c1e497090822111c97651a58ffa4104b289325234a4c942ce941725b64e1447c96290846630cd2588cf119225dc79495e90bd66584ba5565191f2060c11384c9321a059422d965134fa4c7c7a086fd0df24882833c59d0ffa1f02af1d18b20865a44a5195e305d6419aaf1d6910992528c4b495e305de50843be877f044e23e4821818302ca116c40c8f791c7e6b1c88394b727ca68340e981012959419e26494210126089c0c1816508b638fcd639107296e442cb3e81d329c2040483394acabc7677c4b4518ba93a5a44d43904303066314b4884c908b6138c26e8383071210dc11394992212462ca1d52ed83064bb4af1943ab18b528cc629ae12946250ca4e94e912ce410cad4969131a26314a5189692a0a4c6c71595aaa9d36314a7494a2b18b6314720859d1c86259ca4e94a31286410cb4884c912d25b04d8087fd07565c0c01e84493402060c409816508b658a4d96961725ba404488991af30ba3a14d0791ccb603259c01e84491286060cd80827d294e1dfc3be912d07563de4b0b93349c87528cc628e41128625a43fe8e4328e65f4a720d691293a6344821845b044e528c4a1818312d2204c47c8e41012613244668e3f221642fcaf356c1a946250c4b4881311f2527482191ef294e5b04b62885b297225a4a518943208647bcb608865294e1dfc3be9712a973259c01e83ab0efa1dfc4a188f9087a3de49a4964320b252e49be94feb18b528c4a098c4ae07410c0c19691044e5942c62d8c5293a6a1cb4858c5b18a410c0c194a312d2204c47c949d23de5b0442d970312d2410ca5191ef2d822194434885b1232243c21498c53686060c40988f92d225274b4c95e90d8e52f42f595e52e12) (ReplayFast.packedGroup 6 0x2b8c92c93d316fa2e14bcf9517306a5ebcc938ccd331a612c63e8c9322aa6ba4939907512c635bc95c8dc522ca2f2c685930932925decc2b8c87308a3354677965d24fa561c940940b208643bc4a29a9912c65e8c3fa9597358e0f7495c8d831b0a106cbeb874105d612f43c7952d0f8264bc7588e32a8175714ab597ff312e5acc5da97789d6f2bdc63e8dc5199a324c91c94392ffe55ac75b92a3176a490acc6d04321de649c6668c9322aa4f4c5be894535322b8c92c8b852f3e6ba493990752a2e60d4bd797a335de1fd47809ac712c6565c1ee81831ade507c95c8dc522ca2f2c68583ab331a1124a058bb5053e2efc7cd985727a25eb48a6968d24f22bdcd8999492ae65acc8fb900b19aa33bcb2e95872b8a55acbff929916d20bac25e967525ee54b2d5dcbf730ad4e06a7293811e6158264b189172c1148e6a0f8af7176a48e2cd1c04f12c6089ccd18ff192c605947f859a3b346258cd5d8165097e118c0bf81e7322d43be87792c33362258a961d0ef25864eec3048b69290a3ef4a8b946b030a4f4c30790430c1a53945be8bcd12c62514cf18c7f12ce631c64987f534866bbca499ad92e8a1f045718f7915ee3ecc66692b31eca1b7ca0f82272cf23b1c5fb8fab176a5204c518c872d1a3b2483a900b19ae5ffc677965d24fa5c146e29b4f09920594c4f959b2f6e4edcd5e994f00926a02c4fd4b7208e4edcc4f5abba5a26b3c79753bba1de258c82192c333c612fc0b289452f3a4edc1139abd119a0124b1d904321de258c0b288cd33c612fc9db999b25a24eec79754c1b336530274bc3ab33363cbc74b9abaa1df43bc307860d20863c14877860d20866b6496190ef0c122da4a428fbd2a2e4f4c5be8ae324925dec8ab818512ce410cc118dc522ca31fc6668bb521166d24be0846335a6013c5e59491258643bc3048fbd16d25214a8b93d316fa2b8c924977b22ae259c5da908b369231fc8b297791f8e6864643804f318e520483a83ab283e1834821860f29ca00f4c118dc5128a365c68587f535de524ccf690cb34de2bdc7638f7f24723f345fb90592e02448cb709a4d31055f0666698c7290241d45da941f15c6183430794e50c122da40c28b7d27a6251464987f535de524ccf68f7915ee3b1c36f97c12fc62fdcb599a19296a3354677965d24fa5c14bff97373026329cb478edb17964edc113967b22fd5c1668589451b2e6842877d2c3128a410c87785910d365c14c7b9a6126fa39b4359954134da68a42d787d10b5a3d8486588a1115a53dca34939d297a23fc31a5ad9928a6b62877d04325862514877979d2ac61d8448489452ff65c7cba293032eba1e1c2f59208a1df259c1d590ef007a4b0c4a2904333c66634937804f08c652ec94a94911f9a448cc7882492dc2228440d881d2a723c549be9a3d2a7649d2937d04312ce4b0c4a2998d27a62df45719259170a5e7c5da8bbf2a2e65e4a0f8ccd21de608c6e28d9718fe631c6499abf30de2da4924908b24de41d476d8ccd16fa49645c2979f2a2e2ed4cbc8b6924922efc8459b492d42613c6858bf7229a3f1457b8c872f82628ccff9737322b3354bff8cef2cba49f4d084edb9db66452cc6c07f1d8e663473450efa0864b0ccf18945229a43bcad7890918fe259cc638bf715c649649e98b7d170a5e7ca8b99492ef6455cbd794813362615c6439a2331522f2c231804f22ce507c57b817f007a608c6e291651b2e342c1d594bb34e654ec6ad8bb52a5e6144cf2807b1fae2da4c12998d26fa456494d91152322335cc1099b324a6590c98655af88c6013c0bf818112ce00f41d594bb34e654ec03d8fd7331a56bc0c991911fa23ea40ad9abca1df31fc4b392c3128a4534c739043304637148b299e31b2e342c3fa97cd30de6afc46688c9119e2da487787612ac63ffcb8f9131122e1984bae91ff2c8622047af8e7704c21e6c322825d23225a2c03d998ca1df324c5be941f15ee2fdc57193d32a22321c64d98c724b22e14bcf951732925dec8ab97af29025a84c548181199a5a345da90ef19aa33bcb2e927d34225ffcc098bcb02ca12fcccd968b25a24eea961d04333c6259c96198e108b60f740c19843009e3a7c4b3984304fa11244a2803d2086535c44d860d0c1e5394d0585912a86543ca8a8f790e565582d05d843128a6b1c027896704fa112401e8183341652ec99a93c52d8668eca9d4e9f92c6059425f8227333e6b3c96f9916a9af060c4b38449128a610cd63827d007a116c99a94d6b087610c4a2904335de1fd474f843d11363de4306860f1efe1dd4cf99348b61f258c11384bf02ca060c22d9b0f25be021c0469917217a53ca9a4d05926913a7ec218967030611244a2803d08b610f499a9ac729af4f9473491911f52441c9e2c96707564f14a6b5843b1c2060c4b38449128a410c1ee9aef0fea4b0c22d984305063a7c7659a909d3f3c0474f89670306410cc1183dd0892610c4a29aef007a116c9f297a32d725d44d6399971e760584a5b81d303a25d6ca838e6b2b62259c224803d07ba0eacd0d998d20da01fcd9e98f130ba0b5c8e6575b8fea259c73491f30b4254e486594e50dbe3dfcbad874120b23b1c7f4599792ce0f742249843050654ec9618f2f2d72060c4a293e52086608c01e845b358e665cad891af1fa21d84bad97cf1fc1665e9f291911f52)))) (q (q (ReplayFast.packedGroup 6 0x565c1ee9a9905e61fd4058845b073a2514d8c9051352216842cf93811e023cecb21919f358e4afc7af94db32a23df2d48d05101620e748c792d52d266b1cd485b19b126259c4b190432b2e0f74d4c82f30162116c1ce8fa90306441c8849b190b42167c2c8868527023df479d96432a1a4afad8ccccd31266a644b190432b2e507c5be91650d622bdcb6d8b853632545cc1a8bcb200a612c4b38c7d17ee060c7d4845b220e44249e89823176a2efcc2b8c87308a3354677965d1b8a45546498f6924ca49ac939907524f24f4c1ee82f3016235bc1ce8945352247cc9f2869915c6389c5b4998d24865eb47ce8fad1eba356cae2550d9ebe6542d48d0430fea116c3078f01246a3ce489c8f7d257e4bdc0b099c2b1276a644b190433126565aa43d487352143be3fa86df0e896a66d4c894521de410ca86904333e243bc9b5894535de5f4aa86d9e33362089c3fa9aef2f92666c9db8165357a439c02492d1294654343069a298c1e4e02a86d50d0b423d8437f9a28b3e3060cd4c8227128a43bc9c2904302ca66c4cf8845b358e50ecc7d92f903aa42fc3fa992735de678c78084bf07ba57b4c8694f9329e528c130992f1e82021c80497d70e761dd417785ed1126233c86d91e1361e6124324989ab61f6c3c8de8e9132e6431caf459f79ab667dad4cd043128a43bcd779a9926d65f4ad4cd0ef20862514d4c8ae324b24f4c5be8b852f3e545cc1a896325723714c938ccd35de507c8b28f69179649949c28d0b27fe365cbe4986f1192233c5b498f924922bdcbbd8fc333f22f547e392692b6641d4d0c9043128a258cc8a846327fe013cacb929529224ec4a7a83cb2dbe12f412f8f771c9669cad0ccc7d34322fdc9e98ae324b22e14bcf8b6924925dec5ea941f1f863f1c63e8c87199a6274c1d8cd519de597493e9a112ffe2ed491e5295807a410c87794bb252a6bbcd4c96bb02fe54349a292750b424df29ffdac72086258cacb8183322a118c877894535de4ffc21e8429229667240e880351f52532c731948d2fd5452e027914b079612f412f8f77210e0224be353ffa1de410c4a29a9915c649649e98b7d170a5e7ca8b983517ee5ebc9ff9915282a6b1c4b1959707ba060c2319927199a4ae4d77804f22ca2f2c68598d323fa31f4a40907521062da4924977b357668648fb91b115ee48e4c1d8cd519de597493e958724fe55acce481d11f360b4c1168225296e0b544ba9b3d2d064de2ab5d59707ba634c63e941f331a55ac6b78dc5079612f412f8f771ab60224a4e598da7a65ffc5da923ca1071a64a8290cb0c124e0484199b3233d64568779043128a6bbcc8a936b2fa56456a0f90ef20862514d4c93d316fa258c95c8dc5324e6bbc8aa93851a1664546b7998d283e43bc821894535322b8c92c93d316fa2e14bcf9517306a258c95c8dc5324e3334d7791551926565c8b28bcb1a16060c26c89dd08b66b1c5fb93ff2f5e49cc83a8429266e2da4924977b30ae5a348fb984519aa33bcb2e927d2b0e49fc8d88af7247256d4821894512c6565ccc691b115ee342c8779a9915c649649e98b7d170a5e7ca8b983517ee5ebcc938ccd030613644ee845b266e2da4924977b30ae5a34649915527fe49cc83a9165179647dcc228cd519de49f4b2e958724fe10a4d6384df283e4ae46e2803d235e5d445da9299203556d663e94392ffe55acada8d7b251664b4951910703a200d47d494cb2b4206a2951cb69199a45549e892a3176a490ac8acd972f922324467986f16d263e45fb8ae324b22e14bcf9517306a4924bbd99f9199a2f2c5ea896322ca2bdc7e18fc72d1a324c7b4926524d249cc83a980725226452c7cdaef0fea258c2ce98f9282e15cc35887752d5a3de49029a6120ad4a465718c93252146c68d8914ca0375ffcab58d6f07560bac80d8d5b2b8a5484bd683bb22020aac8f151af807a2514877904335de441c0e891af1f52532cad0d2d51cc652362d09380a66f410c877894535de6a64acb86990c12541499b948d21964e047d495a11ebe52dc0e981cf033e068c9578121024e6cf4ca7598da1de410c4a29a992f4665d45fb93d316fa43bc821894535322b8c92c8b852f3e5e8ccc68f8f16d24924bbd8d97283e545cc1a896325723714c938ccd22aa324c8b28bcb1a166ba4bd7927320ea625cc938ccd19264554d4c8ae324b22e14bcf9ae924e641d4a8b98352f5e3e3c5b492491b2e258c95c8dc535de45945e58d0b176a2efcc2b968d23ee611466a8cef2cba49f4d0897ff25322bdc2ce98f931921dd43858f791ec25432c4bcc7d3096615c643984519aa33bcb2e927d34225ffcc4b96b3176a5de27c7c6091f1e1684993598d97ee356c82190ef324e3334649915527a62df44a29a9915c649645c2979f35d249cc83a9517306a5ebc6b78963257237148b28bcb1a16663463e984b26122da4924977b30ae321cc228cd519de597493e95872502502c8779043128a6a64571925927a62df45c2979f2a2e60d4bd79927199a6634c258c9322aa6ba4939907518fa4c245b492492ef6615c643984519aa33bc93e965d2502342cac38e8f1ade35ec94597a335de1fd47809ac7283e258c95c916517964e146c18d8527aa559c8d597d71d7e4ebc75b88cf0b3a505cd308976a8175714ab597ff312e5acc5da9778a61343bc82189453532) (q (ReplayFast.packedGroup 6 0x64f47be57f1a1964b547e994aea27300f42ce89451d9e3bec8658fd322715b6ec1a90433126678cd4c894533365b6c99797f12e164b4474b978f0b221a6c8219a9f2fd6183c4488e6d29ca694a74bd0433126678cc1a8165044e2514b6d932f33366a64b8592d10b225e3cbf8869b097e1fd4d4f97eb0c1e39b4a7287cb0b5a3db4d2993b71d2e01fc72c518d8b22410c8c692349cb33964cc55a538b22410c3fa82f320721cec7bc826126de694c84b56db95ee5b6c9e99893128a2df45c2979f2a2e410ccf198353336089cd4c80b117ee059425f8c93073a33346b78ae31c4e6524cbd977b22ae5ebcb38896718fa612c45a948120ea6d0466698932086678cd4c983515c665ec5fb8af72db64f4c5be8b852f3e545cca4977b22ae5ebcb388c7d290241d4c2589671c4e02c4a0f84bf05e60e746b78d97304661bc6e28b692a22321cc228cd519de49f4d9597ad176a628ca1c8d5b36696cae45a8165128a62e4d1488a128466cac2cf9139030a4bdcd9098f0b6832f34da08c87308a3354677927d2d1a2ed46ad8ec8ad1b2284a118185357a653c02492d0ace3410cc4999e3353260d45fb8af72db64f4c4a28b7d170a5e7ca8b8ae332925dec8ab97af32f6389c05887f519260e746668d6f2e162ed4b38968d2b6641d4cff900110362074a9c9a99073a02c471390012f5a624c40e881b2086678cc1a8bf715ee5b6c9e9894516fa2e14bcf951715c66524bbd91572f5e33345da96712d1a65ecad990751926507cc378b69314652d466a8cef24fa608c6e2999b2e164b4401e8227097e35bc6cb96872086624ccf19a99306a2514c11999b2e164b4411380b102ca12fc17995d71036207476684e107063e8c85f90e720ee6d2cc3081272cb53b36d4c9043355a678aaebd893116a410ccf19a99306a666cb8592d1044e05943fa89453172508cd9590e72bad5a1e63f8d5b366a5cdcb4397471d9a183cc59937d1e06586c12e8fd4b3ff2f34d899145103620746ad953933fe624c82199e335320e744a287f5306a02c4713970b228a207440d999b25a2089c0b282f31f4642fc76590e736966af426d84e1070626d4c55959b3596411c0659672b3ff31fc64399ff19aa33bc93e8ec990323714571941f17ee365cc3797ad16d23b228a2d99b25a2089c0b284bf228a3a5c9db94b728466a84a02959b2e12627cc29826129bd3a5eccd92d1044e059425f8e97329d4006821989333c66a64c1a986f33365c2c96880b102ca12fc4a2839d2002136c270838d1c7e4edca5b942335425014d17959b29825c240f396cf30a54006821982333c660d4ccd9a992e164b4405889450fea0bcc8008ecb354e686cadf9a53283657bc1e393b71c7d596eb2d90289f471fd44a294a30e061c043e5877929ca3de47b0583592c660d4d22983512c64d5c30690430b3a2514767915d29ca3e8c34e999d2f363bec2b986b10fea6a641ce80b1240a6a64058896326ae18344a28ecf1f461674bcd8efb208615cc35887f533c60bcc1ce803d218245e47e980f301ee669ca579085340a432c7bf9381039a566c270838d20b254a4d0f520592ce22d49c09b152272567c97b91330c4247ecd3b803f240a61cc07b852d272224a448b8f5f1e123c2c81e897734563d2ac1ac963306a5fc682195410b221a6cc4987f5128a6a7cbc797f10c1e3de473694e521961b7c3e5934d0e823c9c2d687e1350a3db2c1acaf72db64f4cc49894516fa2e14bcf9517306a3da45e5896322ca499457199492ef667e4934941f2086608c6e28c93199a365cd4c8bf730de615c5b4968d2b66601c83a8cd519de49f4b138ccd2d1a33bc57b8ae3283e2df49e98b69313a389c0588dc5192625141ce8d6f1ab65eb4d9a943925226284c9c5627ac4e167cd14896718fe356cc9c562795ee5b6c9e99893128a2df45c2979f2a2e60d457199492ef667e46668bf730ae5a347b48bcb12c6459493292692b6641d4c378b69300e3354677927d3532389ca0f9043304637146498d6f1b2e356cb138963304637148b28bcb128a2df46cb88b522aa68a470992911d9a3b54d9a97473049589e63f993912cd5eb66c297ad106a20e40919626b2732b8c5be8ccd1ade4f4c5da9939366a4a7c6c18d8527aa107475f94572c4168a64a288b51c2668a445059dd8c126772823c03d02ca12fc179839d044e45e4b498e6722fe411c7be90af2cb63a749ee5acf87ca6b3a74bc165097e3a5aa5bd6bb357d38fed4c970b02ca410cc4999e3097e38fc74bd6bb02fe3a5c45055d7916a4524a51874d0df6575a71fc1652086678c25f9a9905e60e740588227333638fca5b804925a24524a7c994f2b3650cc1db8087348a69ea72ace551d8154160589a98ad7b554430486992d7a54142cf90cb2df9624ed4c989320861394cf14ec99d926cd2765cecb2f45624ec499a873531624ed4c904331261394cf15893a086258c4a2989335be25ac49195989e17258c78586b334d16b7ec4990433532258cd6f9b3312ce22d44b3839d12121d843e99af726e65e249879008b127258c8219a9931260a3c8ad9596b127410c4a2896331264ad4a4386e70fea233439d5893928a258c821989312ce6c64bd185910d3655043ee9ad11cda1a4c45a90f10eea3c1cc395b19b632258c821959735320bcc1ce932ab633624c4b389632086) (ReplayFast.packedGroup 6 0x59425f98352e3e22d4b46881d281d6ab68b2904333c66ab4d4c53b3b3ae4d3c9d9530fa61e4594d4c904333c660d4abd894526ae666e27089d509b65c2c058999b25a2576422a9abf305e1824306860f32563f8c0f394c130515766b85999b25a2389c11380b102ca12fcca7914902fe399caec94c131625e960c997a4a61f4d5cc498945007a60d44849a99073e5c2c82199e322ca12fcabd930f0162614480488b509c2275411381653336389c968968d103a439c45a86092e624432873d0e7030a183cca78fe308aa60a4c1794c103ce64aa873c8b502ca228c87387f529454d5ed4c904333c66ab48b2d83520865c7c4b191652e763de49ab5165b12660d48218963128a4594baa8966a2cb2f2c4b1916515c649649e991172f3e545cd358b7d32925deccfc93c73532410cc498e5717ee615cad98c9330ee62a48219893306a258c4a29754b15331fc64398a9007a0e7c058941f15ee60d4abd8dc522c624246b78d97176a61449879b1325c258d4b59971b2e6e49e466b8cef1a065af45b492a119fe3e747ae8e272a6667da886d10d0da61a642f798f51e9e146c90b9a850fc61c5a72bcb7d312660d482189632e3e395c4b19043312660d44a297549caf55e4c599893208660d44b1957919262b8cca493d324b2445cbcf8e5718fe321c64d8bcb22ca545cd35977b33f24f1cad9987731525e8cd4c803d073e02c4a0f8af72af625148b189091b2e2ed4c28930f362658d4bc9971b24f2558c86596fd16d22fdc5da8dc515c635bcb59973719ae33bc68192a119fe3e747ae8e272a664e32ab1c8c9119e55e43b098270fea558c48485a11ec2638cd30937d0f9a3ff48988f8b2606245c8ff9209107221044505755ae3e5d54abc881d3451528e80494a29caf4f4c72b5835a086678cd4c839d05e62514c1a939708c6668cd228963359e258cc7b822731b16916c499a990162691482195410b22118c4a283c5009e66c4da897ed12ce580486589670fba22d4aa08591128a384ca728f3134de638cd57930b0a3a1e549bf59a3b346207440d8819264a251474c859d306a118cd4c93972086678c17999333346207440d93251d3260d4a82896708c625142ce979b2086013ca488efb35324e5ccf182f30162389cb4998f12b76183c7bc9b3b1e7268ec79793b5214964ce4b184bf359e64ccb07999f25be6a9c16283912b163ea496e946725aa183c7bc949122ba52bc79999e723f5668ec4989451d32167482187f9353260d49cb839d33c6668c93a8efb12ce22d4d14903f295e4bdcd3b4e999d32207440d9539353260d4058904333c64c94cd88a17272e668c02783c508c62514179839d24ea259c7b79491303a0954be6860f1ef2539479c8571232650fc97b99c32bee57d40b090af08e65caabe6cf6f3532624c82199e3128a49d44b39385009e4e5c1ce9a612f9a4df478a88c90e4a233cd4e9a3b347202547af96089edf6a64c49904333c6251493a8967270a013c1e280b108c64e5c1ce96bb02fe3dbcc7397cd26fa1accc9f99b311921c94b04d60912ee1f3cd92916d20b200fca008fd4a4eb389c0589397007a5dacb5d817f26fa49d274cd0433126678cd4c9835272e668c713804f078a02c4231894505e60e7474c9893128a410ccf196bb2a9656ba74cd4912ed6259cd148f390b3e1de42b89193303a4bdc12a95f71d315dae231827b27625daac1ad835044e33348a290433126678cc1a8bf7128a4cbc571925927a62df45c2979f2a2e508c9928819176a65e4bd7984b12ce45546498c7d1ed2499c7dc927320ea5b6c2ce99dd16d249247e28c87308a3354677927d1b8a05943fa8ecf179a5de4da59a99306a508cc498819176a25145be9043228a4cbc57189672db61674cf199dd16d249249e98ecf179a5de46668bf724b22e14bcf951732f25ebcc259155192631f47b492671f7249cc83a8fc5190e611466a8cef24fa37146b78d970e9a1d1ca6c96b328725f243bc959f288a356cd9a57c9a64a207440d8165097e0e7486597c91ef25d2c79b96172c7600fc8a98fd4b697528c85f852d21ce6d2c9c981d129b25d7cb598d5b2ac93b3e821989333c66a644a2859d25b6207440d9385116a1fd4179839d1d9e3becd3a95832e8e432ca728891295e6c54bdc93ad25ee18a4313939534d269dc85f8ecb36960e440e7946309c2074c7599059233569de2b986b10b3a02c4d3b5423b12645144b388b52086251499796db0b3a60d40b299e3097e6a64179839d34522284a118f39295e061497b9b2131724d1c9689463005e44cc77d82271ca962e6c498945269a45144b39043116a384c45096db0b3a62e48a887cf119e4e14cf1983534524b6c4bb88ff0ef2567ca11961b24da0984440917b0df25ce4804517ba2f614b498a5145adb6410c8a2918d10366a7c91d8f78a31b624c4a2934d2086678cd4c9835228a4634bc796db348a1a6c2ce87f505e60e74c7b97f9353e48ec11397eb0c1e3de435a8e6d1c8e3dfc79e86df20721f443f0905928064edc4bb910931b223fcd38828721f246e2a82d0432a0a44e28a2c03d2db61674c1a81652086624ccf184bf353225143fa839d0162089cccd970b1c4e4b448a2881b22726af401e852f0b8a5fc2d5edabd276e1184c59873b295e098497b8fd3215e518c10f8e66b57b6af4a7c80450216))) (q (ReplayFast.packedGroup 6 0x43528f9d1f312be2594c4999b112ba25148b988112a825d3c2c896fd04f60e64d4f97ab0c1e3de473690172d5241648dc82d1119a43bacd8c963336247cec49895d12ca1a6c2c8917312be65d473697eab1272594821895ea2e745ccc49895d23e65bf41ee895f08b6608cabe8f30b12725a4c49982312bd624e4af896512ba624c4b191f31e6245ccb7e89610d3623e44a0816510321ddc3fa8591345a5e3cc7b9069269a504c3e587d120763c4c7b690eb0a9652f4c85947531a9608e4b0904312c9624e4b091f33126608c4b45893b1262582c85c9651ef2642a92ad4e50fea1f028f9c96912ca25148f9896112ba49548b9895d05d6257c4b289610d365544b7e83991fe24144a5d99e308c609ec8b8816130d941464ae96fd12c247cc1cc90509fe3257c4b18165044e45cc25f8ff12dfa0e648f9896112ca55444ae970b346a4b7cadf8245353e5c1c96880871cc941464b2895f0d365e3c2c89a9f0fea4144aa098f70c1e3de47d48e6d29ca432c7bf90390f9641649db87e10fa24424883930324523db28f9c96112ca410c4af555192c225944af90432aa225748f9860d0c1e68948f9948912c2257cb7e970b073245cc4b2896302ca089c25f895d05d6410c1c6970725a2497cceb847b33a24b7a968c9650c1e18344af904329ca25742c887f522e63fc4b7e970b25a25aec4b199b102ca089c25f869b329e4edcbf58e6d20721cec7bc826126de4bac84b51f3aaa225844ae89650d3616448f9548992d25bf44ae955112c225944af904324aa5224bdd96bb267a118cc8d85912f563ea488399c6a67b257c8b9955112c225744b2904324aa1394bdd96fd07322594307860d2d7625744af904324aa4cf4b7e9541071a1fd42c89051246a53947bc90cb31c64d34cce8fa91cda1b7c81c92030fc21f443a093b720b225dc88491b911fe503487c57bb92c26a7c4ae525592ca4954bdd95b7353d671e4af846320a263dc1c88fa9338e63c2c49c9652086257a8b9d17312c1678e2c8895ca2e745cc4b299e312d145ce4b2895f2086258299ec80326795bf64ae896112ce5bf44b29a9f128a183c8b956fd92ca410c4af522985ce48a28b9d78f22e568d69689a349e631ddc49f97baa3eb47d44b251a192d61ddc49f882523414cf6359933ca3eb47d44b452358b226a7c3079234a2e716448b956a9ad523cc2c8dc27b32355e3ebc78964a3eb25148fa96fd312645944089a9920865e044b388b51c2622843079aaf23b616144a28e133179476e8ed94e5202e4dbc4b182272e7d6abe2d385a9355e51f2bc0d89322ca5e04bf698932dfa410cd4c91f504f60e748b2966734615fb6b7e9a992fda47d2bc0c8cd2f0147d64a291652dfa1a6c82199750b2239b48fa56fdb53202c4c49916510222514b7e98b320866344c2d89091c4e6a648728967073e00f413d94872b1e553cbce81850c1e3de4cb1973d0a9e56c4ab79970a90f23348b258b3a2ca410cc68985b1c4e624ccf19a99119a1b9ccba89450ec21fd4c599487337e404c90d8383012a6aa2c68d0433126678cd4c9165073a634478c93a912ce00f413d93970722521c46686e72d46563cb3453979e326a641ce989322ca389c82199e331a24e5c9d48967007a09ec8db8811128a5bf42ce82f32cc25014b7096b7236a69e412295b1043a087c77d92df3636679c9668f33231e5e740c292f530bd5986c49916510222514b30518f82b24e5c96f82cd059609ec9db888b231e3ea4cc891c7237605fc15e821525764d4a9d4c59d128a410c9d499e305e65fd440888b5330e4dac9c28e1322a23de43e794af25b64c444bb92f7122a46cc9c490590c4a547c19a4f19a2ca624c82198d127526a641ce97f533c6204478c90e5119a1b9c4b399312f0641ccac7803d290e22ccaa89a49337e16748ae94e5071a3c9ca8a91b520b248bc96d947eb1a3389cc688e27044e6a64058839d31264594821983521ca2334aa889672b1e5e7401e818532ea0e0c1c690bf1d4246d48bf8e389c4f389cc49916512c62044821957f21a95fd640888ad118e5e0a713da991c4e410ccf197f52762259cbb596bb2b5d5fd6d4c8e27073a624c8b289632e9e204482190e5119a259cac7803d306a5544bce860f071a5394bfa91d3236a41649a595a729e25d1a9d8d89321ca4592c1ad04322ca1b9c46699e3290e1fd439d5165a2ca60d4b839042a2cb4594cd898352762259c821989312c62514baa53b1a2ca66c49d859e7b3ce4d3ca318e53237d4ec6d4c80b112c64ec44a2859d1df61ac4821857322ca1fe4c1a973b3532624cc58955d334d4ec6c1a904312c62514d4c916504f6678c05883c52762646cabc84db09c2013c231825f2d9a5d341638f3305960b340ad90dd082e100aabcd043306a678cabc9a99272e648479d817f226e1d84b8f982731354596821983522ca259cb8f930f0c1a503a987d043306a45944b38945312622d4b8f88a1103a503a8b2c9452086624ccf19a9922ca4c3c25f81650162089c1cf803d27666ab4abd970b1fe24b44c1a971f12126afc0c286090c1a183c7bc994f1fc6153cc14999b1032123cb4698ef280a0254d91937b259a1a041209322b57f138426d84bf02ca02c4113839f007a4eccb858ff125a26afcaf69149329e0e34733968b31623a44bd2557ba086624ccf18ff1044e) (q (ReplayFast.packedGroup 2 0x5bf4cba4e6d92ba259434d8e6d2fd55bf64b296fd12ba468482198932f1e1644d4f860f29ca1fd4af95a9fb53e2572b7ed89312be5bf48d0827d0892680a8d0d043234245ca8fad1f512bd410e4b089652086257ac49c96112d225744b29173128a1644c4999b12e9e47cc86a860f24a943568b989651022) (ReplayFast.packedGroup 0 0x4b091f512ba39b42c889649cdb257c73691732086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800840000044000000000000000009000a000000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800840000044000000000000000009000a000000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800840000044000000000000000009000a000000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 85, 87, 100, 103, 174, 178, 202, 207, 219, 235] 0x8000800840000044000000000000000009000a000000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
