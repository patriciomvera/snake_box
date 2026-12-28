import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1161a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c668cb)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x116a2b)) (.fork (leaf 0x11518f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10d19b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a433829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb255d2b8)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10614b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6565234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1111a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1111f5)) (.fork (leaf 0x15629451883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11218d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc56831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1161ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16a2744a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc05792f0)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11b806)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235462855)) (.fork (leaf 0xe618c29833) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x111195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d639c71863)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10f18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4d62234)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x10815f) (leaf 0xb2d5e2ba)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x114a27)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x110a1f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11318d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11d88a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23344684d)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5d64234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11a804)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11218f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4581300)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xee19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422644b889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134a194c73d159d0c961df84cc84c3123c130418f831e3d42191c18f1e9d0c864b68ad6863f138426a431d8b9e161218dcef3087a3bd218ccad3107e2e4441e418f9e96063c7a6431796920dc2189c6fd0df6059a188c8af115a059a0e0c1c1159503ae07580f702d50c16438887315c90b6616c8ad2860729a45388ae485f72004179c7e510c50bbe1fd8b3707f90bb656b88fb173223d2174cd63040a3592173c8651722218a047c08f159e16ec56b42db899e2b6216cc80105af1f0c41f42d582d60b1c3ef886a80d70fdc1ff806b087205a2143cacb02ba11fc0db427f850e09fa169c15d084d0b4656c86ed14a228e2167c8fb171e23e20ddc1bb15950b363ab82c68597219c5c6886a858f21d4437816a858b207450c886285870f2415fc4f509950a8e48182a2857b0e141b582bb86160c340b242a982522354151c90702d509fe13f816485432b3c27a808d03e90a7e089811502d10a6e5308a5109a50a66449889702cd04a6468812911a90a5e18182ff02c90a4616e82e302d10a2e7b68f7c83b7076c6e2427b83b6370a13ac1db1b8109ce0ed8dbe84e3076c6de419b83363372137c19b19b509b60cd8cd884d7066c66b4269833633520afc15f199d099e0af8ccc84cb057c665426382be332212fc15f198d05860b08cb084b70584657424d82c232b2124c161195508de0b08ca88463002c650422f83da3122116c1ed188d08a60f68c44844f07b46214221839e309a0eec1dd182d08560ee8c1483c3078460441f183c2301a0d5cbf903e206ac5f5420b83e22f9a103cac10ce9080e562856883f72b042a641ef9586096a0f1c1091591076e6dc80011b7506de0db8aca83a326644cd8166807f2b4c157803f056d06b62dc8ad682c332940b88ca682bf330c662815f0d120584567415f82be2b2a0ceccb3163a32d20cdccd10312334a0cbc5df15a103966488c8f18c62c5a068cc7901ca31ea005c00b191631e463d8195001607a40f68c8b01a230e46248c5b001607b40e78c8b01a232346388c7318c6315c62381fb186d06566268b15189d034663d8c79185e2c2c618400b840603440f68c4b03d230f40f18c2d03ba30740cd8197033a06b40e8819500163dec7bc8bac8017002c5dd4195832a2f220e8c1d117a506b60d68be0833b06745f84197832e30020cdc1db181d03460f681e9039e07740f08c5f18c231346278c49187230ec6178c311852305c60481ef0356066c5f48beb17ca2f640688bd683df2fe45f98bf501ea07ba101c1ed03d2073c63a8c7718c607cc62d8c49187607ee6138c1f160e30820f9cc63189a2c4462741f183e22f540b68bd683e3066c5ec41ef8c462b220f6cc3f02e631020f4c1cf03c630aa0e7c1e903da073c0d5819b17f62ff45fa8be917d62f945ec80c117ad07b60f08c0a83d3077460c41e383c607840ed8c0c83c7077460d41e19806000c60241dd982205bc60941db832e073c5ff4197833a065c5f7419d835a06745ef41ad83a206b45e841d183a2076c7bc8f771755076e0058bb883a306545e341cf832e06ac5f64197833a065c5ee419d835a06745e741ad835a073c7bb8f751751073e0058bb6835b06545e241ab832e066c5ed4197833a065c5e6419d833a06ac7ba8f73174d06ae0058bb4833b06545e1419b832e2f2c0cd819d1ee23dbc5d1419d80162ec20cdc195177d065e0cb819b1ee63dc45d2419b80162eca0cbcbc1032b2b0c5de400b957e2eba004c00916b2002a0c8c00916ae002a0c7c00916aa002a0c6c00916a6002a0c5c0091696002a003c0091662002a002c00515ea001a0c4c00515e6001a0b9c00515e2001a001c00515de001a000c00115da000a0b8c00115d6000a0b7c00115d2000a0b6c00115ce000a0b5cac515822b820b4cac3157e2b7a0b3cac1158a2b720b2cabf15862b6a0b1c00b157a00220a7c00b157600220a6c00b157200220a2c00b156a00220a0cab1001504fe557800a827b28ac005413b92f2002a09cc977001504de3fe800682631fec003412b8ff2001a094c7f7000d04763fa800682071ee400140ff8f6e000a07ec7af001503e634e800681ef1a6c00340f38d2e001a078c693000d03be332800281db172c00340eb8b8e001a073c57f000d037e2be800681bb15ec00340db8af2001a06cc577000d035e2ba800681ab15cc00340d38a7a000a068c5390005030629b8002817f001c29a8004817b001c29980048177001c29880048173001c29780048167001c2968004814b001c29580048147000c29480008143000c2938000813f000c2928000813b000c29180008137000c29080008133000c28f8000812f146400440958a020022049c493001102461d78008810b0eb4004408384d6001203fc269000901e6132800480ef098c002407584620002039c22f000101c6116800080df05bc002406b82da0012034c1410001019e09f800080cb027c0024063812a0012030c0930009017e03b800080bb01d4000405b80d6001202cc069000900fe03280048067018c002402b80be0012014c05d0009009e02c8004804b00ac000402380520002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x89c2488da2844f11d46d84215842a09b40568cbb04c9085622d8ce48417082c1358263049232e2105c45b19c507c6113844b08be08540f8820b08ed14ee75283871d4514e64b48ad686a7073c1a9414382e2060c0ab81428a6f05bc2c58584814f05c41de8147028501ee0b780a7011a01ea1eac16f07a90ce656c84e106710e2e21d838a8467000411e83bb046514d64ad896912ce0e4c1b843598baa0d62299c1cf0f510b0e1618ad88a63183c5b0861489a72b3438c8b630e2d05d60c4843b02a607140a48174899f2b642698b49099d0426084810c8a5f134c56c44cb89962b6226ac4d515b114b639d8ace8a571cdc56745298e2a2b32293c7131599149638c8acc8a471ce4567452180021eea0c6c18d1459145e00287fe8323064428b451f8ef22b4228ec1730b99146e47d8ad68a3323d456b450f91fa2b5a285c0010465141e0c5897a8a0b211c5694503908a2b4a280c17102850abe0b7807a855b0abc569402d82da00b20dec1bd159508ae1568ad2837306e4565406d800601b20fcc1f9159d07de0fb8ace800f001c11541fd83fa2b3a15bc2b715a50ad615a8ad285630ac456944ff907e2b4a27dc191155913e64218ad289ef23e456b44f191e62b5a275ca3b15b113a651f8ad88013002455944e7946e2b62272c7111599138e5208ad889a328f456c44cd94722b62083c107159104160828ac8894b133456c44438c7a2b22167c2cf15ad10fe0b78584849b190456442298c6e2b220f0c0090a39065621f844315c502b612680ad193203946478c911936193463d8c7f18d207846268197189d02b6252822918f631e40ca822918f2129405681e118d63144113844b08be08540f8847704162f8c57d8be4832b318c634819503c102b662680ad189d13165688b7b0ef112fe05b80b502c912de3c0859b0c2112d65658151038a0702256cac9043a013c08244ab9a221b5468943c387860592085c10b159111de23b8bf6845308a4641435786ae3d02254c3571e7d12961148c8488bf117c611444b889630ca02dcad30076016c15844a3959a166424d449d90822b4a24dcacd0e8a1c5209eca1113ea04f443442e59c560b9471644999ac61d246b24497959a1d0c3378718892b39fc4848e8081072b4c15780830561124e00281688923367c0e78d9c891f35c46b98d631aca355c5978d4e890f38ac43b8e2c85670acc569448582ba10ba241cad3056e2be415944818576135a23ecacf03fa07d421780630721015e02b85651591102e163840b02d506fe0df8aca88f7073c3cb879915962b242448055036d0afe0ad8159159e1e5c565423186de2cf41b4422d920a24045724225912a2264110c2bf15b107ce121843907f507b612384e107ed07a6242817b08b9073e56881cf044a1e7c56541cf8f462b220cecad301ba039c41e419b8d761af40b341618d6e1abc0b3415f959a1c645b8871481c719b438840d1959e1a043a187368017067423d819b02be07746608161045a088400581cf03d207b46508c8f194631340f980d1189e324461085f281a3309c61d80d1189e31346488c8f185e30c40718619159103466248c37188e317463880d1190d08861108c5704620394636422d846203941168c711912002c651447b88b633a20ceccfb19f211ec0ce8cea88f7077465e826704de096e22d8ce683bb096c23d8229191207741168c7288f7327c1148c8318f231ec64e8c911632323a114c1dd18de31b40f981e18356314a0eec1ab044231620d5c22908f611f40ee81e108ee06aa23ec45f184911ee2258c3488ef11dc5648bf30aca2fd223bcbf300ae2fd223acdab000e36b2239cde5000a379a1d2cdf3074a37cc1428df4874b2b4c4048df486430c845648eaf074a3ac2190ceaf06423ac2238cf11071a3c4a1abc3571e7a138c79d435786ae2b62233cf5d03223d7a117cf6500123d9a116c22118ba08bc22581e918710886116846708be0882233c44b186d117e60f8acd1842167a22dccdf0d7e2b4222bcad71bae1fbc6ec41f583ea2b3a227c6730e21113656581c9009206ea225cc2f011e30c2224cc8f1922111e32f865b02d510ce7128e391c7638ac7168e1f1686385a20fc5410c1910660b5817302d1102e3e48846880324f449b8ae487e71d143a182c687e3000413e83f087cf21e41f343f1847a08ca1f6cef308963bd21f3c87f02d50f761ce83d287ab228c2c7858487a7205c40e836a87970ecc3ac8304876b1c3c56643b38eba1d8416343b185fa0bd40b443af89a22b621d6cad914e6263451b43a1930a261c0b3439d900a0e14569439b8c8e05aa1cbc15b03e90e5640a881b02cd0e4e0558ac880af159c02b8aca872310e421d8168871b11c45028ad2871705241774365887605241fd4363887605241fe435f88622c84215435d959e055410481f686b7358c1078d6486b3163c30643579e763cf45294355963e06f21a9c5d115421de21a7c311146d0d2e47b8ad6869326444c78166868b345c69643438b561ce2086c10d15910c7e1dc831e867f23f45b388fa867b2b2c0e08b2103750cee792818d1e4d0ce61df84d4866f3bcc77a89cd139e05aa087cac9043a043a19ac10f15910cce0b587c911b104265648b09021106b61b68b4506d1023e04781ad15910cc67278e64865b3aec0c58ebc86473d1c191432b968e)) (q (ReplayFast.packedGroup 6 0x82e3a4820a8d8f1644272408989ea135a03ec08900f91b0e04781f48d833bb42e0864f0d6f0c6c77d46af8f7e1482354cee71df1149e6b187511ac90d0e2558cff0a81082e566852716de14a20d5cacf058e0fcc1a140e58356039410543e987d210ba352ce0b1c3d1a7e68881cd1a25190643a86408d3b13f427a84ea885710ac59c842e849f092c55f824e8d37096c13746999a72350234bc9990d251a566b187551ac91a4e3e185208d23122c565468f851e0a240b2468d90ce2e2c434468b8aba219a344c04903711a1e771831b0b763bac77d864e8cff3a8c4a08ea48cf7371c1258dc88c9710dc32546799ac61d7c6b244eb89a22e8427546778e8219da309cacf0e86184a33bc74715c919d673b8e8a80fb01f415746739d163a6a337c39f1591199e0b781648ccb014c2fa4663858e05ac3ef886c8c732b5c5b385af0c7119861c0836a8caf3b6c32aceeb1df5194e3f68a1910d9194678d848b1e39193e2b2845f031e159c12d832304dd192e21a8ae28c931d140b5464786de2cfc1b546418c822e2c2af8a1f10d1190e24e8b8709f119062af8a1f10cd18fe2c8843e81e303c4269463d8cde139231dc43508f210ba291c7450b5e148a31ccad7054605ac3ef850e8c6f163421f462d959e19f43a1852c86670aa41518599066518a6151816b0f92235a0f4c46503d1189e3e78a5f11a118962d9843e8c4724fc2a4859b0f1a183230dc88511022b922fec5fd159d02be05780b102c918660ec81d70b95184e340852c8c1f287400441a983462c6c0d446098d621ab40b3417f82fe0592303c6a90d4a059a1dec3bd077605921e8c99d07a22b62301c2b1166a0ad2300c16b058e1f8443645ff8ce2149a205c40b15a503b62cc852901da23522fec5ab0e8a0f0e1948b750a450f060e7851e86ab2b2c1aa81ba843f0f041e14217842e087c57145fb8476142a2fac031016205e4016431f863e2b622f8c1d903ae05922f7cad3006a177a2f6c23f0a1517ae11e8165028e0f1c0eb85e582ae14020d0c3cf079a05920cfc19f164a06822f0c1c5039205a22efcad3048e11bc15645db878e173e27084d6807700ec0e481a48b9b178421f45cb85260a540b245c99312171e3f285208497092c3e88ad284eb3b2c75382748b8b3a0c74a43a5874a39d22e1ce591ce915ce72c8e6e8ae338c47234227844e386a2b6ce071c3511d67038e2088af11d422b455b9ad235f22accd691b05155e22d8d528aa334f46a9454f9a7a356220cc4191a5908de11b8d088a9b33bc6844547846e340a2a0ccef1a051246239855b1d0911ce1d285591ce10e961d285571cb50e9613885511c9109c613284911c65099611384731c39089e1d2822704ca09c46e743a5874a3822113c541044e153c6ca45418a7e15346bf453f8a7a151c6b5453d88b615046aa445b88b614fc69f445b883214f4697441984d2116c68c4269846e09a4682423784be08dc67843a98a720ea217ac2fd10fa221c17a8418863b22bc2c6816f0dde16cc18e451592e215c2238ca850cf1119e553856c86af2a9433b42518a2a09420d5c1ab0ae5082e0d58c7f041611c464b425f8356097c2338c8086770cec1ab4569867615a22b2c5650ad117067788f008b7f3bbc78045bd9de23bfa2ddceef1dfd16e67688ee08b6f3b4476f45b19d3e0cb22d3ce7d1d21169673d8e908b4739f474745a19cf63a3a2cece4f1ccd164e7138e3c8b1738a471e45859c4e38fa2c1ce291c7d16061398e1283b736240ed457f9b16076a2becd611ae915ee6af8d748af335846bb45779a6a3522005c00b1a4915d60058d228ae731fc12f41ab8ae606ac62a457398a231aa117cf55045d09be7a9822e84cf3d547ac425b9ea63d62056c0ad1a1908560568d0a801702b40058d0e83bb085467940ad8ae6096c1378267015a077465f4573842a33da2b7c21519e908be7ab822e831f3d240c743579e720d5a2b4cf3706ad12a679a84a88acf3ccc254433b9e1e0cea2b2cf0d067511de785847688bf3c2423b444b9e0a117a196cead089509ee755827a86433aa419683211d690cb61968ec08ab739b42acce570aaf39142a8ce2f09233864239c3a51c0909ce6ea827284db374c136426b9ba209aa22bcdcd04c90e9613883a508e6372c22b8dda88e711cc6f443a5874a37da0edcd9b03b5098e6cc82628493365c12444759b26089a138c54f04e211d46c884911b4111d623a8dae8a9f35ec2a6cd670a8f35442a0cd3b0a7f34ac29ecd1508b73404134c23719d9097e64a820a846f11c422d826904be32dc649823688b7116c670447198fa119e6288c6683e32f940f8428b97c607c2117c28b045e119c7b1422f845e3daa145c28b08e2119c7b04471845e3da219dc33b1e4611c478c433b86763cb223bc4771e4211c478b447786763caa22fc45f1e3e11c478a445f86763ca2225c44b06423ae2225c32d1d8909ee13d83211d6d09ee1968ec284eb09d41908eb284eb0cb475f427384e609d422b8de284eb11cc6f84273874a37fa136c26d04e6115c6f0427388e637ba136c3a51bf909ae135826d08ae377a136c4731bd909ae1d28dfa84cb099413584571bb909ae2398dea84cb0e946fc41db83b609942488da884cb11d46db426384f6098c2488da684c711d46da424984ea09242488da4849311d46d9422784e6) (q (ReplayFast.packedGroup 6 0x91c01f483999d6153468d8d1d0d3e33f42a04837870e2b4a413c279104d20c607b816a8ae73a1c74484951cd615ca3f7c7ef15ad1f363f68ad68cff1f3433f47e395ae0a8c0b587e30a1d20be1c18ae2904f0df41b945b99df211da2bece3505ca178a2bcc57d0af2358c6b28d5b1a9e2cbc6a645b794be2b32196c32d0b7109ae19685b6849309241354215842a347a3b0c0ad1a4116e63b085b884e71d8476e426d84da19ec1398e14904b09b470847f784da383a13dce9d04f513f656b8a8309fa2b3a348ca250d211e4656687908f9702843fb409f813e1f2a36dc0a313320e54125852081db03b456642ff85120bfc36d480b927e202a3f4c0a10fd119a63348acc900f2254403473b83061cea411c3bb0db51a5e40686968b9322b42e447778dce16442e6448589ea1212353c0a30d4d02a602780a88d2b0f3434a41d591520752384c87d0762221c3bb4131823a04c438487028c87190c56946038c062b4a2a6c56f0a992086564808b02151b3637086cc903f208440f81668d9f280c367481d94a2134240cc6e90999202e2cd880a90271514281480b8f9e297c46d466b8cd6139219fc33f15ad11ae74d827a85a32b644cd82d0886b11ac21a83fe89d72b6444a8a510dc613aa404c89510111fa604e88930fd21fda0b0cacb0daa1f940b044fb94ba13ea404c1d1100d19a633487430a49201e52887a78dc61e9a1e2c3c5078e05922edc5cf0bb60f140b247c1959a1f0427246cd8b221b321bac39f06e91a9e04f809b0d4d0436564810b15fe043229dc53b0b6d1ffe7018e0a815302a40bc803084d309a420c83450d3e33f23fecad709291fee564810b16020cd23b2ce8706431d9474b8320824304843268ac88de31bcc37881668ff3324464781210e6a2b22339ce770ce609ea3fbc3a10f8e14823face2d1c560be43f9c48715a51fc67158b431c5917162e282748fd73b6435b47db903e066a3eccad10a3e13140e7879915962b2402a81068faf20141c689f4858b1fb416247d594c22b320aac43b02aa10aa3e9c6e10b6a18da3e8c5d70b1a1b8436647cb853218fa3e0cb8107690a16142880915a504be325812f026a0e423decacf1a9a12643ddcd571ad9195e22f87610cad0d6e3c185e085d30d6c1748ae28f73109c03f842e892f2b343c684968f6f229445481668d9b22a42da843e88f70afc23d4695860e08ec13b86cc832b045c08c8195053d123e6b9848f1a9a355a293c5270d2a05aa3dacd630e9a359202dc08300b605a23d9ce8b1df63a6c775827b0f631d8476d47af8b2e05aa3d6c47f085d1ea60828b0d020d1bd637a87a794ee290a025c04b02111e963c0859b0c191e8e3748a5114851e7e52884e48f171fa429041f9959e07f458481f8837b2b2c0de8aff037d1e2610e81b68f0b052c0d2477f8efe1e140d1478383c6018408245e39c2e38d471b84871c0615b20eac5e30c49074e6888d1303a607540b4439b8c8a0e6a3bdc11702322b8a192cad909c20c92389cee30b7615940c7864f1dd63bec22f856706462a7438947799596054c0e281bc8eef06240b546c19276251c572468794a21c2a33fc70911a50a2e14586c083bb194467f8acb19d61a7c0ee8d071a35193e14586868b630a2c327453b8a7616c213ac67f0a7609d2225c28b08950c8629d83208adf19442b744578cf6115a135c67b04d514fe32881f10a7e360a136c67b04d9160633d8580842b194410a476b8ca2077211bc1f10ca208da056c65101590996328867b03e20992113c1f10ca219ec11345578ca207c42ab453d8ca207c429e447383e219ec328847284e307c4328867b04e2391a2a3c1f10ca2151a3b3c1f10ca214fc6be44198ca207c420c42698ca207c4134425f8ca207c412f40e58ca207c4072445b8ca207c422d8d588aef002c2bb43a58ca219ec0f883a48acb0a2c2b2433b85160cea2b4c28b0ad111de145847688bf0a2c22f45b98cfe16e22dbc67f0b6d09ee29d827a865b14ec750832c8ecb19fc76647618cfe3b3a3afc5d50bb2059a3aec94709f51d662ea85d903a1056e0ad85008eaf05740fe475582ce1cf43a9c7c311a11d462478d371a811d3e4fb89fb15c91d363b1875f02d51d2e56686dd0e8a057a39fc8d3170e235239ec8a11146059a39dc47f02b206da17ace2b05ea38b22cfc59f15991ce613e828302c91cde56c86f514ee139a39acc910c9a323a399c95b12411cae1728e1f0e3b380470546b785163bb435b85c10ad2117c38cc18f0ace0c8c38947179002201c0b347158a262b6454d8ad08aeb27f44fa400b8ca215d4005869f19f9002e10a800a8cff3b1c1e88ec88ca332cc0a58cb485173c7432886f883e319fc0f8854b051519fe569828b008207c229dc53b0cfe2b4a389cf5b045d1c462558cea808f011c017802c8917122c23f89f48b132b342c4849a8d4f1a9c0b345238a462b3a018c031005913ae56c8a7709d51c3e569888b13f21412385c24b0b362342384cb6111b11c0e098811d11a505860b08aca88872b2432285ab08851c06017804500591bee23f845c8df3287c56545ff959a1d0c2ff449d95a6281424e46f78daa2b2c0ae886b10da015c24581b68db708fc36646d5943e158c43146cf893a047427f40f789ca03dc294463d959a1e3431e46cd84b2142a365c03500591b2607380df0c15) (ReplayFast.packedGroup 6 0x258e4be8a1916fe15d228bc2a30cc605ac1638b8b0f92145a2f3caa30bce258c4d641a38422068a2a9c0a905750ece0eb8912859b0ecc166446788ce154a4d6c927101e24823bbca5d14b22b922d9c167045316cc3bb416195922b2c0b0856312ce08a24d5c98d153629cc3d149a78ada15c24d2c7c30f152686569838505591ea63d48ac890332b64528881890bb0e5442e444f959a297c227478d9ac6245c6b2463d959a1e3431e85c581da05aa239c6ab15a107c60f884731cd612542e2461b9c56186c71647dd8fba1aba4cecad11536131249ac3ff07f61f5449a498995a2097c46146f38de626224cbc08f0c7d1b6667e86d91595265606e86109327166c071ca5f01c5262e4a2892b06d5171e1ca85c6931316d441e497f8a8a212236cc5470db125ae2e885dd12d5257e4a2892b06d9171e3e389850b8d254e3e385c68b7316ec3d885b88c4f166c31344ff927e1f3c27f47e18a7616ea2e6c58f0b6617323b0c91702d11c4619d84a90ec11b661a2871104d11b5e44887e08b733bac76b8efb1dce16e438c44438dae1b640b5424d817a02ec1cd824d16ba110a4a3c81f12be24820b0c39502c1102e3218545081505864b381608ddb24644a386108c0318040b540438dda1bbc3aa402f805e010a492c2270ae1248e06b860a921f1d143a1862890d321a45ae886c91db21f40b547eb92a62b42276cad909b213b426a4761831e0c8c34d467b8ace0c8a328cad909b213bc297449189b213745714269921e23b41344275924a1faa0f8c92311da243c3b082750cf607c432884911d291c4e49287128517249414546b7924a1ada327c9250c9d16c649285b08ae3248c2b8453f91da243c29f459d92461672198c923066108de4768236844f23b448782268aaf23b448785568a7b23b4487853c88e7248c48788ed0ec211ca138c8ed1246243c138454791da151a3b3c8ed121e1d9a20cc8ed121e1062072c8ed01c90d16487834488b7243c476845a8aef243c2bb400b921e002c69a8d4a874b248c48788ed0ec20e920c7c925031d0c8e492832292f7248c7254979921e34ca4bbc90f1a6125d64918e4c92e7022c0fb48fd925e2b4c47e82b6925f24fc2a5860c8f970e543e54627927e189a3f0c817125d18063f0860116ba21a24a4cad30f0212dc4a4853090bb259c2b088628d93057c42e411d8d920a8c0b5811d11ad0f2e1ff840309a90b361e582cd0609010e021802c92e32b6426a8b2d094925be54084f092db17441cd861692d72b241cf836892d303dc154496186820ab24aec129122925661b58b1306e523f64a288fc92af04a4075495388fe1acc56549518dd613124a7c20503ed19263a18648929b022c083494b8b361e0456985d10736185425b89498082251e4a282ac8a03051c280485d8a52134c3ea885c91130354444493d806a137a49bc3f7126b052c27246d592ce1b52499c4bf06d124be4958aa30bba1cca132c90f124623b41328571125209c238cc9250ad21c622acc559049124b6569846f045524a63f88e16924b3d0c27e8f449247390456b88991c85247e6ae848e92372b344378875058e165448a89198c222d6c30a466f832e174433781ac922f1d241068ace833b2b4c0ce80e71726140a075c705096e183406e80ea8d731ae40be8aca922b139407585289227051c2f248d5912224ac46a49118f922372487cd270dd634a23a8cacf1a9e356c3a8490d95b2138418084a4864b2b6428883010649232e56c88cb0995242e093810692130e1447a46579d16195a0c0c7b11dd505fe0c0817e9203156c22b48ff848e13841ff48fd8082183247dcd630412359247cc37116820dba47bc39f01560db247ac39f01560dc2479c3950d1906160c288ed989a065c627487b9a86355c43d46eb8dd62b42475c7f71c45237649f859b119d195e235865691a70e04055836e90232034408816691972d3c1d7425f8dca1b9c0b3418584be039439a8c7a8307060c0c282ba905f0de441748c395a21e0426248bd9c560ec471644339c7210cc7158e2d10fe382c43e87b5116709246b68d80916338ac3848e2c80df01bc0b444e389c6139a455c3b903d922a623a857c9147015c1648862913f052421d83f49063126c418489d828e0fda447c59b111d09263b0824888af1d8422b42638ec2098a2bfc7610afd076e3b081da84cb1d8413242278ec2089a138c76104e1226e27083b907fd223e52888d089c72e0c271488b90521482444c52909ca182c06b80ea87a72014569830106fa0f4a26fc0b7009e00b226dc4db09be2102443c4df03211a666b8848f09321a623a6c74d1599220e56b8a7f0b6a13c243fce2b110e38b243dcd6f1a6e154243cc4091dc521760a583f690b302e405e862890af083c0fe47e395ae0a8c3f185af059d08a62d982288f5f1ebc15447918f22139233fc9030cfd21563488a1905a51fee04587fa8a6f16a429b485389120b4a428c65d0a8a182a3b0cd8f0f223632056c761015a213468340ad815a347a426cd111a2633fc5958cfc90972b343748a510b36052c3c084e48cc30c0433048478ba22b22422c6b315a1210e3f2856102cd095612a850a85a713d416946eb8dd62b32420c1cb038e2b8a41fc9830626290a41ec58f087d1466572874714b214a2278cad709e22e5c28c483b96f227d201fcad306fa)))) (q (q (ReplayFast.packedGroup 6 0x142456984950d223c0c04b851306f20ba46b689b11c16387c4bd8ed3077211bc1d98977139a3cc463181850fe21544480856d13aa0ed43758935080a10dc43c850b042e210401f85cd067a259c0cd839500ae0bca34dca210506297c2e3816f0dce1ce40d0869b09c925ee2cd8781159e171c37385d50c7e023c10745c78d76171c0cd4979959e087415049778942212c1fb43b588f22c841dc8acf09ea142404b85130fc2133c43c87d509b212441fa8217029607f410283b486f32b4c1bc8371010a0ad24bac0bb014a1eba336cd791c062b4c5688ad7092a3c0c2898ceb0ed602b400586f3159a1e042cd83bb0dba126463d80e50a9a1acc56587f109121a7c70b89cb0dae351c6a18e930af23574247826713a61fdc71185831a6e153c2198d6d0b3a26c47058e1f12ea1bcc289866d0fca066a4bac3b908de24d4364836510f21d0c17a89c70d7a20243f046f38baa1bca4b5cad308de24b40498a288fc30c6c769895312d6168c3f0496b86363cc42b2818f045e19ec22f8efb1dd61ec42358e8b1cd239da4abc2bb04611bfe37f89568aff02640cd431792560c5a126c24d159109b62bf826c83b7076c13645818afe1602133c1db0b01063e0c7826684b7063c12d459d92ea16724a9c9751cc5249e4ba8e60842b08544bc40ad815a25e2131cd8704c5234e68e89768c7b04a431e40eb8dfe03aa41fca9b107d102e2058ad29143065c4b540439706010a446c9d115a1217640289c890b327d456848119126254a337c5dd0cdd1f2e05f8858813f026404f46db81421b6a3c7c3b702f6119437d43bb8f962b421d9c3c7076506462848190833b281456840dd81ba067217fc3bb05fd1cee39d8aca8d2f228434b42078296081a0f7c7ef03dd1a6e0a5815a8caf00dc08a81c9009201b222bc78f08ad191e73b865687db0d241f645c1869220422b3c30111a5156e493873280972b2408a804a88a314e427b444786020e0432343ed8d761af440840f38c16216422340f181e603c2191c88d0a0d094e129850a84eb1a3432980570a720412138c95f04930a0c13a403f9c462b245678d4f18f63a4c631869f1c0633ac04b85091af23604219824912ea382c2ce8e1f0ab625ec73185a30a7639a47498e0315a63c0c73b8e8b08d61ec477586b70b823b5c2b28321031e3a1c34d8e730646397472f85671ca6117c01f885d1df60e641f6845105d21fe413840e381c62b32510c1d703b21ce249ec5b50c7d17360b785cd02ca09d4564490982f205dc0b247678ece115a47bc279070a24245a488f68fd31fa40cd427582f224f20f8c1f104e911462288ef2929b2b24090894c937735e44d8469b8d363d6c38a822e92bf0c344dd438783ea018c0fe4317870e0c5c4af49bb85760f141d948fd91fa0aca4a3cd6d0ab121761808a208f7f289c43d46df9cd239ca0b0cacb15921e740b046858f7e235a29fc53f049114ae56786850dbe14aa384c7ed10b9156e6318ad30e1223ec2ad4811902226940b344fb927e280427d48278546202a1a2c3450a9d1e3e69b876689f71e3c27d47118602209a2e9c45f08961c42236c92b0ba6251a1f0c45f08d9069e1ed83e1034b069c57b81a483bb07744bb4839907225da3aac6bd03a21aec5bf893f10961d5427089ba93ab38dc4bd499593fa1aec35e881113a91f2e2e8879913a1083e1e0815f03ee083c1028ae28cdb2b343c0859b14be1b743e0815f0cda265435e87cb033528b64da89a9138119e656c81d113dd15f63d8864e8ab738d42be82f508ae19e42ad4a138c96284a515c11914530ee4248806a944f27ac6b64a25870a0ae22e2cacd0252010c07b85c494472b2c67f869f04c928861be837094371ce43654a1585ee05a2509c49107fd28366488127191d12a64c1857488db0cec225818f0952099c191822e87ff0ffc58d83f887131e5450242138faa1384468419188da13741c482130321282e1e383c50d1e17d2489c1771225282635d819b10221a4a502cb7f0a3d27d65bf89d093e720f40b349ef95b22a6c40c45198a322b324f5c4991a9d0fee1fd845693cf358c6b2876184121d821d9c1770765279610e810493c7358c6b287b5041a082424940ef81de13924f0c46b0f621ada0d1c1c7034527161398eea8407015c10149958baa20f438f851e910338ac4408e2c87f716ac2ad43f587f62d3c1fa48a9878a0fc2384cceb11521c2422b80bb017a156c22482690aa11c265698ceb115238d422b8e2b1c5a156c38485510ff209a2476ce2b1c5a21fc47648a99c0622a4569460d932a18323f8cceb159633fc34f89c48bc725ec3f885e293bb387c4e349d795361a444c188050ae927561d089c0826704cc09749d39b0a098a4e8c6dd0f02147a4e6cad3007a26824e5cd1b12ed272614289a0938f38d44bd49c58a820d12205c93f081527065bf89f492c720144b1445188a23bd24dfc5a71d1614ec23584528b6338e42d089750a7639842dd8e770b6126f61a28d42937715d44fa838d07ed16ae1a28550849b16ac12649b989520c8a4dbce3512f63972221cd111a26074c0b984428b631ecc2d849b38d662b4232ac7b11e6219524d8cd81049126be1a28d431aad26b66318ac918f21cd42ab46559dd63bec22f8718856b2b4c15b8afd0569114e2dd87b10caa16c2228c45108a605a2205c2c70815) (q (ReplayFast.packedGroup 6 0x209471145ff83b201ea2f3c59b0f0203da247cacf0cfa1d0c24745b7858e198c2af868c86532d9c1944375897e0dd22c4c597120e236a2bac6dd0c92134a2b8c59b0f021f022a9c54f0f7d146e3e3878a84df1b74324871a84b7096c13744a38f0a1392247c32916ce18b222ac7bd136110ce49f85430f49101e20d84150995100e5a884a4880309e41ba43ed959a1b943c0899287ab17d415e43b5930a20421b3c0e50a810ad6711820f9c72249a0f8c301022f0df44ac40f585760882076c0ab0aa60daa071cacd0dca038a06cc9c713aa21fc2b687b5120100fe22a803e812f380407a403f8d222b4401f80d907722b340f88acf09ea025c25083ff080e1ba42608a51100a144c3c0859b12ee1f5c3ac875507aa0f04361409783e2353c01f8117090e201470b8acd1af2036404b8e0115a22b5c24a86911e06144c675876b015a002c69b8d450af2099c2c986bd0d662b2c67f869f1a0e272c3a88d4113a6355c3fb8e231c72167407682290bce066c1f68e930fca3b8c434887510de1ed46b689b11c16387c4e387e081db00fc08b84871c2e025c7008d7919d61dac056800b01b207c45678d371a8a15e4133859315a21acc565869f19fe341c4e5875113a61fdc7118e390b3a1af46a78acd15ae12547818c7b01ca1fc443d89b11c16387c4e389530b463cc427a880516920ee476984950a2624fc3c0859b0dae0ad4749853b041e0ffc49a87d509c20e3407b80ed08150be63f2869685b339e4745420f863621e42dd8565031e08bc33d845f1df63bac3d8846b1d1639a473b41f1807e045c4028acd01b20ee404b8ad10d222b5c28986dd03e2128452887a713320ffc21e89db033616d42c8863f0ed2128c07b8517058e1a3406a864283e32b44566803f15ae24fc2cd86f303e2084c3e1819a83e3144c5688acd0d660eec63d80e50fe22b2c34f811715ae1b5c7498cff0de600fc49f8f310932121c4028e171af22d2406c83b9012e380424a8f0307fe100c43c82db0d72066c00087c30fca14844ed82d90a9607c456483b303d607640b284df06a212fc25641f199d61dac056800b1a0e272c6a3857904ce164c6a18d5d091e274c3fb8e231c72167418d8ed31a9a1ef44d88e0b1c3e271c4a985a30a7616ec2b2818f045e19ec22f8efb1dd61ec42358e8b1cf2397c2b8856d120234dc2a8411795a212243598aca81eb11d424389c681b300fc5688ad703e1025e01f8ad115ae0be456b8ad1007e2d242848691012e144c08b8385159a297c4ca86b304521b9c2c88acb15922c842448479015620142ba80d9159e13d410e80f5041e1da44d484e4841f18fc2ad808f06e20e64107878085f31acc5658489100a2c8435e8acd08de0ee45a486910a2624fc4bb87810b3613ec17c8acd0b361e0449f88050de61b740cd86c9126a1f943e183f30e8a1d0c21e8a090a2e276c4bf42f9959e13d41d982b50d9224d420283f105ee2b242e882290a3e066c3d087e505f10d1e202893485f30b3443442f7959e09240b282f183b225e215ac6eb04be0b6c3e18212844f245c4b98ace81b320142c886e714be1f3c4fe85b50bfe18fc3b7876902be13942c487410e8e0fcc4cf868d0a2e035406c8849031a10044b2820994fa183a0f8c7cf13fa1a4449f8acd0f02166c52f880b132a1acc2ea86e70c6e2b2c07b88e311ca122415182e70a8a036c4028848822f1f3c348893f0d7a265405085d50b1e16dc46d8903159a1e043d284b704be151448a41158226045c08a8a2a83332d8c46b40f5959e13d42e385910dce1ae4510869b03ea1da44cb4093920e146a01fcad315a22b5c04b8513007e065c566850916920d841a382b50d662b2c59081f1159e13d407a86eb0972127c02f81d703321e043598acb159e0f0459080930b36000412a850b0336101431f83ff011e057c4bd81f704120bdc2e6419982ca008433640f59c0600fc6bc8ceb0ed602b45688ad7159a1acc67f8d0715961a7c4e58d4715a62c8424481f10ea2274c3fb800b0af2099c70b8e230b06353c35d8361068e0ad41b38e930b361e0424a86911e06089c56986b315962c840f88acf09ea1ae41b08347056a024c28480970a2608740fa80f501160cf42f081c9038e0bc44bd896b033228a2113cac918f2259c39a822901ca066c2e383950fe21f946a1887b10d2218c1dc846f1a6e355c4d8887d01b60be44bb89cd0866382c3da8c630b3a387c11389d5076919b623782ac8b9b08340b441f18d72144c37983bb0336171c5648001016a02dc0b283b908de029c0a3849f07ed00fe7018ad315a22b5c24a86911e06144c675876b015a002c6bc866d159e353c27a8acd0f02166c69b8d450af2099c36b8e930d721acc5658cff1642122434f8d071c2e272c3a88d4113a6355c3fb8e230b0610cc2ce803f050a2cf4510869b1da60ee423783b312ee1ce479884cf02de25e43ea84e103362b2463c8e530fca259c39a80e5124e21a443187f10b461c0c06d855110f614ec3da8901136215b47058e1f13aa0ed472e87f505f239e42b8822b1d16170c01e846b1d0e318c3d8832103e100fe7018d7919d61dac0568ad715a219b45668d371a8a1acc67f8d0715961a7c4e5875113a61fdc005857904ce122470b8e230b06353c6a08d570866167423c8b210d721aec36b8e930b361e0456784f51692) (ReplayFast.packedGroup 6 0x2b346ab854f1a9e27ae42487f08bfb1e342fe48fb9dd616f44f54601884a3b8a2e7c3010b9d0c6618c8ad28bfb12643da8acf000623ec0b444e9931e13a20d5c5fd0c2606ac3004065959606fc58181c080c3018403281f694b30e8c3bd4a578d562b42361cacd1a6e1b0a52ac6eb0dd20882529cacf0d061e5c32483288e97260c3a54a4d95ae1f7c278434b86962b5a525cacd14a2166c294415380de054c0b44a33887224d2503c523058d209e14c88268ebb2b340af82cd14b6281c3ae474b949e0c222fcc295015113563ea8a3309a909fe234827f0df5140656685950e950b2e43a82ca843f059410f85008a07140c0a585f90a491a2e43a868a809f2b2c0bc821d009e12d2524cad909c20ee416d46938e2e1a4a523c417036d29164e380d910fa38aa201c08f01a1093e038824f03dd0ed640a83b4875f2b6420183ae94830ee40ddc169072206ea51fc6e90f020f0251dc5dd12561e042cd8a3b096d141610e8055038513e656984f90a0928f630a89191463010456941a5829207140d2473d95b21cf440c47cd95b20c441d646fb82f61bea322c4c50a3e2b2c0e7805502fa06da2cbc5d10b2e24fc32287078a921e1c30b4215842a3444056876b19d62ca468941fb95a601040fd452f8a5e2b6237fc7070dfd190e3218acc824f1934093453f883214fa236c89108d9116e1cf85390f9a0b9a20cc41908b5289620c8a24940b066c56840b9816602e2137c0bf04dd15d62ba8acc8aff02742bf439392b60e4a384c0990e1126ae04c819a934b2814564494192822b2a409c81315a5156e448855a927b225c49e49758d662b42296c0bd12e913a644989a4899b22544d5415b879e075c0ad432b95b20cac265430995b213a45cc84cc84ef0c24518423384ee08ca194cacf065214b2317c1cf0c5d199614786648de7225c3794229912e08a21a1c343107117be569837d0bdd22d6288828103e10d3e04e80a315b229cc1a74835803200540e946bf87721212105c59f14a21b8c10545a99c0620d47004427916a18da03ac6bf15a101ce0398075084d15f6769857c8b0f161c2d44a3b8c1a257204bc09715a52616566825f14521392218c98515b101be0df802900dd10b62188b23085923e61df81e889370dfc1bb8840872714e44b3839311f106ee12283fe8267126c566412f809a06ea096c12f026604b41c8478395920e7c02a878289f32d6c27c449b8b2a126a384ca190e1108fe11f83f88fc31f84568481d873e2072014c1bf005206da51ccb25037128de0cb85dd06e128d61818ad6946302042ff423384b208ca517c82115a128ae12b885287872b3c33b86dd0785169e73c85a70a7616ec2b2818f0cf6117c77d8eeb0f6211ac36f8e8c94531f54527897091872b442e888c2944f1ad4568403b807605a24cfc99f02d108d611a825480d705a4121806a944b116c4d84a05843a1fea3cfc79f159923f624188fc93eb2b2c2f0816902a606f20ffc15d043a07fa4a0c1c502a206fa46cc3c111b10b6e16d8ad884bb15bc5658cff1a0e097241bcd410ea2357434c4369832e0da2193c247064d1efe4a0883688b706142b78d071396350c22d87bf159927ae77d871988be1c6221fc6e7087d25b656581bf0f7217822c4c93f0b11204e43a8812817302e42a2896c8c8714f432147679a9e1d9a4f2cac9011a27924e8c3a30732210230ec539011e187456480ab023604323b4ce010ed11c662b487190cf6208412d45a98b5210fa317c08f0c5e04124e4c805143226a24b7cad70fda25ba4d4c7ed12ce218a091cac90722192c024821b0246078a16dc4f505b5267e1c882570861156e401855a932f25144ac452f890a13d41ed852e8b830a642e0432f865e0c9a4c9c2bb111d261618984cc93030cc42d0442188423b8a214c257085125fe0bd85e1038525ee057836a92f31e4c116451b9302146a4bbca51066523660478932824f2b244a68126863324fc2a483188f5b05743d6481d897e0dc2128cad90dd22072127c251049d1b3636e8ace8bd317a436646a99dc60c6c354470d91ae1c3446c466b8dca19aa0ccc333054606622d9c2990b6525ce567821d1265097634f89ca84a3094412e481f9546207c490496b93a60ad209ac13500d924ce56784f5122f05740fa4757959e13d43ab47bb9a821eec4d843438a9a272c1a188d28ff72b2408987fa91bb054c21d842a911f0e7c49946f593061bd22a9cd371a82154c56648218a262a6c56c45859592044c41045718ae22b32293ce170b2616147158e2d10fe388c43e87f70a4e21ee6b6826290f305d40b4484981ca31ec1dd42b58fee0ad2233c467040509be059867104dd20464fe8805138110ce2ec8432824f049c0b447e18ba221621e1c3c3159d1f5e54d88088cfb19f456647c7972e23723dece390b3912a640284a88f43240424c8acc8aaf2b342ab87a08f4f121c70147a1893224023c8c1a90f0a1e423b4ce17090e269a3aac3b914251c6e1c2895886f70dec1cc836e8a872b4c49f854306311c0e4d886c39a821ef2327cad3100a102a08bc297022d13de70f89b6845f24fc447418f831e08ba203cf31080e193a1a5c4f717160d2a34dc6eb0dd2132a2f3c5e7159919f62cd87810d9119b63ea8a5112e1123e56787970dba123a321c55913d614fa316c03d144909ee743827a8c1f))) (q (ReplayFast.packedGroup 6 0x93a274c80d09d11c2604d87088e2f02744d5451b9126146a370c6e112791886059874a84bb1c5c0ed89071c06188412e86a110711c5e63d80e504ba1a8441c470795b2257c2a846218f02174456b86210f3a067437386e50e2e298c3f286d48c4307743ba85d10f02039463c859b127e06743108706900705bc1a447338f6e2482262c8030e65076e26285d118f603942b780ad1af2204c351825d11f6351c0ed863513a5204e4ba8922898b35e43c0881314e631ec072856f015a212436e84c514c2248a539cd790776212405682150ed633fc3508cea909323ec539481394c21acc0ee46999af233fc10a8acf1a9a204c42481db04ba1a624f5cad10d5629d44bccad11536248e67f821503ba23ec6bc81db13a6248c4f589788fa722bc3e94a758d662b4251cc579147129ce0ed892313a529c60ed8d3707dd29be4e981da94730fbc0ed46998d32274a4fac3d1130607ca491cd470ea1241e4918ceb0ed602b44838d7904cd248e491821519fe27563508ad0937703942b749799a8e350c48f49239af2241c133491d87921bea485cacf1a9a126430b4907801615e469b8d4491f7002c6a3857890e30c4439b46999a8e356c34c486795a221563cc87e090273534567800b0af615e424c8d391a891e7e44a8ad682af05dc0ab81c08ed31ab456540ef959a166c3c080ee814f05640534767959a166c3cf453d8a7a1d9a3abc76915a5196670b8e1f0bc515f676985a30a7619cc2be450790e2196428345ed95920e7c3ab4253882217b20c1c18304a51fc640a878a8f43035449143a787661a3a111c0510211078611183a703c11d9e3d087668eaf2b2402a89e48ae72b5c56684cc89271fe4506849308910dbe4a2891d06dd087e2e1857282ff05fc10f474d8092043a37cc6bd15a118263048ad08d83215437c465b959612240ae865b043a015451c46899596087434445999216218a28ec5990e8a241c28e40dd95a6151406e860a8bc7178c4e345898532162202cca95151a0b32015c02b00b20422343cacb108205ec0de456d938e2754494856c8cb72b2c02a84890f11117644a868684b30964429432384be2b420b1c93f1025053e140851108b9006e0bd801f0036005c23f89f4829b324464787f90cb622c20a2c14f029a05140b186c106451d2e05f874c84a32b6444a82508db30c3c44a84a48d6b2b4c49f86ce8b1728e40db45838f6223ea1cbcacf09ea0e5a255cacb19fa12ac52d43ef906e274a1f5c3eb07de26822a8c5f1044110b656783290f3625e2169c6d90aa101960328aca80ff2b2c24282d300fe018a12bc257087210b22a9c5830b1624a47114101820231e407288390aa61fc43598ad08c6b34dc41b45418de617020eac1e703d60412080c10103aa2b4435a810083ab05f456541cb830a1502080cacd14de039463d86eb0eae2b3c56885d10f0204040ce81cf0f3a2b2c02a81d4820329bc3ab8ad10f02039463d85d1137618d40e581008c6b18d456941d582ba1d2a0e5c757159e2b440eb8a6f01ca31ec3758ad703aa072c565815d0336000417b41cb8d662b42080c86714de06143ab8acf15a21e040728c7b0ba2075c63186eb01560404537875715a21e040728c7b0ba226ec31a410195a60e145388513097a14242868a6d098a0dc40e78acb03ba0e6408086c3067a072c1744a71870a02ac15e836d020200c231acad10dd60674402863490cf29bc3ab8acf15a21e040728c7b0ba226ec375828514e22884569819d0c6b1e7431a863303ba1a2c43386c310de1ed2538c1d703b21a3a3abca6f01ca31ec3758a7115a217443ab4a718f022b42137c7810b36297c1374a6f90722b442a986b30fe129b637585130a3d29ae284850d15c5246611483951231299e149829506b5255e124895694cb201433147a980aa0e7c3d4488d8bba22324ddc9bb159e2b3427a8691077229943598ad094cb2b2c0ee815d043a1b0c3c68a1912d926ee5688a1f03ba154c3f880e518f617443cc885915991eee180831e8f132b2c0ae87888b631fdc2c98e23066216c2361cd4f1a6e35e43dd435b8d8626ea0d7c1af06b51b0e2f886c294b7341c4e54a4793fa287c4e04a3d9af2274a2a9c5531af226c24eec01d003e00642708a40832b2b240ca810c9233259c17985b28d9f2b4c2a486ce8eaf2b443cc819c81b311d406c46179ab635c22acce17090e277206cca5b01b1026604c8acd0f02097c2c6867109c910562cd861687370e6c2ac42cb882a291a032c151038a01920e1c55d0595054e02681c90385018e567815d00521d5c499806302a507d6567815d126607d427e84e68ab31e042ac474b8e962b2a485c0db10d91bd654d86f48a031e0428047d18fa2066a3f5cacb02b21d2e24481b686572b6427a832a81eb03d456c44ff92ce194a246c4ff15a5078624681e08ddb34dc321466b808214c2312c74b15b10b5e49f82d68b2b1f0c12f45598b2a246229fcac90092242a23ec8af0c49118e4cd81d1062218921c7cad3071e00f42ef4343947a1bb2097cacb039204ba0eac58d03a9094e23187eb08b908e611c8252800b09a469b8551030a0d0c2a98acd0ab214fc3c687b5000a074a222c66b159908361068a4a88832b3c0ae847c832b065422084450ef5298e358816694c31aac5684a5b9252271a522ce1f138e2914716454f9a6e) (q (ReplayFast.packedGroup 6 0x35e06b8784917b31ec3198c78914f0ed42d9485792721462401c6bb0de60a642e347e787662b4c01589cd0bea1f9c40185ea8fcf17d42f5816f072a1f9a414c9cd129104965648391024a048a39dc15d0912162a238c15d050e11c22aac78f0e76172a238c9d70b1507ee0fd820708e2155227dca8d09f5119e41489c081830304233484d82fa066c12e8001055e02bc1ea483b87da13941ca8a2c836b20340da4839927e1052400cd370b551fce3db847881ab035c06a841488cf035423347f19c5a385c15a43c7878e22723c2c0d50c2914963c2852488cf119c0fd442581ae245220ec41d084a162a3e2c96512aa0f0a3d9c19b0eda20f23a6c79b0f261dda002cc7b01ca34dc6a08d57159a2b240028947141a278a285cad3069205bc4c68ad90d662b2c285873907662b3c379450b9322263c3a686b3159625f44c68ad906921ae43798acf0766163c569846f02de0f4412485eb02ca257c566850b0dce1e0420889348e9b2b242d98acc82272b2404581130669006600c801715920a7c055874c87eb20041fa441f914e11e204ecacf043a245a04dc09b013a107a3c8cc630e6a08da3bece5d043d1cae107872b10711dee73b87b30e311cde6ab82fc8b0739dc2d18e8b0a7611ac2c142b9848e0ae210fced3043e170c1908e8d1dae2782340cd7915961a7c0ee89bd0a9e0bf22e4c1c9009a01b22d3c90b1a7220da2cfc20f08aa382c3f844158f0210522cec4e112e114062808acc8013285c53d800889df2b3c27788568a97172c3c744d989b22b4c3e184d915a6200456b87e5115a266429044d985021444568878f0d662b2a262cacd0dd21d9a006c00d0be2050a255c681139e270a23cc931098911a6706847484ab059414b825487eb1f142e44187830e289c565414f88d2053a1d8c8bd0fe50e2656c88ad0e6d0b763de804b0b39090e2e8877d0711082e07f84ab19d500e61c2803883733b8c2d341b5841e20e4025c9291c3d00ce564839f0095009e0198027037106c656982dd04860aca0c2c9d311d504d61ca883a8207152c51840ff830a272c469884d0395030e29c853516920db204ac6b315a101ee1428a2104f21ce414182bb04fa02bc03e802b09ea2b44157879102ba1434284835100f6025456b896707a205bc35586bd0336277c0e8810301fe21a4431803d0d72133c02b863b09b211bc0d181a514d60ec406187b9048600fa061c5e1026a05a204acad715a20abc23783b9005613d43c8815d0c761ce414182bb050a288413e80af0a1a142403e816f070a02541da819a812b1aac35e86bb03360a643f28521007a1ae4349824b03460694496803f14261ee450a407b959a2b244f2807b011a25cc08681950dba0ee4061859f12e613d40ff848508f206d40d8877b012a0b6c528820b07e91e4656886b3159501ae1b1806a8b17162c56542fd9a6e0bf4566477f99fe0d9a17ec8b30e0a12646a785aa855f2b4435e873902de0bf40e88acd033609f4057828305762884142877f055e1e7c374878115ae0ed43f286db077211bc519477f959a0bf45288ad10dd21acc5658a570d7200f439c8a2104fa02bc14182bb00fa17841fa859a855f1e7c2cf85ff055e2b5c564808f12ce1f9417688c10a41128e3bf84a287eb11bc3c842fd85060aec27a8a21119500ae568802b0e7205bc56b84e9033500ae56b846f007a0e144bf822b12a61ce414182bb04f22864510827d015e01f4142802b0fda11bc43483b105fa05241c883f4805700ac1a88acd099a13d4465402b88de2b24015808d13560ec40a4839107e926ae5648a1904ea08743598aca92ff1ce40b7897f131e066a4bfc16f050a1f9e12586bb0d7a066c3f3852105322b5a4a9c73902de066c1da8ad6807300e4301494f959231e439a8546927b1a7c4e545ad8d3e16aa049cad70b5a024a3c3cacf0be225ca1cbc1d7072d107e3af8787083d24ee3768750924f072c2d54219959e08644a748fb88fe25fa1fcc3fd166a0fe2350cd5710f509760a3815a83b7076c551825c81cb03944e588d3109a0d9a12ec8fb124e21344f58ad904ba23dc63c893b124e33fc3508cea927703944e5492793d62b6412e88f718f226ec683892711f61a7c4e548fb9af223ec69b8576924f23ec6bc89eb15b2097447b8c79124e34dc2bb49279376341c46984ab19d60d9a47dc9eb15b2097447b8c79137634dc056425d84ba23ea490c7cf14be1f1c313490798f6215247dcd7911f6241c37f8d370aef15dc51c49078ed633ac4ea8cfe91f71534376857914e122362a686ed0af2242c53748498a9a1bb42bc875114dd03be0778ad0846f26ec11b48399c76249a412ce3b12a5167671d859c902738e44a94553904a154a406c8251c491fde3fb85528fe31fdc71242639ade098a382cd6f1361085610a8d448dff08546a3400b842a002a056c0ad1a891bb60568d468a9b02b4005426984d2350a0c2c1850a9915be0c2856e81cb03942a6407f80fe2b3a031c0631595106620c86ec8aa31c1437f41b38aa22b620d7c1b3035d1ea651d8acc8d27028c349479d8dca294a321c4190c85141e49d85068eeb263c3f8416382c62b4a04cc0a101311d2e3d48ac88cbb223456842d785ae2b4a053c177014d14de44b85368a3b1aac56844e389c62b62127c5af0a39051632e81448037006c565407780ee) (ReplayFast.packedGroup 6 0x11ac74986d683e7116414341ed95b22a6c1d6898d069e22bc0cd414195ae00d47018e69117a1b4402b814115b22a6c312869f1d2633fc00589bb1a0e24f437f8579127616046a78acf1e5e073c0f6815d0e76162c70b8d3708fe35047818d571af2274c3fb88eb0d5633ac1b385ab05fa1ff470582dd1c3e291449841ed95b22a6c1d6898d069e22bc0cd414195ae1b5a09fc76f01a61aec3e981d110e1010646e899e806b2b5c020803501f904e62f084bf0f0503f637983b5033500d601a8ee31c061b4467f800b117a26ec683893d0dfe15e46bc826700821e6456489171e0639a456b87811da60c6c34f86d71d2603f4729859b092a1bcc06986ab0fae33ac79880c106ce274c4de87f70662168429d85bb0e323bec77587b108d63a2c73b81391c2e23ac3a6820e8273380c56982e50cb6167a07ecad308de0ee412381ed029619f42b887210e3e231445c834a81b3213c43087f0818334dc41b403580822b5c01a80d3100500d601a80410d562b5c36881cf0f02015c2cd86f301822b5c3798ad308de034c35d819b05321dd41258417082624d2060c58b01a61aec0cd82990eea092c01f4041806a2b4c56b86d1039e1e0402b8acf0082057427a8b490b360ed43b780d30d7605f40cd85b3067a05bc04f8ac90392023c12483970f0e07dc0d08739046a1d840af40418da233fc00588bd1376341c49e86ff0af2380c49d8581159e00d441089171e062b4c7348ad7039e1e0402b8ed303e61aac3b780411ca639a456b8495159e1b4445e8cff1376341c49e8917006a04e47498ed31042002c37f85791c0624ec2c08d7913a61fdc19885a10a763c0c2668f3119d60d9c6a7869f0d02382c0da8e771d1611ac3d886b71dae0c847438e731cba166c569846f0fda1e0402b80d30d7605f428582990fce318c06086330e6a08a42d989ad08ae0e5435780d88183035c56b86d10182080c29887a50a2a03f43d58533028204fc2878903117624520f9cee302ba13d41dc831b0d3e11bc39d858b1c2e1aac6758367137a101c3fb88eb0d02382c16e86d71d26166c24a85a10a7616ec0458e53036a39dc745846b0f623bac77d87191e621304425838703e617840be833c811711bc12388ab007e052c45c84e480c32b24567808b00c20cd2020cacf006a0ecc569805700820d841a8802b0e7227945b6861f0c6218ac12e4041806a1aac3c0876f008109763c284b7117e0b3a020cad306fa177c020838f048e2b3c368805707f21e940be861f116e2b2401f878882732b5c36b403595ae00d409c86f3076a066a09ccb7f15ae04e401a8acf076a297c2cd8ad30f021dbc06986bb02fa066c14c85b302de19fc564824908de0ecc2f58739084a20a209ccacf060213d418f80570da2073c56b8917006a2b3c1e58ad302ba162c0be86bb01a61a4439d8a4f13060c44521813f14d204e4567815d03e209f412e82f682732b243ca86310c560c741ca8843138221a417681390e9d101e6a78d571002098a1fccad306fa0e3c33585de87972b5c36b4347887a0fe2119c60f0e5504a63ea814b07f100d60be80348137111438d8959128a026c14c863d02522222038c3f100e20d1a0dbce0b036900d601a879915922b4c368805704920f2c119830d05760f140a381cf057e029c0db84a708120fe2119c3b915ae0f2c01a84cd0da233fc45e89bb1a0e24f437f87810b361b5c3cc8ac915a6092420c890b1a9a125448b8f031cd2015c7988cff00161bfc2bc8e030b023a4c24c8ad308de3b4c0e7841d04660fc470b8d371a82355c293887b11d61d342ae87bd1ca61684107853b1cee3a2c23587b105163b5c1908e871ce639744e38e1f1c160d6c20389471195157618f840f11fd0f2e3688cff001622f44dd8d07127a1bfc2bc8e030f022b5c2cd80350dae1e645648ad30492106448585811a9a3a4c24a89171e0639a40e7805707960c0415d8e530fd6029c2b0887c87970ee43688cff001622f44dd8d07127a1bfc2bc8e030f022b5c2cd80350dae1e645648ad30492106448585811a9a3a4c2378495122e3c0c73481cf00ae08cc2ae8f3110fa394c12384e107960c7a2b0c4c91e610f2e47f83cb081a06da2aecad70de62a6c069880888331c8c4af80ef877219b4294403580ae1e040e786d115ae2b4c2cd80ef00690d06336897109c225a2165c24b118103be2668acf076611bc165815d036e102449a824b047a230438382f702da2b2435d85b2806b353c34f88bd0da233fc4dd8d07127a1aac6758367137a355c00586ff0af2380c49d8581039e015c5678ad308de2b5c24a89171e0639a419e86d71d2603bc187895f0602092414185f5006a1b2c7298ac918c626b40cb83410e6a18ac114841904c60ab435d87b30aa6382c42186db066206d4798857c81df2b5c36b81c9159e057427a83b915a611bc2cd81cf0f02015c33684e50a52179c0a581f30bc21d840fb808b15922db430f85610aba08a442680ef03f6185209aca19026921f670b84991a6e35046ab887b0a4e23ac198857d041e1d367158e2d110221fc43e88850e9a20c24a3c423036d08ce3cc8ac904f211ec119888e87cf0f9c3294931904a15f2496c61f159124a62b085b2826305ac27a829b02610af615782bc922f144456982810f1d234e4a287a49183224c3ba4737937a1cda3c2c8b7096d))))) (q (q (q (ReplayFast.packedGroup 6 0x232c569827115910d5e01a878103390d2e4908ad68683294444a88da867f04047054305868a0bf2140cad9075a22bc14042e38ada397215fcacf14fe184a153ca9b0c490a1e05e839a85032b6454d898d069e066a08fc11f0219081e12480fc839b353c39b418385020efc0c141b98b320a141ee898b0f4100264b28008831b1a7c4de4143828e050a0c3c2f5022d0506142898a80732b4c13c82e3007104fe332895e81ab26ec49d869f01a9045e49d884913a616c207ec3b313ca059207cc6eb03390366227810081ab26f420340d3851a144447c40358eda00d2045cac9097e17b40b2403595ae022c09f81cf00ae00d43688187050e2b3a01acad7006a022c56c825d1d263cbc06c8821090e39a445e86d119fe26ec683893d039e1e0402b8f030c4a3b4c06986ab0d7604fc1018d7912f233ac567893b13a60d9c39d831b1c2e164c3fe86810c1e1ef42d0853b0e261ec42358e8b1cee204c4e3873d04a2387c27e8140811703642888ad701aa022c07e40d581161e6c3c986d1006a036434f8ad7104235e45a48f03090e33fc45e89bb1a0e24f437f81cf0f02015c3b780d302fa1aac35d87f3067a33ac4918e93039a0d9c4de891f13a6166c49f80d50de613ec2a088090532066c77180010fca1f0c504821313be276c07c8f31039e0cf40e281c90ffa0c6c769879909321a7c7348a41040e385c2c9811715920ecc25f81b8822f353408b40f9921e235c0cc8905045a0c140c680f909a5081e56482ff0f061fac25f411788aa183c3de85a10a7616ec38c8efb1dd61ec42358e8b022e39da0dcc72f0e5a1c8c524852903aa231445c845081171b4401a8805039e1e0402b8acf02ba162c348808b102226542c68a2d13461392045c2071dc600d424380d915ae20846bc88bd0da233fc4dd8d07127a212402b81cf159e1cec70b859302ba162c49d89d31a9e1a7c7818e690f023b4c18d876f01a605f435586bb0fe60cf425a8ceb1d2607241b387fd137a355c17e860f0f7a168429d85bb0b3624fc06a829913c600fc1258213057e0c6c7698e17159e13d46a7808b148238041c38e0b0982387c7988d37138e16ac41282a703710afe729845d041e3cc43bd42a792021d5c72f4207839e1b4401a80d900ae2b3c0ae858b090e2b5c4108d79117a33fc4dd8d07127a212439d8e170b2624ec4e98d4f0d3e3c0c734878112c61aec3558ed319d61dbc069817d06ce1fcc19e89bd1d2607246ab87fd05fa183c3de85a10a76166c49f80d5099a278c7988d370b5624047068e1f0cb2209473b8e8b08d61ec435b8ed706423a1c7398e5d1cbe394c045875684071aec3e640d981b205f4069803515ae1b440e78057050e2b3c37986bb13da066c14c87e50d2505161f685e7104d03660a283b901b105166bc86d119fe22f44dd8d07127a1bfc34f86ab19d60d9c4de891f13a62b5c01a876f01a61dc435d87f31d26248c78184871cd2073c3c0805715b23cbc312813f0f9a2b3c6a7873b1aae385c17e85930c1e1ff43de82510afa13f440989c70e7a387c0a0c1410e39036656b80350ede034c3b886bb0fe63a4c3688cff117a1aac675836712463c0c6bc817d1cd2073c3c08057028a394c2cd893f1242035427d829904061f2c3da833d039a081c3c9879b0de603640b387e50d261f0c4ed88d7033224141168305031a03e42ba42079e623b4c24a86d119fe22f44dd8d07127a1bfc34f89bd123e274c24381cf00ae2b3c6a7873b0682355c70b895f1a6e0bf42c9860f06c20a0c2d58331041e380448085a11cee382c52287570a761df20a2cd790da233fc45e89bb1a0e24f437f869f0d5633ac1b389bd123e274c56b80350ede034c3b886bb0fe6248c781817d090e39a40e7878100ae0c042cd893f01aa0a64101833d028a200c1da880b159e0a8c3388984828b3cc424a83011d261a7c0e789dd121a13b418f83410bc204042798145159e35343c6855309361e645648959054e385c1a542038d76034c56b876f006a24fc06a859b0d5605f436881cf0f02015c52882f9033624a43e98203159e15ac23883570ece03dc10342a785120afa14ec93f04961f1c38541458846106c2c540d98f322b243cd879315ae1b5c749803509f6248424a859b1ca6121c73486d119fe002c45e89bb1a0e24f437f8579039e1e0402b86911432284442f885b0b1608b40ae833f1216226406c8e0108de14640a283cb054e0a744ac43cb8b361e0449a840d0cfa1354488864881b3218470b8f310b02164c198857d147a03621d3c08f09590d8602b85f5125e184426f892c857f2b240e784890b160afc176888e8697183c3de857d022f045c40942ed95920e7c34780b505d9045e4e38e1f1c1a200448040138026004439c8116866b092c12384f885db0174082425d8bba0972167c89512ed097654f841e841b17b41d341f3896a05a411c84be83db170414c883c827304e419e414193321d64567815d112a073c237884b13ea05f43d9833d011e178410681f6806b2b5c01a8141027f2b6454d813e828305043688cff001622f44dd8d07127a1bfc2bc8e03127616046a78acf006a2b5c56c8a9b0c4a3b4c7978e69039e015c18d81ed03e63c0c34f873b1c2e34dc6a08d570d5635e467589d306ce1fdc47585ab05fa1ff470582dd1c3e29142d088251cee3a2c13587130f62) (q (ReplayFast.packedGroup 6 0x342082c6ed0c6a28f2077ca4f06221bd2074c46b1e62114a06dc2bb075d02c63ed87e8813701f42f04077879a0f3c0a0402d88fe0f240164075831a355a030cd370e05011e1dc85ce8063164444b873e805b05ec0a740038006057427a8047006a1e0402b802d006203e40f581d903ce065c2e88105024a2b2429c839f15ae248404d87ba80630ee427a85cf0c4e1e7c0b6402d800600d43c0806101f22b5c1da83ed0ebd000e0ae84f5008e1b7401080350f02015c1dc863b00ea000c07c81eb03b2079c0cb85d1021e04145648539073e2b5c092809b0f76166c49f8031061609c44af84a7069a242403b85f5005a1c041c88103016100c61cf8539077203bc27689710e861d1426e8a6514b21e82001c075077213d402386dd0f02015c2e7859b127e0a6c07481970ba217642ea8ac9043a2b5c11287d70f960ecc46580f504e2179c418817900061e84089803107220a1406d40e9808e00d442c40b18242182a04dc8050baa17643ac86b30d76066c2aa83110fca2704445886c80eb011c36e80350f02015c569806101f207ac0eb81e71442065c2e885dd020a2b2429c859b04e20f54077898b0e861c9c3a287290f4229340b5406195a613d402380610ba217642ea8ac915ae1f5c13888ca80c3011c01a8858808f026c02b80b10ba22b3c0ae84f51592087456b85d50bb2011c4fe83a112420c0418f880515361acc245858a808f2b3c0ae8021077213d431d809b0162174463d89bb0a9a015c0cb8ac9043a018473485dd1d262b5c2ea8d4f0f0204dc0ec81d71af234dc0568579008e0ee40ae84e1108a01d425a81c1039206ea023ce530b3624fc24a8805090e011c2cd8acf03ae076437583b902ba13d402b873902c611bc138895705ee03bc2768959074608d411e882f054a0aac2f0893504320e44074806c808f3804133804705f2066a023cf310212075c0ec83b91592087427a848904b20554176808b1212011c4cf41099c2e164c1988109061e129c3e58077087223ec2fe8f030c2e25ac2be41098ba231ec4dd854d1a6e02b42bc8e0104ce164c1988f31159e057456b84950b363b4c1dc84f50c760c6c2ee8e931592353c77187810cda25c426e81090b963c0c08b80e519d61524501844505ae1d7a084ce930f1e0da47818399074615f41748108826f0ee404d80b1159e13d456b85d50b9e166c49f829b044a23443e1819a824b015c34886d30b1501de1af807707fd042610786170309026e0588ad701360ed41f6875e81370c6c1dc8acf02ba02c42e88ad715a604dc24a8e530f0200840cb85dd1592015c27a821d00c2380c7348c7b13763a4c7718ed3024a1bac0ec81d7144235e40b18f310212385c237827104fe0bdc336809b1e0608f42f38ceb06ca03940c3409b8b361e04336809a82132b241cf810907060db20b1c6eb0b3629443cf84c913161c6c0b14125959e02c42e88ad3159213d409283b9159e04dc0ae80b10ba22b5c11284f505362b2410e82a10b361e040cb85dd0dd20ecc138873913161c6c0b1412584e2232a084cac902ba0e7c0f0842b024a04220b1c7a112d104de56780b10bba1744564815d09ea087418081f10506288415085da816302c409b8781006a2b3c07c816282db0cac1a54163927e166c37484f50772232c267830f04260e6c3e1816d04bd02c61dc81370dce1ba43c08035159e03e427a84cb15ae0c3c2e38acf026e1ba43c0803501f22b5c24a84f509960c3c185830d1cd2133c0c18e9302c6394c7018ad31e621b9c372815d00423b8c02b8ed3063618ec32884dd0372385c34f83b304fe0bdc4af89091e062b2463c8a1b01622d74421809313761e446bc89cb022e1fd44588217070d06e627a84cf15a6057424482790856214c29783df05820acc15b84830206234a0c1c6d715ad058e09b86e9159e13d4180831e82830abc4bd41378f0200d40ce412b82c61f0c3af402195ae04ac0c180210bb21aec2a040db927e166c27a822505360ccc38580db0a8a127449a412b80422b4c56b812b028206e2095cad30306008456b80350dba04ac01083b90ae617445648271044104ae15f83b90ae624342ec85d50692174456485dd032e1e0409580a7026d06e60108ad70fda28641dc81830dba17642ea83490ba22b240cb859b0f02015c0dc83b915ae29fc0ea853909e21c9c398852909a6270c3ea814b068d06e60dc84a7049211bc15d8171113a0b2c3af41b98306008456b8a7f006a1b7415f87ed143217642e88ac90bba065c2cd8781046214e41cf81b90fc61aec14c435784f219ba0a0c6bb076a1d7a09bc249057504ae56b87ed143229fc2cd823109960ebc29c839f0faa25bc0dc85290e4a18e446f8831138604ac09b88cf0282194a0c1c0210baa2b5c0c184e90335060e0c180210ba20d820c1cacf15a600842e88ac904e20ee4567818303ae2b4c51080210ba2057456485730baa166c3c0866d143211bc3c7824905ee20ec1ab81b308220fc21abc23d1269060e01085d115922b3c27a8ad30ae609c4465402195ae13341ab86eb0dba1b943738acf004217040b6839a80430d5c37386e5072a286456b8ad30dba2b3c27a86eb099a015c465830d06160d84494898f1182092c0c189c1071a029c4af89090e7200821cdc4f512be232a010ca1b004225821b0c6dd159e13d43758ad7099a) (ReplayFast.packedGroup 6 0x3b623285cb0df50096569824709c20e3c237802481872b24087810d00ae116a058c30107022b5c1558021058a2562054c96703862b3c36e8a7f034d013e0a4804f087608fc0b240999d0e1ec41908eeb1dae3bec35483e080b71c5c1c14025878e1ce200fcad3076606ec0b2400d846e272a004c025102a2b5c004822903350026006801f12c62b4c564824900122b5c266803d004a0a140a7827108de06ec1f5885d0be20f5c16d4025801a007c4be8a19138227fc4b18ad3007a0e142378ad70fda146c52f814f00121aec0be86bd0336229c12f85911592128c055821d038a00ac06182b100b6228c089400995ae1aec0048229072a2b5c00f82290a36066a004c01f159e1aec56b814f159202ac039801f159e2b5c00480b11592003400f8ad7029e23dc4b18ad28013003400f8ad700121c5456b800d003e25f450c89c1029e27ec3f68025159e1b74010886312ca255433b8781136a134a039c2850fda0e741ca80c3110500264be8a19138227ec012851b159e29fc36e819b0dc216d43b780d10012148c1e187c507cd00964be89f7141e270200fc01f15ae0d2a00fcad7029e00945a481af02ba13d42cd878114be2b2410e83b506660bc40398285100a206c0548ad304be06840cd809f011e00640fb801f0f0d01ce56b814f159206bc012851301de0ccc17883b5043a2d240ae84f50b361e0452f807315a609240d086bd0336097c04f808f013a00640fb87871442007e00f815f046a1732039cad7076a166c3c0819b0dce225c2ea809f033a202c471803511ca0b9c4358a1d0eb9009656b80990452009403940c595460d1a039cad7076a206c0394099804a06bc56b814f159202ac12c8ad301d9009656b83b501322b5c36b83b5004a2b4c0d7814f0b361e0452f80ab04920af40bb815b029613942bf825e81332b24114819a80e70fb40b3402595ae1c5c13b8ad7001a1b5c0a7892106020e040d787170f9e27f452f8073004a261c1d080990189009652388110d22009213bcac90d76229a039cad70dae01cc0d74259850a24844078660835f2b5c1998ace81df02243328ac9011602ac07740ed870a2b5c1da8a5f029e0a1440b881b01da097c0b8817702b60e540a587810d8d055e40282c7056d03ee19885a281df0f3c0d74089879a096203bc46f057101ce56b814f06020e0403b80ab043a09dc2b3837b12b209241d1873904fa28840b8807301121acc26d815701f61e1c35e80ee87d333ac0ee80e50f2e1f8463d407386020e041418077036500960ae84f5043a09dc2b389590b1601cc01280fb0be206843c383dd0441068e0be81a287c70d9c48343dd8dea1aec35e83108727380470b8d0713961bb4082863504da0abc47587f71cee1ef44df42ab8a72256c2b3424d95a63804155400d95ae0034288814e82871a2c331400d801a2b5c1df814e801b00345648143049a0e4c14681e887272b5c2668ad715b200844e4424d8f1e2b5c126814f052a11fc27a84850c320ecc1f18480837319941e5414387ba2b4a085ce530431003656b800d029d031656985430b12102a006c3bf0f1e09342fc821d01562b5c146800d0042050c2e582bb011a17fc162853912ce0e4c062810a801b0034126409b92be026a006c47f09ea057430c829505260fa415d81b900190fa623f86bf09ea0f8c26b40c392b6030a1eecad7005a053a127cceb01ca077463d831d0c11093656b824d0a22053a126cad7159e27c41ee824f159200b456989fd100a09321eecad914ee0942127cad7049e00b45698920849f02ac18083dd159e2b5c0168ad313fa093a153cacf14fe0afc503424f854e1234302824e87b335e422a42f1959e057417843cb834209640b240b18bd202c20a1c1d702850ede55184790d761eda1d7c4d915ae1f4c502439b923a0a4c14a8706838301240e043838eb21f4c0e8436d959e353424c86a086d30cc479882af1cd215f204fc5d5013d0d86237884b11550d36029873a869708a41da819a868f08a435d846c86671bcc1da819a85af1bcc0cd42cb9dc60c6c7698f311ca639a410c42b78d1a21ac3f786c0835f1224564839f145609640ae85ed0cb606bc4848504856b26f448f89d3056634dc18242b3890e385c47587bd1e62382c2ac804b092a39a42be427f95b20c042ce42158ff2283452041ab94a2179a002c27f0009069e3cc81aa82ff2b4c2cb840a81370edc0bd815d0be202240bf809b034d002e00585791a6e0852157ce0115a6385c24382b4849b1e642e8826f049a102a030cceb0ed61bb448589d3111a3b4c18d806104310aae7058558854f09bc20542a591860772150cd4d07f50a460a68456850f174405d82868097204c025882484ff324432f8c8e82572b4c49f812b0c1908662a981e70662160a00ac015003a279c4594201840212420cfc211033d07ae35b8513051506162a9818503cf385c307816283c308744238a3e83ab0a442e48168837700f4237823d1341007e00f815103ee1d8429441b987b20fa20c6c9df13d2218a088c64d0221061e7068e1f0bc50616198857c83071e9c492402b876600aa0b6cd650c42358a00ec01f003a0ec2052c0a5016623b200bc0bd017e23b200ac015002e0ec2018c2a30061058e10787a7036d053e56c86e9054d05064de8d7908a904de700809708ea2092084c2bf0c5e))) (q (ReplayFast.packedGroup 6 0x20402d864a8123394c0c28f310d7a1f5a043c50d16920ee4569846f007a06441c28ac90156138412385df004a23fc11583510102065419380870122048a02dc21101c1001e052801705ea15d4418843b0251000e02d8ac9043a02ac00187fb00aa0e7c0f185ed041a04fc3328a0b11ea03f406480cd0472178435586b90351000e56b800709d2016c00186bb0ebe042c40286bb15ae13a43af878115922d2408486ab0a1a064450c84cd09c2030c04c803514da2922061c3810d761d7c56480ab15ae066c0be86e7112e027c2c3808f0816030c0c48119018e033c065829f0352091419788408217066c49f859b0f022b5c3f68a19100a2b2410e80ab0dce225c04f819d011e00d4061827510c6046c47184151056235a04ccad709d21d7c3f68a19100a1c5c346886304be20cc04c81ec821320141d98385005611bc12485350ca621dc316819b047a199a001c05b00122b5c00387ed1432201426684e91592087405587810b3613ec0018ad9077e1194288839a8007000c38b845b0d1a218c12f858510ee259432b82cd07720424294838d13822b5c1e883490cda027c1d3895e82131e04269814b0b3614a43ea839107f9026630e8838800f2b2402d821d01560ee427a800700661fec020400780b613d400483b902ba18ec5648ad7032224fc04c85130a1a001c25084c110961c5c08483b908de0d8422e83f682132b5c17c8a51112a1ba427d8781100a057427a821d1496179c16b84ef013a07e40478763040a1d6c04f840b15c607444fc818b146a1e8a003c00900b602642868e690a223c0c5a485131af2121c70b831b1dc631ec4dd8ac915ae12547498ed31e6234dc05686ab19d6039441b8d410aee274c2c9800712ea153a003c1091e6235e41d9819109ea0ee40ae863b06363b8c0558e931da60e1403d837107320ba4085846f09ea0ee40ae863b043a091c5248a13022a1bac0e38211000e081433e410b9166042a084ce0111d61ef42d0853b0b761c6477d8eeb0f6211ac7458e77055e204c7298559067e292204cc05b02ba13d41dc8ac901561aac0898e17090e016c6bc8ac900120ecc0308e0118f626ec2a68ad701320be4355824f0dda15e413385931cd233ac54d81910d3e13d41dc815d0c760c6c77180ab092a3a4c7698f030212353c3a889d311d61ef42d0853b0b761acc67f8367039a382c2ac804b1cee3a2c23587b11dd63bec22f833b031e26e422586a91dae0c847438e731cba397c72987570602159c1bd83a31a6e0ba41fd40999592016c00483b300c238046bc84871c2e0ee463d89bb0a9a2b5c24a8e9304fe026469b8e531e0602b42bc82670b26052463d89bb0a9a00241dc805b1a6e02b42bc8ac901323c0c13f8e531e620ecc030869f090e0c6c7718ad7092a3a4c76986a319fe39a41c9414999d60da407283ee822717e423f878f0f5a1ee4149809a813317e43c782930e0d018605582490579016e56b805b09d22b3c379819a80b701847008b7f1a9a31ec4dd854d159e12642bd8ad7092a3a4c0048ed31dc60c6c04c85111e0635e413386ab19d60fa434f86ed1216274c3fb810d08aa382c40682dd02262b5c403805a82273cc408985a30a7616ec38c8efb1dd61ec42358e8b1cd239da089ce011c16203434f8d79159e12646a68c7b026e240469b810e821b04344de409980c238045bf8d4d18f626ec2a68acf093215ec3558ceb01ca1bb448585810132034c70b84870b2635e44e988eb0f7a002456b84951d263b4c73485a10a7634dc7718009063638040698e1718f626ec67580e50dda242c6bc89d311d61a7c56784991a9a2b5c24a8e931da6350408783d91202382c3ab8097026e397c73b8e731d163a1c23583210b723cc44038759075d026678180090d5601845bf8ac901562b5c24a8e931da6044c2238e531a6e39a4771831b1a9a31ec4dd854d159e12642bd8e0119d60394376890b0b0235e44e987f70662168429d85bb0d3e350408783d91202382c0db80971cee39747458e7308d60262089c0610d562dfc7498d371a9a31ec4dd854d159e12642bd8e0119d60394376890b0b02121c70b85931e06002456b8d4106da0f64159880700b504266bc8f03137603943768e9315ae25d438b86f319fe1f5c1b382b480b7016c56b404189120102030cacf0932353463d89bb15922b5c24a8e9300123b4c0ed88f71c2e121c2c986ab19d61a7c0728d371af21bb441b8d4113a6115430787bd021e240470681870096168c29d8061099a3cc40848511169239a435d8f0315ae13347988009092a3a4c7698e771d1611ac3d881eb1dae0c847438e731cba394c004846f09c2091c1e3824915ae0ee444d841107e205940b787170b81042624a8e931cd239dc745846b0f6204241808e531cba39cc74383211dae0a2c0168f0282131fb427480ab046214e4441819a80c32b243558d7918f633ac0728d371a82115456784991a9a2dfc34f810f120238344dd86ed106e274c47b8e170c1e061c0258e93005a39a4771800906363b4c24381db1c2e164c63d89bb19d603943768d37106e274c6a084550c1e1ef456b84950b4614ec2dd8f0300c239dc7298e8b08d61ec47758efb0e323cc41b040619dc6002463d8ceb01ca2b5c24a8f03159e01840848f30821f16ac086c36712ea33fa084c80700b503be5678a7f0211) (q (ReplayFast.packedGroup 6 0x3b8c18d80a480072b5c00186d680d711bc03540cf89121de2057c6a9015d03362ee86bd076d032e34f8a5a8193016c0c740c780b6096a061c0831ce614ec04280c2801b1a7c00640c38b7611ac32a40b18bba1fca057c47700b502ae2d086750a7603a204fc06d1df6027c12d40a581121952050cefb031e027e22f805a80e7191c039409b86360222043ced7010d026670b85930f4e1fda048c2731dd902263d885bc810f1ec477640859cf23a32041ce770b49020673b8e8c80fb15342bd407b8a9a15e203bcf2f0ac901ce797867a80db3cc42b240619e6215a202dcf310cf501665bf820280af1bac06c404d8dce027a022c3e315a100f63dd8ad88073175c21340378e762b2a019c0a10d2500ae1f48ad080431aec568401f872e2b3a00cc24315a1005611981e6800f03fc1344003800e000c56c8ad7112a2a6c40c89990452066a003c00315b22a6c3748ad7000e26341d6834f115e066a003c00715920874055815d002a00cc2f689a509121d2c3328391077a10bc12b81e510f100560018ad915362b5c128889510321d643c0899915ae225454d86e90a3e1ecc01a88ef11e20632004c73904a9001e56b8003159e13aa001c0070012000c00a8ad3070a00ac237803d055a092c56b82291182066a00ac00900062b5c11484e903350026003815d077213d431d8003001210ac0448853091228ac21b87ef03220ecc09f8665037202bc2f8807d00821784026803700720054286812d00da0bac10b86b902a500561dc8ad704521c1c34b819a8013001c56b8003045200241d980af0002066a004ce171cd2001c27a800906360ee47718ad7000608a424a801f002a14447818d790d5633ac3b58019000e1aac1d980150a1a2d24284801f1cd2057427a83b9070a00f4237807b06e2011456b80030452008417c819a80430e145a4800700120ecc03d83711a6e076c34f8ceb1af21444781850d0a1205741dc84f50c760c6c771800315ae12547698f3100ae1bac5248e53004207743598ad080431dac0568d4f1d261d446a089d31aae008410c405799d61dac0048d37015a0e145a48007076601ec1b8846f007a076c34f8d790a223c0c28685090a26353c0ae83b909ea18ec18d8ee300062b5c24a8e931da60a943a88d4113a6355c01082191ca623fc03b8437010a068c5354045939a06ec301808305ee02141d483ab04c207bc1af83e5033e192a00ccad3090e011437687511092274c2c9801905f2066a022c6b303b900864b381cd1166358c6b2816d05d21d8c0ab83990ac631e43bf4015803e385c7348009000e0c6c7718ad7000608a424a8e931da600545698e01090e1aac675876b1af2011478180210602394c02b81171e620be40cd40218012001c5698ad7000608a424a802105f2066a02bc6b303b9011627a83b90f5a1e3c14a82930872026a010cad3090e385c6bc8e0119d61dac2a68d37015a15e41338593077229541d9869f09ea0c6c7718e931da62b5c798827f0442394c0ec80ed1e06006408b89d3054a121c4028d4f12ce385c05681170c2e272c6b28d0700b233fc2b182b6802b007c734800702ba13d456b84951d2600241c281db0042394c02b8e030a3a33ac1d9802d007a11bc3b58d371af2018403d82bd1e0631e41b583d5010605e40728045034a00540b48f31153613241c381e0802b02b46a787511a82355c00a4057803e39a435588050012001c0108e5303b60e146a78ad70006259c18d83b91dc612547498ed319d60ecc016876b1a6e35e4030807b1e0602b463c836b07aa039444c80570ea2350415b89d31aae21bc41688750f6a22cc10c8f31045d007e001885480333cc47008ad31d263b4c70b848711d61ef42d0853b0b761c6477d8eeb0f6211ac7458e77055e204c729855909c2382c08084ce800f2b3c42a800380122b5c56480ab00062b4c1c28007076600f4237824904e2018403d89a10106143400f8371049605bc0ec808d00fa0e6400c816900b623040cd405b82a20ee427a81ff06c618ec1004025811e07da00ac9d306363b8c70b8ed3022e00540c2402189ea0ee43308a210b9d001e56b8025099a3cc4567800315a62b246bc869f0932353447b8e1703b6380c63d89bb092a3a4c0048ed31a6e02b448589d30fee23ac01087810b361aac67583e9021a043c22a89011c16061c16e804b0b4614ec2888f030a262b3c36e8ac915a623dc70b8e031d26002456b83b9010e394c72e8e79043e001c4d3402180123b4c7498ac900062b4c7348ad7092a076c7018d7918f626ec69b80ad1216274c3fb88f7004a02c472983310b4214ec2cd8781099a3cc456786dd1c2e0ee40168f0300b600241dc802500422b3c56b86f31592000c56988f70fda286423780ab0d4e01cc431853912ae08c405384a7113a092c460860680b70fa402d84551a6e350202dce0b03ce387c73b8e8b08d61ec40f58ed706423a1c7398e5d138e001e3a682bf000d00965678ad70de6000c569802d1e0600245648d7911ee076c63d89bb092a3a4c69b80ad1216274c01289b319fe341c49e8d4108aa021c16586bd0fad00960018ad3159235e463d89bb1a6e02b448589d3159e2b5c379802d1e06002447b81db092a3a4c73486ab07d2350422a809107722b4c237803d03220e14055830109c2159c123802511fe0dec1d18435022a) (ReplayFast.packedGroup 6 0x5f403f80a0808f2b345688ad7006203d427a80470085038656b86e907ea260c07086bd0d76066c3af83110c6e28fc04781f480872b4c40287810182166c49f84330f3e294443a812b0f420ee415b899b008506e65698acd00622b4456b8acf01b505c667f81cb15961a7c4808d370b55038652783dc81b710cc37987d6818324fc167403195a21acc0188ad3159a2b4406d86bd16922b5c0608ad7092a2b2c56880db0a222b4c018869f03122b3407a86bd01623a4c70b84871af23804631856f19fe032c376807b04ce164c7818acf121609bc0f083bb13a63b4c5648c7b11d61ef40b88e5309c208542a38e69137a168422a853b1c16093407040c1927e166c1dc8a4905b61f542f386e504be0a643a940318372036c5a48a4915a62b5c56689211ca612542cd81b915a2036c2888acb0d7a03d40588e9318c615bc67f80cb0dda20147818d7916921e041dc80c105b6274c3ea82af03ba1aec2e0812b006107767698e1715a6121c6bc8e0118c615bc5658cff01961bb403d82670b260cc42d1853b014a11ac73486748163008405841b995a603d42438e1701b635e47008c630ade2b2c67f80cb0dda01ec1338593159a242c4e988eb0f7a2b3c1dd8c7b15a2144435e88051e062b5c24a81dd03523a4c769869f026639a42d0853b014a11ac33a8813049a11544de81b90a8e33ac35a844882e33b4c15785a30a7602942358e690ce904ce35d854081b72b4c40280db15a62b445668171086624fc2cd83bf15ae0794099848e83cb036c0b88ad701ea07a406d8ad315a22b340b883250866166c1df8ad70f020794356812a83d32b4c192893f159a166c1df84f5044a0a6c3e587af10ea157c50f868c83cb0a8c0cc82990db21e743ea891083c71fb4219893f0b361e0450c86bb09d21a3417382990b82097c3af83590c7e20ac47188d683c31aec2a041dd8bba156a06dc0f515a22b5c06d8170826713d411284cf0536084c2ca85e681b72b2c5698acd02660efc06d8acf05860c34489854a826720145698325127e2b342cd83bf0f0204cc27a8225053614b415482c708161e840ee4133959604cc56740db8b361e0436e80bf01661e3c0538831052a1f5406d41dd93b21a32099c325159a1b74569893f0b3624841df878108ca1e3c0538295057612943ea829d026624d4163840b087a276428b81c18f421a320b8cad10d662b4c56b8acd15a22b2c0e086bb02e10706631856f159633fc06586ed00f639a47818ad715a22b4c07a84871c2e2b347008ee307720c6c4868e531242125436b8ed31d2635e41338593066202ac15789d31a6e20da0ccc59b127e1f2c567848f0f3a1bcc0cc87c314c505c63c0843309d217042a0825f0ebe236402640f595a22b3407a81c115a62b5c1dc86b3099a2b2c32d885315921fbc34b80f281eb2b3456981c115a210cc56b8781127e166c27a83b9099e1f5427080f515a2225c449819a81eb23443e1825f0a5213942a885d5033503ce114819a817313d41dc803d053610cc3c0893f0b36089446887c304be14a42f384e512d215442a280b9032e1d7c0798ac902e20e7c11180f483b713a40cd41d389d210cc35d85b280871cfc02188e1148507065698acd03822b442198acf15ae1bcc3eb41c98f920d020e0c1c115a62b442ee855b15ad007600e8442838307041df8511051a2b440f486b3159507065668acf12ea1a647008d7918c615bc5658cff01961bb42d389d30fee0eec56b8ad10de62b4c2198f03038224fc2cd81c519d60724274819a83932b2c244869f0ade33fc06586ed0b4e274c564805518f63a4c70081cb137a1154705880d05ba15bc5658cff01961bb42d389d31c02382c406869f092a3b4c6a68acf15a61ae435d819b0ef20a643e182131cd2168429d80a508d619d40db81371ca608542ab41c58d562b420e1c6bb0ebd07065668acf03772b4c3e78a5f127e166c568878115ae10cc13780dd0546236c35d8298837303fc69b8d40835f1b3c22441ad83420caa0d4c3b50de6066a042c6df0109069e16c85c308d60242041ce69010502462d187650a7602420bcc46102f101ae506806a834b059c1ca87dc8347054c2d6419f86f221020cac2c10c05064637e88af09cd062e1be829706e1061656787970d6206120c3c1c90381061656781670de21a0c194418384f209244c9413f8ba21af40cd8313027d016635e805882f30dfc4434177815a01ea0adcee31da6397c739808508d6060477d85d30d523b5c3b2849482af0e7c25f81ac82a3318c0a8415398c6253a0a8cac918f21cd416941499c2e274c4758163041e22cc0b682f48287061c72e413f8b1e11f2094c12915a504b6506853c8253280c18c40e781ce185208dce170306099208cc7650ff9045e2b7820a822b2b6453b889509a1044e56c8a770622138a050c967028501de307810880e739a40f380830a7616ec03b818f0ffa01ca048c0891dae01b404880a0821f074c1d88305041e382c27b80d986363b4c77180c31cd612542d182d901b104361598ad6818f3c0c22f406180c2031a085cefb1ce602be030876504b63b5c057409f9dc639a400a867508d60cb472e8e73013d01fe3488a1f00fd03a640980e9009504263de82dd01d3121c3ff409f8eca271418d85bb013d03963cd820881c3012c33980a481b314ec23580a59da6)))) (q (q (ReplayFast.packedGroup 6 0x59c1a484670ee903265688ad70dad02a65698acf1c0202a474980c909c22b4c4028301159e1e0437582a70ca614e44b2895507720c7c20783ff04960cd442c838d13f228040cb836f05de19dc28140c9821a1aac08040a98bba2a8c3e888a508f102765698acd159e2b5c56880da80d32b345678ad104de2b44567850100d1025e402887314221a32034cad313fa193a031caa30161006e56880670a221acc00d405d90a20b5200dcad300622b340178ad115ae019c00d830100d20efc2768339084613cc2078097159611fc1df84650f1e05ec50c89dd100a0bbc14980a9028e2b2407684bf037a01742f0819302f21a1c4e8811e80372b3c033802f15a22b4c56b84e1159601a42438e01159a1264631856f1a9a01f467f80cb0dda169c2c08031020a1fdc70b88eb0f7a1e3c5338d371c1609340258d7910ce020c5648c7b0036025c76982150a8e16b448087571cbe02141358e691ce61c5c3fe827b00c63a4c55180b0812f2b4456b80dc80d32b34568806715ae2b3c26c80690baa066a034c7d31409019e5698acd159e2b5c5688ad901b5018e771831b0b760604734810a80832b2c67f809c805f2b443598ad115ae00c40f4804103b2075c569868f005e144c25c84bd159a1e042cd893f0dd62b2c0f2805309d203cc56481db073e01542ea8897087e12dc536808f0c5e1ae44a6853f03e5014e565834d079501065678ad115ae1bcc569804109d2066a020ce0103d200c40178ad1159a2b3c4d98acb18c615bc67f80cb15a62b5c029828f05120d6c7058499020a20346bc82850f0210cc3798513077614440dd8041127e07246a6869f1a6e16ac4808137012e1a643fb82dd0bba3a4c7818ac918f612bc24f84b90982237406c81c51cba397c6758e53042a288a029cad300622b44566878108662b5c0f4802f159e26cc379851307760104564839f097a28dc0998ad115a600c4566878108662b5c0f4802f159e26cc3798513077614440dd80410bba3a4c0cb8ed31e06142428686991c02318c2b78acb19fe032c08287f7093e12e42608495038a0404705880d05ba014c564839f06ee0c541ff84351426048c10d878280a7394c0db85a30a7602942358e690ce901065648acb095e12e453681cf0d721aec0cd85c10002122423d812f097e1e0c020402f95a21acc0f48031005e075c0ec8ad315a22b5c56687810dd62b2c32d848902ba2b242e8819d039e162c02981d3079500be56886b315a2019c2ee8ad703d200c4569802f05120a3c06e8ed3092a318c2b78acd159e12645658cff019604141ad8e011c1620346bc8d4d00fa099c3fb82dd050a24fc0e4869f1a6e16ac480813701a63c0c06d843303c20c6c7498ee31cd202aa017cad100ce17747498ad315ae2b343378d791c023534631856f159e126403e8267006207a45658cff019604143fb8e530662065c73488a106160c3448484b30986034c78188671592015434f8c7b01b610cc18d8489019e07840188c630ade2b340f4810515ae3b8c031835b028200bc2a387f9133d019e5668acf10ce2b24565805515a21e0401886eb033a073c03382ed00d211ea033cad300622b345688ad703d22b3c3c086eb033a1b5c631856f09322b2c67f80cb020a188c0808e011c1620346bc8d4d00fa099c3fb82dd039e219c56480db02022b4c56580d31e06015437984890b16019c06484e9033505164aa85188193032418d8e931dc639a403140c98192055a06ecad3159a10cc3c0859b127e00c437587cf01ba297c0a241e995ae2b6444a8acd15a62b4421987810b3600c437580db13de2b3c3ac84631592267432d4037959600dc02982ff0be1079610e884707810726566886718f600c43758c63008a151c0d78ceb192217cc24b413995962b2402a81cf08f6277409c41b998f606be63181cb0a8e06bc67540c9860e208a030c06d08be018441080c881eb33fc0d18aca813b1a7c493403195ae2b44359803115b22b44566809d01ea00c4568809d15b22a6c53b83890322066a04ecacb00622b445668ad903721d6454d86e91332266c35e819b06220c7431b8ac9011e027427e825083732b340188ad115b21ba454d830914a10146028862e825b2b643748a9b14a2166c2198251112a0c2439f81d10eb2239c31b40f58eb226643e9819a800b31ec6a78c63039634dc2d58acf000a190a00ec01d134d038663d8ac9106a04b2037c0e102d500a65658489005201bc1c88428818303042cd893f0c1900c65688b7f0061028614380a081c3166c15181c880c738045698e53124212540db8ed30155011e56b86e90baa22bc18e87d30c6e2b240478972806300c43598ad080632b2c5668ad115ae00c456980f5037213d40ae80e1008e02cc0c481e5094207a44ee8063159208740ee838701b507a65698acd0d7a00c43c0859b127e1e7c52885c483cb011c0598ad3159a00c456881b9077213d43c085cf0b3624fc219879f14a217120eecacb043a277452085e1009205f419e406395962b5c3748781077617441a9817d063a259c0ce8063033600d434882fa808f00c4568857301ea2b4c56581b9159a00c45688047094212ec56b804301c227741d9815d09ea0774564821d03ca2b4c566803115a22b5c06d41e585e20e1c0278a410bc201240be833c83bb12ec4028ad70dd21e041dd828706a6) (q (ReplayFast.packedGroup 6 0x174705824d0096179c06c8e5d1cbe394c3ab88cd025233ac0318735042a2b2202ec03114c20402027c96501c900f6568803100862b343758ad914a2179a00dcad10d6600c400d804f165a2b2c01e8ad100ba15ca01ec03d15a22b3402e86bb005e2b4c4028ad70f0200c40f184e9006a1d7c07c405d95a21acc569802f090e385c018801b009e35e47008c630ade34dc0bb82670b262cb4021816d15ae2b4456686eb159633fc065810500ba00c40218acd15a21bac0d5405d80d23c0c0668e93007a24842cd805d021a125c361406983ae07641e480ec80c72b2c34f8cff1a6e35e4021816d159a318c480853d008231ec4338d4e80c3018456c404f95b22b440218acd00621bac52885e680872b44359804315ae2b34568878115a600c4375804f127e166c219880509d21aec0ed829902561d7c29b8628809f2b4c568802f159a2b5c0348805008628640508c7b1592018c56c896309c23b4c018801b15963c0c34f84871c2e318c2b78cff01961bb403d8e011af2099c2c98d37106e28f447587bd03ae0764596831b077200f402788210d7a1ff424986ab016233ac0808e930a7a382c12687570096397c042846b012239a473940698036018c56c83010a2200c4596833880c7010c568857280c32a6c140404380861acc568405d8ade33ac08080ff020a0aca021c0691e062b4c01784871c2e01746bc8e0118c615bc69b817704ce164c5658cff019602b441b8a3d11d61ef45688ad71dc62b3402180691e0600c45688acd0f02006c02e8acb00ce2b4c01784871c2e35e47008c630ade34dc0bb82670b2633fc06580ad106e28f447587bd165a2b5c771807d063600f441086bd00c63a4c0308ad115ae0372030ced313ba1aac675810100de382c1268757026e397c73480c28087394c49084950dae0abc7698e930b460c6c29d85bb0086018477d818108d639a433a404380362b5c568802f159a2a6c021407d805e2b44569805d060201a47818031159a1e0400d8acb00ce121c70b8d791c02318c2b78d3702ee099c2c98cff019602b441b8a3d11d61ef40ae8ee315ae130412e86ab1d2633ac0808e0b049a012c041807d15a22a6c01884c709822b343c0801b00ce00bc569880515ae1bac51483f509521aec35e875f02ce0494188891b0b1a10fc41f88ef056d01f676989dd063601bc29d85bb0eae39a40ad406f99fe2b2c6bc802f15a6201400d8ad7159a318c03e8acb0d3e33fc6bc801b159a00c463181df10ce05d40378ac880fb353c020890113ce17f4070886f0fbe259c0be86f680df31ec249853c80d300c400d805d03ae076456585110a95019e0e7821d108e03e202ecad115b22a6c569880515ae2b343c080310dd624fc2cd8433112a0be452884310cf20b443ac812b0a6e01ba00dcad315ae2b3400d89211da62b4421984951ca62b3c24c8c630ade353403e802f1c02036c36b8e9300ba123c0f0831b159633fc77180cb0dda169c08285810fee0abc19885a30a7616ec0448ad315ae2b3400d806715a210cc567805d03c20ee42478acb0e8602fc05984fb005e166c49f878100621bac23280690d9200d4334857501e2092c04b8299085a1c32044cf0300c23bec0c0846b1cd219d202ec02f15a62b5c566801b15a22b3c379843300621bac02e8ad309f6201456786f30b3624fc3c08a1f0c82066414c88930f3a061405e87c90e8216dc38789650289017602e84e9033501765698ad7159a006c490831b1dc601747818ad1005e1b5c7498acf01b620147698495127e394c033849918c615bc6a6807d006238045658cff0d3e032c37685a7020a16043fb82af0662168c29d85bb00c23bec0c0846b05b2397412681010282280c0bf81b880bb2b445698ad7159e1bcc02e84e9033501760188acd005e2b4456b8ad312ea2b2c27d8acf100a166c49f87810dd601a43c9879b006a025c28c822d12aa141c02e406995a62b5c566801b12420c6c7718ad108ca019c1df802f0a221b5c7498acf01b620147698495127e394c24c8c630ade353403e80311c022b2c67f869f0df6032c69b8a670dda169c082824d03ce16043fb8d7910b2397419881c905b2168c2d5846b04d624040c080890eae3bec2e180ae80372b4c01784871c2e2b345688069104200c4567806713661a642c98e0118c615bc24c8acb19fe032c08288eb0f7a2b5c00d86bd00c63a4c6bc84c11e0635343558ceb0202382c126804b010602745688acf15ae06a204eced30a7604cc052817108d61d5c72f808480d32b443598e01159a2b3c24c8c630ade353403e8acb19fe032c37685a70b0200c403381050fee00bc569801b100a3c0c56b8ad10dd61384034809d01521e6401a8ac918f61c5c0648189019e2b44569871700c62b5a067ce9301a61fb453f8a1901a21aec06740d395961a7c56784990ade353403e8cff01961bb42d38581020a1fdc08682150a8e0502064cad100362b4c5668acb006200bc56b80671e06318c2b78acf093233fc06581051c02353403e86ed0b4e16043fb8069013a02a401a8717100a032453f8a190d1a0fcc16385af0a561502064c069013a2b345658ad1006200bc56b806700363c0c631856f159e126467f80cb020a38046a6807d0dda169c2c087f701521e6463d80c91d261a7c5698805021a05040d7893e819f1a3417385b511d2) (ReplayFast.packedGroup 6 0x1e1c11d803e8093138412383b908de29241d9889b113e1bac51082f70bf610142c580491482089c2cd86c8805f2b2c0028513159a2b4400a801b10ce092402684e1048e11bc1e386b9005e1a5409c839f04f212fc32e818a805f2b2c0028513159a1444781804d0036005427083b9008609246bc8c630ade2b2c67f80cb0dda1a7c67581cb137a247c4e986811a6e219c63d853d1c1a203432c80e91c2e248c2a98109000a13841dc801b08de091c1fb814b078e2b4456b804f0dba0c043c086d70de6166c36485711d26066c3a3874114ba0364000861b1cbe059401781d9149101365688ad700831af4401403b95a21bcc35e87d6802b00543558ad0804b2b342cd894310ad005669b8c6319d603fc6a0856f015a20dc002803b0a26005456684991ca62b5c73484950a223c0c5688d7912ea248c37980250dae274c67f854f1d26011445980410aa619d4198846b0b420cb405283b5033500ee56b803b1126225c0cd8ad0807711cc01d404195961a7c0f381b50cb60a84706403b80761b5c568403b98c615bc69b80ad00822b2c67f80cb106e05dc00a8acd0932350434f8ceb03960d1443d826d092a00ec72980051dc6006c749802d1e062b446bc886705fa31ec2a98331009a3b4c18d83b900ae1f54021853d1c1a06d473480aa80af0c6c7698e5318c615bc69b80ad019620dc00a8acd0932350434f8ceb03960d1443d817704da0bf42a983310f021b74002801b005a3c0c749859b1dc6179c294874902ea124c29e8e0d036a39a4055404d8de6171a020c6b315a100ee56b801515a200965668a9b0de61af4404401595a22b5c00a8acc802f1d7c4f9401598c615bc5678005008234dc0bb80ad1af2075c375859b0f0201ac10e815d05e200ec70b849509ea394c00d86d70e7201341da892100ba015c0af80e31c0633ac3af8267005a092417b80ff1e06068415d82350ea228f404c8031002a168c00b851312a205f435e819b00720a6431b87610049005e00282bb1242380c7058e1f0f02166c071875f14be13940af801b0e7201a44ac89c70f7e005c075404d800a0ee403582f1159e01040eb801b0e721bac2cd8781043a057427a82f704e211bc11e823500e21b2449a822707221784359868880830014567806b043a24cc047804d00820ed40cd40418d5600141dc803b0dae3a4c567806b02ba13d410e83870b361e041788e171a9e394c631856f003633ac34f802d0492029c138846f01fe3c0c0b287390dda1d44000823d046a34dc03d83651a8205a46ab80490d6633fc020858b0396098c0388d7905fa09b404c86e90d360c8c018860f0a2610cc701810e80d71acc56540698b361e0424a8e5301c61d7c031879f11223a4c04f40638f02166c29484e50f52265c2a8405d8dd6113a01dcacf0d66196a002c005159900e60c38aca800b00143598ad0800b2b2c34f8ad900ba28bc5688ad714c233ac0348acf000a2b2c56c805d145e2b443c086e900d22b3c0f28a6100c6006c2378ad700d601bc1e8803d112a166c52886b900750016729812d112a0b441288e0313de1d644cc80391d2604fc564865b18c615bc5658cff01961bb40e589bd123e01ec203826d0fee0cc402e8a2f00c60c6c7698ee313da3c0c002807280772b3c0ae869d09ca14a40a58227007501be5688ad915ae017451786e906122942035cac915a22b6456b831d0d761af40e8831113dd01a656b8ad115b201a43ac89990fa62812034cad715a22b6453b805d145e0e240c8819a80c72b440a78ad680bb2b44359805c807329442cd88951256235401c88e1103d018600d835680bb318c2b78acb19fe032c376807b15ae2b440a7831b1da62b6454d80611dc61a7c02e8ad715a22b2c56c8a9b0dd2018c03780690eb201aa034c15d00c2087400d824900262b5c568814f08de2b6454d87810dd211cc35d86bd02fa0c44034806b07a207441c5816f0b1a05940a38a5100761a74113852880df2b5c56784ea80bb394c096889500ba27bc7018acf1276160432d86d71d2635e423989ed13a633ac78187f703960cc40e6807280d72b641848a5080d32b643e981d10225018e56b8ad10dad01865648ad915ae0c745688a9b0df21aec0e8873c803b0074132405d95b22944371811480970a0c2f740398dde00e447388d480871fe4035403b93ea00ea006c00d022d00f6237838a8063385c03b402f959e353424c892480372b4c01784871c2e2b44018801b1af23804631856f009634dc0bb82670b26010c0b68821007a2b5c28886b3159633fc065810511d61ef402e824d1c16387c41286ab19d6033474989631da63c0c26080b301760cdc0308d4f008224043ab8e5f00c600bc0258ad3159a2b44018801b104200f456b85110d660174126804302da35e46318d370d5633ac0308d4f008224043ab8e5f090e385c700856f02ee099c2c98acb19fe032c08288eb0f7a382c70f8825019a3a4c34f89631da63c0c24f84c1016602ec19b8189010a11ac24a81d301222b2463d82150749018e7298495034d01865698ad1007a2b5c35e86bb0a81012e5688ad7007a00c43758060807b2b443598ad3005e121c70b8ad10062006c6bc8e0118c615bc01e8d3702ee099c2c986eb15ae208428880cd1d26010c781849f098206245658cff0196041447587bd00962b4456b80dc8097))) (q (ReplayFast.packedGroup 6 0x15bc00d8ac918f21cd42e887090452259c0068349007a1bb449d807b13a60054026804f1da600745a4830f00a639a404986d509fe26a44e0898119fe00d42d4853b02a60ee407c80691a6e04c407a818902da1c140a48022803b2b4456b8acf1592174400287090452259c3c0859b14321fb401e804f1da60134631856f18f21cd400686ed00f624ec6bc89d3002a0d2470b8d4f099a12547298e93003a2b2411488930335007602986d509fe26a44e08cff006a16a40a983b9033a01a469b86e514aa03d402388210e0a1ed409a81b70d4a240467580fb05c6007429d802880472404011402985b2170c0144053959208a435d8394809f0ed41f68166809b1da40b040438d76146c0b3403d81ae219406f80e68077245407b84e50c2a1b140fd40338b3623343e040079c2e318c2b780ff0dda006c04c859313a6053400340239ca6008c739808108d6046400c40318036318c0118291136d00a623587650025009e72980231ce6020423581190027021c04d804d0026063a011ce170285006676980870136013412d801380b60c6c02b40058036004c002802d15961acc568401380261acc568401395ae00141dc8acd007a01845678acb02ba004c564801b003214242868b4915a217443c08967004e288407c806700a600d435e86bb0d7208a40248299072a00043f288630be2063401986910a4212142c581bf049610dc011819e804f318c2b7801315921cd463c800d0dda01843a8807b159633fc0a9806d159a00ec136803d000a00646bc8d4f00d22b3c0138d3700621c142a98b490a260c6c7698e931dc629247298495005201b4566803d000a00645a48061159e009c524859b092a394c1dc84f5099e318c2b7801315921cd463c800d0dda1d4403d8acb19fe054c01d826d1af2353c0348d3700621c142a98ad10f021744289831b1da63a4c0ae8ee3003609e42158a2b02aa39a41ef83db13020d0c29d864d0b7601340c7805b00ae0604235867502c606dc0278e03120224bc3c681d48053079c07d853b0b7601340c7805b00ae06042358e690ce9009e0028ad10f02004c56485d10a260ee40308acf1596057427a831d098200843748a3f0336147c0fe83870d7200d4014804312ce0e54179401998c615bc0098ac90e6a31e400686ed00c21d4403d8acb19fe054c0368acd007609b418d8ed3007a3a4c6a780691dc601ac7298495003234dc0188ad11af21c142a9802700be00140308053159d017e0f380fb0a7616ec026825b00b6015c0c0846b1cd219d2013cc630ade004c564873518f2003437680610ea201ec5658cff02a601b4566803b04da353c567803d003234dc018806900d635e4382855315a21254729831b1da63a4c0028ee31cd2260429d85bb009a096c02d8057030211ac33a81e7036e02e47014019807a2b340358acb00262b2418e879f14a22b442e88a9b0f021ba402f8a3f098a292c06085511286251449c80270df2008400c851f009207441ca80350fca290c09e8302804f00141dc8061159e2b2c0ae84f50036122413c885300a61104013819480d700141dc8acb00c22b3c27a80131592006c180837d0b9e0c7c5688a2100d60c7454d85d106e61af435d819b147e05f429c81d106220e5400087e50a421bdc2f8882d005d01b656b801315922b445668229076a066a035c061159e0014029403d95ae2b340098ac90079014e3c08acb03ae0764033805280d3003403a4061959a004c4338ac8802327142df804d031e016c18d8056801f003c00888a880bf2b3437481aa80bb15bc065811680af3bec063404f9c1a2032026cf0300d9001e003891e809726f448f401d803a288a024c0f315a1011e1a481a4801309040044043943201fa01ec0c515a100ee00680d48063068c0a8402f80962b4a010c6bb15a100561368098802700140098acf09ea008400a801b07722b5c2e78a2115a207c436b401380262b3456b803a80432b4435980050026008426084b1159608740ae802f159a004c56b803a805f0e1c565802f000a004c00d8015004212ec250803d03b900be0028acd0026130456b8ad1008e00840ae801b097600bc5278ad10dea22b40cd402f85e200bc00082f71212051c2f2402f83362b42010c01315ae2b3c566803a8027004c3598ad08027005401780050772004c13f8ace8027004c3558ad080272b2c5668049009a00140808acb18c615bc67f80cb00262b3424c81051c2e183c376863500f609b42a98031002a138400d824708de0f1c69b869f0772010c675802f1cd22b5c5688d7910ce31ec29e8e0d0cb203a404180571af22b4418d8015000a3b4c771801b18c6076402f8d4d07a6046c72f808504d616ec027895b00422a8c2ee892b0d7a1cca02bc6d70e7207c2027c31b1d2622d4781815a809b0054017800507722432024c489002a001400d869515a21e04017830106fa01841cf827908021c441ba80b715460f3c0ac81b30d9a1912009c0130d662b42009c01315ae2b440d4401395962b3c00282f10036005456b8ad1005e09240d685f100261b5a017c02f0d662b42017cad10d562b345688acb0f02001400a801b060200bc56784f5043a0574024802f159a2b440028acb05e2006c12481a10d7a1aec35c8acf02ba087427a8ad70f0200541da859b0532066c3af832302be10fc113808f12da) (q (ReplayFast.packedGroup 6 0x1400086bb0d7a1502000c01b00122b444338ac9000e0c041be8ad7048e1384237800b04f21bcc020819b078e000440e400b800e002456888590f2e2b2c01a88671592002c56b8ad10081002e00d800514322b4435e86bb1596092436e8ad70f02166c00882990de6011c0cd88f306920e543c580df1382233401d400980362b4400485d5000a001c2e88ac9001a2b3c2b983010492066c00085f1149100260048007001a2b445678ad7012a002c00284cc80170c043c08a4900ce00da004c01b08de001c0068acf001e0924004800b0025004635e86bb003611bc27082470f0200142cd82990f4a231c46487750336097c0b783c5126d002e0028ad715a21332004c007001a003c35c8ad10d7a1aec0058ad705e20022007c00d159e001c1808ad715a21e040028ac9002200545688ad7001d005600a89c9006a03e45244015803611bc01780138036091c180800514920ee444d8a2104a617c2004c01b04922b3c10e815d0072068456784f50f02006c2cd83b50532097c00b815f011e0d74113801f001205a2008c5d1000a28643c086e9063a00840ce8395006a26a2007c0050e1208a4027400d95961acc568400b8d662b42003cad10d7a2b44008819715ae002c006800f1da61bcc002886718f62b2436e8499099a12542cd8e531af23a4c631856f0036092434f800704f20e7c02a83170d661aec3558b7f033633fc4918541053233ac01580010032011470186ed01fa012c6a680ef13a626bc22487f71166155c0db846905c603ec16c853b08d6004c3b28e691ce5001e5688ad70016003434f8011001e3b4c37980050692219c63d84951ca635e47498c630ade1acc35d86ab16fe066c67f8299072a011c675802b1246230402280070dda092c02589d3002a17dc6488a2503ce03ec29d8c7b19fe1a7c6318ceb144a2b4456b80051da6133469b853d1cd2009a00ac00515ae1fb450c801b08de29fc56886dd0b361e041dc89350d9212ac3a28649023a0702008c00b10ce2b24008839f003609e4568885915ae003437980050d761dc4355819b0d72150414c8001002a007418b847b097d007600d846f000a29fc36e859b0f0212dc3d2860d0032040c32481b10a4a17840b9812102d6100c3ec40118022001456b87ed15a2002c0068859006a1e6c3c986f306921b743c086bb0ee20e5409e80248023166c56887810c1a12dc0028ad70fda2864005800d10b200d43cd87930de60d2436e86bb0ee20a641ca88f3027a04ec3bb895c801f1bcc00286bb072a010a006c6b31595002e56886bd15a21aec005800d073e006c5678ad715a200440078001003a17440cb802300aa081a011cad10d662b2a00ecad715a22b3c005800d0022003c000801515a21acc565401580aa08741cf801b04f20ecc12484bf02ca022c18b808d022212da007cb4910420a641cf801b04f2166c3c0825f0ebe16cc0b38017131206740b7808f001e2b2c23786b9039e0f1402a83b30bd60194083808b068608e40934011959e006c005800d0022000400e8015159500763598ad08033240c34240158766060a008cad70532002c006801b04f22b3c568825f0ebe059c008816f00522b2a008c6b315a1003e1cf80b700a1003600d800b04f22b3c56b8ad1000a2b241148349001a14342848095001e0a640b385c115ae00145658ad1104208a42e8859b0f02006c1da88c1026a11bc12586b9007e23f416f82e105920d540e38754801f028c024400d802a39a46bc8c630ade31e45648735001a24ec4e9884915ae2b4411480050b82380c3fb80111da6003c0058d4f092a394c74989810a762b5c5688ac9045200142e08e0302ce0a641a4873518f2006c13c82e5099a12547298d791d26318c50c8395008e23044e0824b071a252c0b686b319fe054c03488b3036e19d423580190eca39cc4db8469120234dc07a401595ae2b24051804880232b441f68ad115ae2b2411483b502cd003e56886b31595002e56886bd15a22b5c00588971126066a005c01d159e008c005801b04920ecc00786bb15a1003e568875f00020bc40b2400b95a2008c00e8acf0036002c12f800104920ecc1788164801700f45688821009a33fc0058c630ade017449d8d7913a60054011800514322b5c26684951ca63a4c3c0819d14c21aec01a8ceb12321a7c0e58c7b039a079c07d80531ca62b5c24a804d19fe002c631856f00ba24ec6bc89d3002a2b444108a6119d6072c011869f039a079c07d87810d722b3c1d9801b003a09242378b49043a385c6a78005099a166c74989210b8e380c0b786a50e7205942f58031001e00fc47e82d91282113403c846b02d20cb400884210c02089c0af401180221d947348e7280a73b4c29d805305b211ac00987651cd239ca029cc6300ba072c0e680051432246463d8e171a9e394c01886a51c0620140f1403d95a2014c2ea8773032e00740118ad7000a286401e86bb0729014e00e8acf0046006c1388023003a2b5c56886bb000a2b3c26680530dd613d44654053800a2864567805302de02d41ca803c80a70ecc00d8739005101363598ad0807b00143f68acf0b361e0400d83b304e2255c29c859907720bc43368739131625a2014c01b049209c41e2866d00c5008e56886b3159500760028ad70fda28646a78acf15a2133424a859b1ca635e4749878118c6) (ReplayFast.packedGroup 2 0x2b340018ad100022b64374800500b22b5a000c0010d662b2a000c01b005a0002001cad100061acc5654001959a2b4456b86d715ae2b44002800115b21ba402c40018012001c56880010baa2b5c005819b0f02006c23780051156052c01988c080172b4456b81c3076900060048ad115ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800002080000000080020000000000000a0084000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800002080000000080020000000000000a0084000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800002080000000080020000000000000a0084000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 86, 91, 101, 103, 157, 171, 207, 213, 235] 0x800002080000000080020000000000000a0084000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
