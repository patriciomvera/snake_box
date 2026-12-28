import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe0dba372)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0xd55a3246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb5d64234)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcdd94242)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x202384688a1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5388)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11d88a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf45e1258)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c31847) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c437831) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10e1f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe3dc024e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1101a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x17a2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21c434865) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c244)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1298a2)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc2d7e23c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a855)) (.fork (leaf 0xde19c31827) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c64869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10a16f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0xf61ac3182b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124818)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb7d68236)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c69897)) (.fork (leaf 0xd219c32829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728e3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644b889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12223c46889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc33837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d638c5586b)) (.fork (leaf 0x18622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x128820)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12589a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf25dd256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x10e1a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1161ed)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x123816)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeadce252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12789e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd5da4346)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb6d66234)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x5)) (.fork (leaf 0x17627c4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 10 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3646b897)) (.fork (leaf 0xf21a433865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x111197) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc638a)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbfd782ee)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf55e3258)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1bc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x12622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe45c124e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2a853)) (.fork (leaf 0x1161a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148860))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf15db256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21a432829) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10e1ed)) (.fork (leaf 0x13a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd259d338)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe9dcc252)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b736c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xee19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c437869) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe35bf24e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba16c2684b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd7da8248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b826)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x1b22644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc838e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12681c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e80c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x121892)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xea1cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe5dc4250)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd219c32863)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da39452865)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12c8a8)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd45a1246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4d62234)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62744d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12a824)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe05b9370)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfbdf025c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a855)) (.fork (leaf 0xd219c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12781e)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac738af)) (.fork (leaf 0x10e18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x109159) (leaf 0xd5da4246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb6565234)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a433865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda19416825)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe6dc6250)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1da1b43284d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239434865)) (.fork (leaf 0x1d62bc568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11218f) (leaf 0x142854))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de39c63867)) (.fork (leaf 0x1ea1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4d897) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf4de2258)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce19c31827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe3dc037e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1111a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239462865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5b036)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf0dda256)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c336)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb255d2b8)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe95cb252)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b724c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c43786d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe37a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x124898)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb8569236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x87)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c69897)) (.fork (leaf 0x1d21a433865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac738e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc157b2f4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f88f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc33847) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d632c5586b)) (.fork (leaf 0x14624c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121812)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1288a0)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca15426845) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdb5af24a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x12c828)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d21a432829) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1111a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x123896)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4561234)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1340e80d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235462855)) (.fork (leaf 0x1ce1a433827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd65a5348)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439865) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11b806)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x85)) (.fork (leaf 0x1b627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1d239c728e3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x114197) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe75c7250)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11518f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b81f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf5de4258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be35c678c7)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c1380)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12581a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x6704e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf1ddc256)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x720dc1a833)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1121ed)) (.fork (leaf 0x19a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd2d9e33a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb355f2bc)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea5cd252)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfadee25c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba35462855)) (.fork (leaf 0xce18c23827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1e9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x114621440))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ae2644b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe35bf37c)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x10d1a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb155b2b4)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x129822)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12689c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11e88c)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcd593242)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22e454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x10d18f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea39462865)) (.fork (leaf 0xea1942a835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf3de0258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2744680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd4da2246)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a8a4)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe0dba24c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4781f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfbdf03de)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6e3ab883087b320e454d883687ab26743ed88308317062c4e843b3917a22fc13943b18f961f1413b43af93ae1e244a087b8875b26744ed43ab8bb627321d4c4f11356274a1d0c84107410e8e18b831904e108fe11f881b0743211413b439f8bbe27321cdc9d309de0e5604881ee81db03b4077827486f728f435c436d8fb21f74139436b93a607e451681f486cb02444d089d286c71efc4eb423f93b2205c11f881a86c30c3c185827086bf0a2c1694313862a0c4c138435d9d1a3a72164c2c919a50d5e1648cd086ab0b246674351859233321a5c2c919950a5e14b8be686930a5c5f24343852e2f8a1a0c29717c10cf614b8bde85430a845ec433585422f5a191c2a117a90c7e1508bd2863b0a845e842a5854a2eea17cc2a517710bde1528bb685eb0a945da42f3854a2eca178c00b17550bbe1638b5285db0b1c5a842eb858e2d3a174c2c716990b9e1538b30855b0ab459042e5855a2c7a160c2c116250b2e1608b1085472c0c16582a315e90b8e1658af085c3271c3a242df938e18da16ec9cb0b450b6e4e5855c85b3271c2a042d7933a0b563ac88e885a70e0c1b842d18c32186c4f340e381c6273a167cce70eb633a2164ccc7000233220c3c18713a10b0e4a089d6855723044618272804f0ad401382bc85532ca459580898b1a02244ec42a5975e09f45d842a1979a2f3c09ac64913a204d432589d2853f2ef45128bbe852f2f6c1408bdc852b170c4ea40d397362e645b68a1d16dd03465c180d11709002e0058b9517062e140af800b058a0b1c5ca80d316862d4c5b2800b058e0a9c5ca80d3172e2dec5be8b6d16de2d845a882cf1681057e5ab8a1b16b1034e5c28b831672284459d400b85a2034c1638b55058a2d1c1618b37055a2c9c0af8297053e0a84152829500163a6c74c8ab68017002c5624295852a2b4a152c2a915b90a861528aea853f0a8457d4297852e2c2a0afc2ab1631034e16382c5054e0ab41608b6916d62d5c5ac8b5316862d1459c8b3b16662c8458980d305460a7c5798af515de2b8c0af8ae081a72c0c57e8aff01a60b22168c2c7058a0a9c5bf8b8116da2dbc1668b6516a62d14167cb311652282c59542cd96de2db45ab8a1716b10b2e1658adf04f22b82165c29f15c50b262f989ce858f2d2413f8b4a858b0a9c1618b34854f0b1416382a705460a7c5828b0715fe2bcc57a8aef15c6052457042c785822c52162c2ad16450b0e16182c105562c5a161c2ad16490b065868003161d0ab658d827b16390aae14b82a716110a5e150829715f10a8615282a115d10a9615482a515b50aa615482ab1d323a5c55a42ab80162b0a154c29515a10a9e14b82a315ed0a5e150829715cd0a8615282a115b10a9615282a71d2e3a5455942a780162b02152c295159d0a8e14b829f15c90a5e150829715ad0a8615082a31d2a3a4c55842a380162afa150c29515990a7e14b8ad5053e0a847488e8f15590a860058aba853f0a545644297852e0a7c7498e91155d0a7e0058abc852f2b2c14ac9c9158d002e4e28ab880130024535800a85270024534800a850f0024533800a850b0024532800a8507002452d800a800f0024520800a800b00144fb8006850300144fa800684ff00144f98006800700144f88006800300044f7800284fb00044f6800284f700044f5800284f300044f4800284ef272c4e389e284eb27244e289e084e7271c4e589de84e327144e489dc84df2704005426d937e002a135c9bd001509a64dc800a84cf26c40054265935e002a130c955001509364a9800a8497227c00542498ed2001a122c767000d090e3b2800684831d8c003423f8ec2001a11ec75f000d08de3ae8006845f1cac00142218e52000a10ec72700050866391800a842f197c00342138cba001a107c65b000d081632c800683db195c00341eb8c62000a0f4c62f0005079e316800283cb16c400341e38b5e001a0efc5ad000d069e2d58006834b16a400341a18aee000a0c9c575000d05fe2b9800682fb15c4003417b8ade001a0b9c56d000d05962b5800682c715a400341618a62000a0afc52f000505262968002828f001c2958004828b001c29480048287001c29380048283001c2928004827f001c2918004827b001c29080048277000c28f80008273000c28e8000826f000c28d80008257000c28c80008213000c28b80008207000c28a80008203144400440fb8a1e002207bc50d0011037627c800881af13d400440c589e60022061c48f001103062468008817f0ec400440a7875e0022052c27d0009028e13d8004814309e4002409f84ee001204ec2750009026e1398004813309bc002409784da001204ac23f0011020611e800880df0524002406d828e0012035c145000901a60a1800480cf05040024065827e0012031c13d0009017e09d800480bb04dc002405b814e001202cc0a50009015e051800480ab02840024053813e0012028c09d0009013604d8004809702640024049812e0012022c0950009010e0368000807f01a4000402f80ce0002015c065000100a60318000804f016c002402580b20012011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x273a0afc0090a25047e08f81ed03ce0b7a058c2f701622e8c5d28b9b1732034c0af80b11746034c5cc8b9b174a185c5c28b8916e60b045ab829516b1057e4e680f517062e245b982c116ae02dc5ac40b18cb60bac5c28b8302be0bac5c1868b0cb602c41608b7516b60ba430f82a905ca0b2c31982e315da27f4577468b85d62e0c32d89cd16de2dcc05882c082bf2db45b9815f058102c65ab80b116b11a066c685331b1d19e64ea8a8b0ded19c64ed899f0d4e171a336c0bb017209c2334c9cd0df6162c1d543d58eb20f52332c9d1024e06540c84663939e08cc02380de8cc3306c3468c1c8cbf0f0413840e581ca273a319c63316010bae1758b8c88ff11fc730465d88fe397a32dc2eb171d0aa61548b2c8c3f187c59e465993ae24f448e826106c5195e71d89451c79194663686e118dd192e6c688471b1d026e15a809b056d1926656823b1955191e63d8c7d18da31bc6308a3f18b118de69d87cd1a7918d61b78a1506f1178e15e89fb057117361d184be8aab096c4ec404f809e15544e7418f831e2742249c131025e274c38789d0867325dc4b889e685e30dd4526836e85db096c26f83ea85cf210c41f89e6859b095c21383ee858f096c26683ea858b259c3ed89d8854f274c0fd81f6854b199c336827284772754152823b0e2e2742152c71b139d0a862ce8600853f124c4ed42978672211c4ec40d18cfa19fc13940cf877a11541f540bd8cf219c4139400b853e18d414b82a1055a2f2c15282ed05ce002c15382c5058e2eac5cc8bad16ae0b340678b5916ae2e6c5cc8b29165602f42e689cc819f2cc45a280d116b22d5c5cd8b9916722cec06785e3139d03465a98b4116a22d9c5bd80d117210b9e1738b6105e2034c5bb42ed85e2034c1768b7b1726002c5d646358c4a2fca14fcc05180618d414f8bf48c6b0ab45e3833506920be63128bf0855b0be431a82eb17260ab41768b7c8c6b2ea41758b8d17062e145d38b9b143e2e62175c2ad16f22ddc16682c185462d72156c2a305ce2d8a151c2eb0c6a18dc15682c10c660a8a31bc2a9165d18d630f8b3e8c67275c31989cf15fa155457f463395fa013c57f46319972001c65d462f99ea001467b462d9a060a3c682462b8c56273c6e383a71b9118ae6e388951b91134671884631c6511fe23f8e5d09a2396a23fc47f13b518a673e82931cfd0bbe74280091d0d0bb61738b6705de187c1628b4285cf0bb431482a905cd18a630f8b4085532ca415489cd010e2caa312cbe90d0227520f7c1ef13a5188e4e881990082062a30fcb3901262cea30dcb991736189c31082768c3334d46a58d2f1a49180e13b85f984fe09d22f5c001051217aa2f9c24504ed17ae12882468bbf161435c44319c2a10c470b45dd871617422edc7e90b0215e22e9c13501261b240f745d18f061e241b845cf902a27622e4c30905fe09d22e3c9db12c22a844b441f983f2274a2e1c27b0b6a01d403845b5808a012c0ea44b98972276a2d8c9db133a22d44b045af915e22c41394569939e18142b485ad8c2209da2d5c1ab035a09c22d1c2bd004e0fcc1f580a30b4516a64bc88a712d5168e03482748b43025c13a459f8eb220ea2c6c38b071a15f62ee89cc8aef28340ec41db83fa045c0ed4575835a01c22b9c7810f0e09ca2a0c0af139d013e2a0804f13a115c622b83bf07d515be213842904e90f3e1e883cf04e115b644a89ce8ad7276440d8a95103915a64e78605034a18022aec81713b1092641d82491061156e0fe81f680bf07bc0fa805f0ab307fc13a4557810a031a2a9c6230c4a279a2a6c8fd11f223dc47d82770c3a187c4f345499c2a23fc70b4421823210822a1c42902320fc22a0c55713ad0846636821118dd14f62c085d688131fec204447f9cb6397423f897f13b114d64ea87110d4e1bda299c853109a09da298c66113a914be26f83248a5b28a40c6452b920224144f3452988a62582293c8b9116e09ca292cc21186d148e636820318dd1486538860a8a3f26743f987570a3b20ec53c883481cf039c4e7451b877a103224ac3b7092914663ab82728a2f184c34987248a2b27440c88a2b031514464768a9911e1143e32188e88a1b39141428e468493077c124450b877a12f2283ce151c2e24244858276891b1d644ce848c81d3273c11980e889f703a44e740938126167c4e744f99abe35d227bcdd50506375a255ce67095513d626784b689e7295c25d44e98daa274a270c3bd096913763aa822f11dd13664ea85c10ded11e623c8e70895711e47374485890a276224bc8f911ee279a24ac4cd0979124e25e8a39096512464cf864111d111ee4ce847a891f16d42bc448d88a620c2245c4d3035e12e2244c4d30971121e4ed84ef081912161948a470655120e70a842b1c2d11fe72d84e11cb911ee3ac883088f339ac1438e6c88eb29641bb446d88da273a238c6b10d5e09ca229c7f508a511b63008a7d0c05119e45a82d688a71fcc139419183222742226c7c70f92279a217c7530f7110861f78a4707e110364ed81af0819104641c8aa5106509261248276840f31b41038c6e881f275c3dd8a9d0f7108fe11f89d8881b133c25d440b87660b5a204c7f904e5100e35389da87ff0a1c27d4093812616844e943e7896e276a1f2c3eb07e601a4213827487c327440998473030d0f7e4e9812703f1)) (q (ReplayFast.packedGroup 6 0x1c141648c8d05d21c1c3af8c650646346c318876318f618b46a3871709f232446ad8d6f05ea0d0468e8d331a9235746b8876b1b0e1e246cd878f1b5e1e4c1aa87b51bde11e46fe83351c1a0bbc70e84ab0c561c8a3dbcdf51c151e5e6fa8e0686a337a46de83508e8f364c6d347319ad2360a38dcd691af91c5e6a08d56859f0b3c69546319a2a34aa316cd151a610c8e318832285cb0b9431647078c6218b2382cc7319111c0e6398c8e8c5318a462e4701988e317237bcc4718c518963128c3685e70bcc60946e997f2304a372c2f318191b8e5fc8c0c8dc31b8438d8d948dc30d2c38b8d7e86970d2c3838d6a86970c7c3818d58863f0c7c3808d42863f0b3c37b8d2c859f0b3c172831f06963372167c2cf1a2d0b9631982e50dd23282319c6330dca322a319c6330dc631d2319c6290dc2317a314c6290c663122314c6250c5230e2350c00113ae1d543e087970e61189619e862518450cf6179833d181d0bce18e82f317f5145e38280070a2d0bfe18487cf0faa0bfc301448f8fea15fc13d86a10b32123a394c89d0e8d159e44e85668acb25442b24653935a194a31dc9ad0c7516964d685a48ac326dc2b04639936a264230fc9b5121d14364da863889a326d449a42a385461ca2165c2a317120b2c30f8ba0863b0a8c18e850d171511fe268847e8e3f1c7c23f472589a21c923dac71f0e491ece7098e228f63384471147a59c2638823c9ce111c411e466f88e028f1f37c470047899b660d5a3bdcd8b1b411dd66c48da08ed7362c6cf47699b12367a3b3cd5f1aed1d966b08d748ec734dc6a647619a72353a3afc3431a410b2664a82c88ebb325c164475b98d631fa3a2cc6918fd1cce6358c808e5f30fc629472d98823152005c00b185d1cae0058c2c8e532e2418e42a38e520a8c5af472996b62dd2177ce7505dd0d2673982ee866b39d473c42f99ce639e2058c0b1182d0b8e0588c14801702c40058c18855b0b8c5fe40b18e520be41a4833501620ab45e4472985c63002393c2e317fd0bbe73b82ee88f339a423c447f9cb211fa392ce5708fd197672a865c8e47394c32e44d19c5e134238fce2d09a1176e71585da8c5738a42ed45a99c4e16a21abcdc506ad0d566e1835489ef370427b862b1b9d13de27b8ddc8e3735ec38bcd670e0f3554381cd3f0e0334a437bc2cf1a250d0e67283428683338c1a0432399c20c8a317ccdf064518b666d831e859f0d2c316862f19b20b3c675462f8c5e33e2316c62d1a0d0b2665482c885eb329c17a42e9994a0ba2324cca305d118c664f82e486971ba41a58631193a192465746318c6232f2374cc870dcb31c4371cc5b0dc33114319cc350c53307c312cc0b067b0bcc5fb431d973e0b2a179c61f0c4a0cf418e8bc1173a0bca312c62517d5187e5c3850d96b62dc2154caef05510d7657682a885df0d7417786291d050bbe1778e8a86bb0d7428686291d0114361778e8889a3143472184d11c7114362868e4c8bb7176c72084d11c6d176e2868e4a8b5316a471f84d11c6916a62868e4886af0d5c3158dd286af13dc6f0435586aa18ac6e8435589ee377a1a8c3510c5637321a8c4f71bb50d0e1a18351059e33ca1a8c62f1a010d0e3168d0e86830d041a182cf19e10d0e3178cfe868318b4686432386460d041678cee868318bc67e43238c5a342a18fc31f06460b3c67643238c5e33ea18fc62d1a110b26164831f0c9232da18fc63119890bd61ab82f50c9232d217ac63119850ba61aa82e90c9232ca174c63119810b961a882e50c9232c2172c631197d0b8e171834301622f1419142e38c4a2fba165c2cb06820c7c17a8bc2859718945f642a985d2187c15482e505960b8c31945a19b720e346db459f9122275a123c001057a009c2d08246858b133c27184df058913c6278859e80bf017c4e9457584f602442ba410b84fa0564096810a8adb00043bf87550e6115564bd898112fa15541f943a78b520e9c2b645a990ae0dd2055c27d0776044c085407184f602ac04880708aef09ec2ed41db83fa045c2bb81da8a17276c266850a884310a4210455b8b52276a2a9c9d3024e156a2a6c8f711f2154c2a6454191062244447854106ed002600489c28a7b27342dd853c8daf09ec24745d984761c7a0a5c9cd0bb229d41cf4129850210a409481950232052a25dc16b144205b225bc9db0976296425b40a984fe02a236ac4bb13b512ce25989da897b12f44ed46d38da6274a368c6d113a51b3e0038724864b0c944ec46cd80021cc2142c28512ad1b2e002876a8a131ee44eb429385261422065c0cb1399175e2eb89cc8bab17544e646c98bb22732361c6f713a916ce13f85b28d7b20744ec42dd81260b72326c1351396193235dc001048d1ade14188a28d6b1f044eb46b38f76275a355c7bd13ad1a4e13e810a864f0c9c4ec432986522762196c32d13b10cae19589d88d2309ec03840c7818e2732064c0c91399033606689cc805b09e4016418d831a2742347c281029506260c489d080c3000c03041f383e6274a0fac1f513a507c60f889d283ef07dc4e9468d852626ea345c96513b5196e4b489da8c1700244e1460992c2276a303c96b13b518164b389da8c03258c4ed40e181c2273a06fc0df139d12d625a89da8af3181c4e7451384f615e217bc60b139d0bae30089ce858318244e741ed8c0a) (q (ReplayFast.packedGroup 6 0x1a7c4be896c94271a9c4cf896c9423097c0674a0f800609da505c7570d9928264bd896c940f274c0fb8a0f03e506364e8818d1402063a502c22503a5280e08a83ea93fb097c39e8324929b253416b49fb8466061a4fbc8a713eb26744b649f3914e278a4f8c22913e119e633c86c3047606424f8c111004927be08c842907e927b6194832d00fa093c13849eb81060ca2024c0e30092037a4f4c50506bd278e4ce845312d9278669289d71a8a351c31b8d110c61277e4cf86088353031c02880c88347306c60e81a3035209d22d6c60f0b5927764e781ed14ee0b02079c255057903c607880f313c9272e052827489c3276c26684e0809f013c4eb4965884e095c1f441cb80ae01440e841c78396071c1f5493581a60c744b28b828487133c1214877850209da437c86f10ee279a458c25f0ee61b323c4c9d50b8219e232bc65712690ab64908c0913a22fd40b582ad1822309238fc6571161168632b871e86bb16843c4435186ba16841a845a98cae16a227bc5a109ed1c9e49087268e0f23b4383462f91da18ba1a0c8ed06811d7e476875e85c7248417149c992420ab2179c2a912420bca058c92101610d2e15488ed12420d2c6be42e5855223b449082e4859f0aa449088ed059d18a649082a90c510c7e154892111da0c7c6ab46e585522484372463392420aa4319462592420aa4312433d92420aa419e431d92420aa418e40d392420aa406942e986ba23b432b85a105d11cbe005872e8e5b002c39647b58cae1ed223fc65708fd1c9632b87248bb7195c2ed462b8cae18aa3c8c35d0f211e3e1ae878e86ab16841aa43578b4236d41ab49c786ba37b24e2c35d1bdd270e2dd85bf04e50e0643b868c819727340578381019527060988692804b05a4012816e937f09d42b7825707d926f62918c7a8ddb247c49289e68dd71bb43758276937709dc40e874f11dd26e63aa8902936f1f9c3f48272936b11cc0978186928b25e44a249b3831228c40c849b1807608943e549af9a760bfc69e49ad93ae15444a68508935731b410f8c6e93370a2414682709333276c35389a10c11265e2ca88348c2f2e6c30b8b988a6b275454385349323220c43040cd939a032450380cc8aaf273401d83970aad260e32b8e0f0e6a1ecc392862b12ff11e439184ab12fd1dce3b6877304e51cae493891c80172484395800b02d6301a005c2e300150d766f188bb1bc90aa61ae803d055126061cc89cc92ff39ec17749738062115c4b4c11d02d120560ca881492cf267c45a896c89031204239891c92cb2e6c07a8b98913f227c4e94963806200b24b0c57902ca0baa4abc9db134218124aac6130c2a279a2b4c9cf04ee152c2b440bd817a27424a9c9cf0c1e16442bc46d788e611422cbc5970dad25263ac88f490eb275c4a485510a110e661cc887513b1254601a802c929f064c0bf85d49297273c2ce846c928f01b413a4945914e1a2a121c4ef097d01ce04680728013266c00441df9062090c41d81df04ed24f64d089398b3a20c249ace0f0f6622c439ace1d1c3e120c7028e0885971cd436642a386120aca069c2a301a60b2a0cecd191a5d05ae60d819d183900de13a87bf006e05aa461c8c313ad24b61d0851d07b21d442c98276924716641394921977e04845de49159bf23822488c2f90691243e6218c4a920f23044814905823a0fc2004c9470011240e39c86cc8d57275c3558a9706c524066b28d6c91db335412f8cd68847109421146df9076077c41846d998da1bac63746d38db21b7a083c9d30db61b4a082cb9b17320414083827491cf09dc1d0874d10791b7e36f89e691cb36146cd407380e61a42121c9d70e9a20ec12186b491c7275c1d882770e9a1ad2470c923125a279a469cdfd11a3383470e48c38eb2250435a4297852e09d2458c7b50c5611e439182f909560d22211c42313c922ae3a9873b115e1b3236ec6dd04ed228e6258c609143160c289489f8dba1654368489d8afe144a44dc9cf0c1e164c2bc489989a612d244bc9d90e8626342ae48958b32144a3e9c7d30fa2279a059c0b3016a09c239fc93d123e24722b6c73f0ad9224622c803b056922260f98a2903e9221605980b507951b4e32086d290fb251c305487b927a21e6490891c84cb09944f3416b82d6288c0b8409b81361efc0b5485f836a06cc14c485d84521b0a339c6730cde09ca42dc15504e121561dd83b904e1213613885ab1085212e088812f0d25210e088814d0d2520fe4e685870c1e0eaa417c27707621d3c35a482d915222ac13948218e761b32274c4e9150a1b42394c8a90e51207e13885ab0215207647d88fd04ed022604489cc903708ec361452d833200e425d418b93a214b40c547298e7a15b232fc3bf0cbd155e4e682250aad08d6116823513c90b8608e846104b60bb452e83e884bb276412e893305c21ca449c4819849e1aea40bc031016a053c0164495892a276a40ac11902dd204e4ec84d300fa0c92245c48b13b520460dc81b704e1202e4ed84cf036612d2400c0350f79094e12986ba8ff309441388113078a06dc3f2c12d0d250f2e1e683cb04e11f2e230811d0f8b059c51781688f8305c43dfc195033209d23dec25b08c20ad23ddc2290a69171601c819902d900ce019815b00590a6e2e2851285330a6414d82708f7322cc191c7530d990ba6380874518f2) (ReplayFast.packedGroup 6 0x22d432d4a6f875629bc1cf421b843e086c13a463593ae02bc31a85dd0b3e1ad233dc67b02a627423f2c1130fc92c3661881b1186526f64e98c5918ca26f2354c9db099a0c3425a41b193aa1aa40d889d289c3276c282830d09c12bae4ed8aeb0965289e1f98a2707dd2c2e12d80e700460ad2584c9311c191e163bf878504e5216e0ab885a960f1c143834b0584b613341f94b03807a175a580c25b0579082e636820b18dd28f66218523189628f257fc4cf03b12bf61de84cf120929461bb8a5106e92bee1398a2d0d992a7654e86aa94931fdc3f687db14920dda57cc11502152bde57a89cf1706185c19e49358ab207e218ecaf5063a24d257acb57016e2d62564cc4d18c22b22579c08707552bc64e38d328b9f2764438858b0b9d2bbe26683bd09c228ec25e490588ae2412576c387015e0dd23bec7770efa09ca575ca5f09712a6e34d869d04e50c7618e80d30c2e2e12478c8ef153623c2574c15902b60e8a573c15702aa0e8a572c257059a289c1f94a6d8afa0eac536803d045205a2507c37f141d2b8e69d85c91a792b866a486191a7634f43ea8d190f9e1bac56fc62f18ee323256ecd3b10ee34f256acad50c112b6e31689e095b3044c1f54055864a01541964131826202aa317c9c50c5d1c1e4e2870685eb271417a475d938a1d72164c9c505910b3e4e282ce863f271418f42e9938a0ba256bc4cd076e0fca56aca8f0c0d294e2dc8a5295a716e4434886095a322d4567c9411239195e70284f71c1a195c3d98df90e3e37cc2a48e1c805b02ec023802c959b0ea416a48d393b625f43ed868a8ecb346469a86190ec235743b28d710ed236145458d9b0f262a84469871e921f276c3f686088ca3046c21483f081af31ec3238651121d031606b80c507e12b2e26f81d28fab34ec3ea8d3c9593148c63b44cb89960a4a553c8e9154e23aa3cbce191c3615246f98796958f385470b890b15752b164bc89f69587033c22a8068958307640ea8229010e175a034c06907e50bae2cc82ea92cf08040fd89e48d331a644b34abf93b61fdc3044abd89c6133432d49c5993608a464c40b1938a02c451a8c10816302c46144a35983630746048a35180d2aee70a87e11c2d2ae64a089d6956f23f44ec881d0b0e08fa040c1d30102075255ac25907d12ace0d583c913810216042822503a628de51b81d095631d4c2a7827284c7098c35d451b8a36276a557c19b032e2792556c8ad08e225b253dc5810a2529ce4188a9f106502a62cf888306f1015e13a85590106015c5398a7b01512a26544891c95270e0c12d802694d31c442db857887b71fcc1ed4a3f8fee0d7a152c12b0549283e1c489e4941b26dc507494b939a161c307857c8f1f273c447894a8eb731b410d8c6e865727641958a0d06591cce4bc878e84d71d6c3998c6d18de319462c8a3f18ad078e36481e30bad099613582648f23138c4bc8a308f1f276c3008a930c0d0d761ae879086af0d5c3c8464986ae1e3a317c6490c5d0b8e1718c28938b02c46154791938a1e4227bc9c51bfd0d0e27b8d931b590d061a088ed0686348a508c3411a3d271e1a08d1c89ef13dc4e343559b620d52417c82f13ad283e09c8a6889bb04ec460857304be1b32117c22f0eaa137454288f285af04e416b49b98e7a28424dac76d137126ce0ac89b4920f1ddc48348ab8eee22aa2b6c8a90ad91ee63f987b88b071a742c1829a909705344254033852200ca4c7c4e3131d258e023896290ef1f3c2e487d510ed1f8621d8a0e8f1b26cc4e84009911a0022394c7e10e511ba639386e88f171e343c5827288bb2674303445b88ba116c4f2460592fa1812555c9a10c092a8e35d8270928b276c3ed899d12892a866d78354953b15cc4eb4a99917622d425a4a958fba16641ec4a9193b61f6c4be869912ad2a363ed89da940322d44ed42d782561f643ab8a68817b27444eb80bd10e90a5645a894105ad02f63a980bc81cf0f0c1e28270816f02dc14a89cc81cb273c0728a0101cd2a2e1ae878e950f344468c4963815a053c4b14a8394ce29ac4f24625867a1894292816b180d0416082864b13b129f643389d894f7011402581d694f3365c53bc9c71b5613da444c01f002e274c2ac808f111129d644489d294e7015402d81d680af014402b81d694db27341d58a6d0af90cfe35286a304e504166c6833f1b1d03e600f801d17362e6408280f9139a185c4e74a5580a229524c3c711139d1a364c3868c94d734ec1838d3c94d316bc39e86cc94cf34f41818d3a8e8f1d1c1a84a6593aa296e3c580d094af15247048df31bf1295602b81d494a7222c4338860949f1dc4231891c9497275c3ac83ae82e305c44ff816e94930e0c4ec4a2981ea18844e6489d8d2e166c44e42d592820b522dec5bd0afe1a5c5144a47814209d2521c1d300a60762520c9d318ae194451ecc6118ed24d64e68b6f1269234e4e288d28423387431542078422081c4f2455983fa156251cc30d09a612fa518c9db09de06bc25b4a2d8fd61fbc1394a298fde166c289464798fa191c62b8c608dd731b43758c6e856f0ae452182b693eb0ecc4fa4847908e0ffa507c43904ea24245074a259b3638746d78e0d06aa24c64e28dfc8dfb1bf4498868c943f290c1944a1d910620c250dc6a7134225b250bc99d11e5022637d858b0bad021e0438088942b)))) (q (q (ReplayFast.packedGroup 6 0x275c3ac8a03169202044e68441087a11142218ab916f2273c5918963114a158404089cd16f2273c2208b49088a2ddc4b180af08862c441c583708ac3274c4d3899716062d3409a83b10c6a0e8c0d988428a8b15842a248eb8c82242c4754b7996ee275c3ac8a030ee227545a48081139a11042228443157223b44478b3713a6103c02789190cfa26d4139881716221664246883113520a7a501c445010222444e6469992fa1a624c5cb750e3521962678a028ef321943bc8860930b262c4c289e696ef274433a89d48b0709cc175c5990b0502f64e789d113ae02f42a8888f05d5285645a899d14292dd631887168e731ce45054b73849223ca5b8c38b05692d264ed8441087a04745a44b6b8ae62cda5aec75116b9176e6bc864b0bb52da62b98b4a96cf084c4794b65811e09d25b1c1150d2514e629c861102951d2e3a582ca96c308040fd8a0f02612d7e0498a7296bb2424475451d8ea214724cbc845132d1a8e35286a28a8f151c13b4953950a254a5adc17d07552d661cc886706e12d5e43385d682f300d44a8817902d92d562b983228d47166c53d433f8d461a942b9833f0b5e2d425a9c39910ce0dca191c73d115e0c8a5a8c73d0645225e2c588968bb71da42ed8a8b0f2502f605e89d694c716042cc829a8fa71f4c22682bd14c60ae2488c47f0cba2442590c1b316192b163ed8ac49127224c30547d78fae2c824a9c141028a14422b4c9530ad12d3e0a085688bb7349468d86191a5e111c4f08d710bb52d3609f81430a21165e2c0859696971cf43aa86cc941b1abc358857308e21d545064237846e260a559c11115651ee639e87b8967b267427786069657273c38a8216963b08a437f8b1c85ef05140a185ad05ee29c44a9421b98da086c6374b11862e0c641d18111103d064e4eb857303260594068875506c5144640e88f30a221d3c32082768bb736144ae8d9b1ada176a05ec57301792c3608886929607269c16a4af58c82144255bcab711e522664ed830d11311d9608e876494a71e0c5294a6f829600f453740bd93ae223c05e4a6f94de2cac1d54a63807a1632167c2cf0e2d278e0b285d4938b2cf4139498393ae0d8c53886b492431f3c13b408181022752476c75911d913064ed84c109ca12f2488c47909562442476c88f0b3a269c53947979c0a38243cb45db9b022a846cb893114ee38346fc8e1d1c121c9470c84790bb62444370c7230955121e4ed84c109ce1b52040c43d0882121c08e876501021b823efc5730f711d96271897907d5020637a8081090e1a7c4be86e1923219fc33e89e28103121c3ed80808caf1f7c58887648c4b2c4432b4351961a2bd431242a98fbe2bd458689c506a223b415489210dc2369a4afcb1113051c7e588871e8e2f1f7c38b47678fbe1d9a27cc7df09f10bce57a82f286971f7c57a8b0d138a0d2a172cb0d15ea0b92167caf5161a0b3a314caf5161a18a218fcaf50fbe2c3418f46e595ea1b92319caf5161a18ca19ecaf50679034e57a80d285d32c443ef82e88a4b2c34292472f961a1cba005cb0d001630fc62a4479962211e2255cb11095525763ef8d5a91572c3461e446f961a30ea223c7df1ab9020604084690cea2742040c4470dde0202223c487023a10f422088b5088e0fac4bc899d12d9111e27184cf0c0104c615e80270146156206ec223032e05ba040c487023a110421e8b4b0102275c4558b48810304c4043848716961a9c4e9811d088210f42228ab913ae2d240d884cf16462d144ae895f03aa020453180dd03fe2ccc237856f141e009a098c487169604c44eb8487023a110421e88ab169104c6243811d088210f45a48445087a2c0c4488487023a1104223844315722c8c5a289790146275c5908b4d0732009c15a8035026227da5a6c979087a11142eb803d056a0e0c2ae873d168e27da5a5c441087a16c45628b2291572c8c4558b46969322d44ce86070ab6138c1f54131899e06c435389d30ab20764111822716920e8c0988b4b0d252d2625f837909da139c5a44b4b826a119a5a4c0a713c92d1e35880d08dbb14fc36e82bc8a7f21c429f85d6912f21c444b4b03857a0e644488b0305712c863c18b20968b047426783f49687162c37d8b2d02fa175a596c6fb0cd22cb40a545ef8bd217bc2844b418a4215e259fc9d7111e152c4714b3d8a4e19144744b3793ae223c2a78508890f2cdc24389d6966f2cdc4e94b3b84fa0e8a59cc94f074209dc11e86bc966f276c220843d157204742678b2307ea298c4eb8b3508e619d44e84b35934e2294599c75911e528ee4ed84bd147612d2593c9a914e5121e4ed8441087a110c55c84870a3604742678b2313520fd44528759164d2cc62db85ad0bc128661b88a1906f11b761cc8b028db71b6c36e4b2f8b161bec2db85ad073e19a4596c03d16570e6415a4b2982261a4a593c8ff11e52c9601a802c9647047426783ea90eb223c43a4b2190ce17044c84217939e16dc447889b0ad1083e107821711dd22461c58890963f2c343ef8af51a4a0c7a4bfcb110e4a25fa58ec11702e201ac0ec4b1b98f2310c3804b198e0618ba58bc8b50ce12c562308168824b02940378274821b04940868692962711841594acb823a2b2a588ce63135239923efcd51162235443ef8d52962327641888d528e5b2c3461e872c8c8f319c3234b0f93b6) (q (ReplayFast.packedGroup 6 0x2f9c64687070c5e346c56d86310c3225742238d730ece1dac0e4899b025a0f1459041c9939a1604351810316da1d6418f8a6f0ba6184c0e488f2840b24743ac8be50d4629ec53189d3139e06bc11988cd038903660d087590f0e1e040be87d70cf61bc4377856b13a606bc14787590ba623c447981351352268c4ca82050466281c0f7820101b2035406d819106ee0dfc5574205911e226c2bc846d12c225543d68285040a1b2a18fc9d30a4631642a4816b1c0a192c5c2831f1ade361c6cd8aa106ae1e4c5b38e0d09ee2f4c53b45d3911e23f447d85ad0c1a152c1d08a948ad721cc34642e78c9638941c68d6d1ade358c38b830d0706122c3ea80a90c6a0e8427841c9911e268c4ca82e713ce255443687d30d6d071647888f31352174a0bec9a717b9030e4ea89d70dba2ae40be80c3038a1a745f241c5939a2fa44e981af0eb21bec2c5891d13a626345f2881b04f622844cd8093025a0722061cab913aa275c3ac89cd02fa247416b8463038a1bec2c586dd004e0ae4061869d17c9030e5f486fb157224742318be51036228433d809301850e367288624839307e40f7837b0752232c47941c5931a273437d858b071a29341c180890ad615745a183a111b2232410788f30d72208c54d81490a1105f64eb878713aa1e0454d828f157227345f486fb0eb21b7440d80d1114219ec049817d0576118401380c281f7053c0a682708187030c4e984cb035e209c0e281c905f605c407d8b9e904f07d40fc8135159905f64c689cd0b160e341c180890cd215ac0be8827156d2fa644e8b6897cf320c3824be585ae0342592c14f16490ae615c89cc97c7170c13a4be1934e23c447986450eae270a5efc3c5078619b41b783190746053c4b14ba39746385232bcd790cad14664d3889d0a3223ca5eec6a313892d9e2a487151c3a39445b34bdb8cea27525eccc8316fd28365068ac497af39ec17741d5805207525a9c31917ad012e0f7804b03ed11d61c6847516a52f5e1d180e70ac11b764ea867513a10ae636e82b897ab31dc58c46259b0e189217dc2fb0ab118966cd8aa106ae189453b8bd39b2e2f466bc8d808d970e8440e86cb04ed1c562388ac4817b27444e7871501792dce31a8b7285a70c34169408981122732189c4cd062628ea5e7c81d11e52f363b886aa9797133c07384b49793220c4614b6b93ae1d645b54bc783b6134c02b4bc58b2616ca468c79311a12ef63be873904e52c560738a3a9447039c59145258a4a1bda314c6290a461c124fcc9db169a23fc4bac0e7175524462cf82f08c0f25d430348758c5616a448847518c56117a3a0c9d70f0621d2365c7510e821b2a43ac9d70eb221d24f0c16f13f205b2493c2ad08dd23763168ba8918b351c4ae4709924e19f433f877d16291b662db87111765197646e88c5123918866a289e1135e1c1c36c8704898f2744604816b163d0e064958709070103fe5cd80ff1731117e23f85a908f2197419a84ab05dd0c7e18f871717362e6407c8d3b1a7a188443b438f87e6288c1f642938e1a1b0a115c45f098e0e3c115829281df03bc0cc80608b4f19f4068877d120515962b285a68e9f2ef438345f99c2a385c283843b087217e211bc74f046e23ca2b0c14d0ac126ee11980de8283051c0a0814513752f0e21c83f296ef29dc27b87b39c1a257c3d98df91be615245bb4bc189ee38325dfc03d0bad0b6e02782da8fa334ec3e88d3c977b2e4c3824bbb95b625721f7c3ef14be0fa22f5c0e70bd52ee65fa8adb17721c1c0a181450e0a186c1a8870097732fd456d8d450e0e34ec69e870510ee1c0407c8350924334ec69e87d512412b6e6888ada93bb152c4ee4b5b96b6175a5d3cbf513a230240b58ba6976f25744f044db823a117c26d83ea96372c6c2918c768e572ae4456872b0ee2275a58ac5af12390a9e01d8b14846f091411b422d93a608b41534bb599220bd25d9c6950df61b0a290c5690b5a1482265c4fd0712132a5d8c3cb14612d161db856f16892bfe08e8afe96e300ec5b84baf984a11ba399c9db115a1cca5d6c3b716452eae2308b44975335144ae42d185a2207217dc2fb12cd2e9e3718524974b06cc0da827087270e4c15d46579ac6195a2e5c7710b952e8e3bc8e1694430e0c23080e713362c2c0bc471f9a921da42238a8b1ae21e4c6c2871e83af075451081d6974314946264b9f82ea07ba5cec93309a2193a5cbc0e7029e11841e280e7133605e4011834d05692e5650782ba96d319f45b480d0972714943804b1780c607ca301c43b0c05164658b89da85ef164417b4b918b522e3e32e84aa971b346c6974b8b8e022c1a5c4cd4512ba35b25c3c03509752c6e6268b1a8e3f289438f4b818cea27525bcc9311ca22de258dcc571482318458d4b7f991a18ba5bec525189a318203ac0750d212dee5b689cd139e2e0c30b862896f338345bbce1d16cf18ac4bf44f5917622d427a49ff914a1caa265c22709950aee15e89ff05752d36267811d08c2039c1f546338c661c1a5a4c8bb114a2c462308b2294071e4c49888d191a21c7a4b1c3c501ce266c5924779887210ec13a45cb914a2504395443d815a2754239867513a102b64eb80ad0fca10f44ea88830ef2172c06840ad8102273422288908067011c05680328fcb22dc4da46358eb22b341d48b668ac306dc3f2443d96ee) (ReplayFast.packedGroup 6 0x1184267811d07d22c441e283c301b206c40be8df31a4a34445fa89c901621cb44558bdb055a11bc628826b16da0c745d38c4d0c8e1d743af89d513ae27343eb8da30eb21b74702864b157219ec378852d1906324417a89c71a661d84080828d13360e8c13d80d10e96282c0a189d513ae0f1414683a31336320c1e181b10dba1a544e982051a4a34445ed82ad08de2db418e8ba713a631645648c8d0c5e34646978bf5139202c439688ab18a209ac62686470eba1d7c64882f5138e34cc3b089d718c22b84223876713aa285472889cd078a0a341d184610dba19ec29680c109961f5c6d18c0902d638143258ab9111e292c2a585f903420a0431a890b15d623c407b813502ea25746a286211a762dec17d8a068287310c37b8b1b191a18bc68c86191a5e111c3b381d513a631640a18523139e2e14119866d01222ee42e1882712ba2e8c2ac81750872285c72841019a222fd44e480b10e5a22ac5ed82ad08de31441358b6d063a2e9c62686470eba1d7c06c89d51906324417a89c71a4a34cc3b080c308c21b7433d852d0dde2c441e2811d1be6275c4e687d71b4630240b58e05020234445fa89c9016222ac5ed82ad08de31445b6831d174e313432380d913aa2ae40be8c8319220bd44e380c308c21b7433d852d0dde19fc33e84cf023a0fa458881b11be61cb4135875d0ebe275c4e68a150b162a6c34e8695165a394415c874b13a631640c980a30ab22b242fc8c8d0c5e08bc4e983c508c227343eb8da30eb23444702864b157238944c18b2f0c1e18d443b8a75011a28845cb8656845f273c11989630122209a080cc4302021bdc13d86a30b021ac458d8a2112c62e5c4e98c5914de39446468d63139e2e0c291862f09f2185c30882e50bf2176a0eacb030c8208bc10b8439087619b45f141759c4a35cc3b58a8b0f261ed423c8bd709561c8c3158e1d1c1a24c45508d9b1af2361206cc1d513aa275c4e680c316220f1406c899b036a09ec14683a308c2133c08e83e9078605f46f98bdb16da0c745d387590dba2ae433d80d10a5a282c6418175023a08bc21c843b04ea290c2e1885d0172261a0bac9d30286273c119866d012215d44138559038610e40b888f302ea0a164d481ee8287274c2918c5913aa09ec55c80d10e96118436e867b0a5a06d44eb8a4d17b60ab42378c4d18861bdc267811d1a4a1f5c6d1875917ea272405888ab18a23444702864b0e5a389444789831496152c2fc81a102860a0431a890b11e626747288aeb06ce170c43b82751a7602941748d6300fa0cba0d0c88f074209dc2c983d881b307540618b11078a0f0c4ea89cd0dba0364080cd1117ea2724058872d11562f6c156846f18a209ac5b6831d174e3134323875d0ebe310c37b8b1b19260bd44e38d251a661d840618461099e04741f480c1162205f44ea89d7139a1f5c6d186dd0c962ae433d80d10a5a1d2c5058c83191a18bc68c8619088e1d9c0808b030c8208bc21c843b04ea0a141e283c3099e0474592866d12c60e8c0da85c28203274c62c8523035e1c04382870715b618c44ae8d730ed604044e981af0182133c08e846113ae1d6436e8ab90c6a242c479899d05ce03dc0d0410182021d6455c888f0a12152c1d082770b260f62080c9cf0466258c048882716c214040808bde840b273c119866d04090a164e78711042d07564ea8ab902fa247406189d70dba19f414289cd051a19fc33d86fb08c22ae408e84cf0a5a2d341f486c304f606d418c823b01a2282c0ea85190db210e421d89cf039209d20eac9d303aa273c05c8204850b27540be867d139a1bec2c580c308c2275c36e8b2d057219fc33d86fb08c21d6455c8b11023a133c29683c3078a0fa406c80a301a2064c3a58285134e14644758602850b274c40d81af0ab2209c36185ef139e02444b14205812215d40e6882683ab27343ac888f130617bc38687191496098433485f510da21cc3ff89e7132a20f20e4c0b900eb022c03a417d818611846928d1117ea2724058872d11562f6c156846f18a209ac5b6831d174e3134323875d0ebe27544eb89cd0fae368c3ac86dd0c962ae414787870f0205f44e98c591592324c17a89c71a661d840e481b1153611c46218b11023a133c291870107d21c0c5f380c10c5e1c1c68c8adb0c6218644ae84471ae61d9c3b582e701ee127c0d041c993aa275c4e68781051e030c36e8b1107860f1406c80d083432e5c5b081d514e9036613d8a6304e22c944e740c39a4a34445fa89c901621cb44558bdb055a11bc628826b16da0c745d38c4d0c8e1d743af89d513ae27343eb8da318121b743258ab91c4a030c62186f71636324c17a89c71a661d840d08d1117ea2724058872d11562f6c156846f18a209ac5b6831d174e3134323875d0ebe030c62186f71636324c17a89c71a4a34cc3b089d513ae27343eb8da30eb21b743258ab9051e1e1c3c08a0d02fa274c62c85230e021c0c5f3862f0e0e346456d86310c3225742238d730ece1dac17380f7039203444e687d71b460a3c3c38a0d0eb21e040be89d305ce320c52c84fd16da3024712831f122603620e4c9d513ae2ae436e89cd051e1e1c50687590f0205f44e981af16d21d6413d8a7b14c6273c11981c5164a27e20d0c91d05ae118c48f892517ca081413d86a3034219ec37886ef13a6316464185230e02))) (q (ReplayFast.packedGroup 6 0xd566cb8354890328446994071837201c21d4c99d075202fa21ec155156502d621e80b488d71cf45054415851622421a4c99d16650be617c83488283254c0a0433f93aa1a7c37d8788864708ec10b42fb94822dfa116c9cd10e214dc04441a98b1216542d941859132298405f40f7915e1582078c0d30dc503366a48606819335e438d40c7861a0e0c50c40bf861a122205ac0b50b96275a05ac9d5016a275c0bc864512f2040c4ce8aac816b27542bb84810182002405a848113aa275c0bc81030aee0304004833f0b36031a05ac9d309de275c0bc8137035e02fc05b80af016a221405e829f10960e8a05fc9d3035e0b9c277803b13ae05e413d838b019a19ec33a89d108d611f45158323045a0aec17d80bf03ee27940c280f712a20f2a063c27b0cf619d44e8846b08fa28ac06380b5110a2c8405983a313361aec20a829e818f0b9c112827b071600ec06480c70352021c14d89cf01e2068427284c507460f2c0d986d48aef275406086570aee275a32bc9d50182275c0bc868d069a274a240c0c100122734240865713a912064e680c1090227542bb89d68caf1cac55c88710e861c24346858113a606bc1db88990f2215722bbc64512f222b450d89d309de0b9c0d7867d0cfe19d406889c308e227442bb846b08fa28ac1168323012629d41008287172919163c087b8890327544e680c113ae12041a689d289031a3432b867d0ae511b65d488c50faa18c43758b0688bf273c2a8871d0f1d0026221800887f737ec7048e1f0c5611fc19a82ef171e16a42418e1887f3269c3ac8aa685af1d4c16b43f79b0e366a1cdce1908bd0d361db84cf14610026060863501822754004834d0cea26c44e8439393a6068413880a78372029a1bbc9a510f90d363a1872b1572273443887090d1a16044e983b70f2215742698a30801300244e689d50cea26c44e841a9939a0e2c13d8225007606a406380cd010e0a6c4e780f103420f2c59080f7133609c40df82630f810bee143839312cd03de27284c5096d002600489d5016e030407b86350cfe19d44e8846b13ae05e427e8367069a04e434682bb13a613bc0d7828714ea024c53d847107f10a1e4b3830105f505e633e8b5501a1029e4e9823307350026060817913a613bc52c84fd13aa03dc31a81af13ae1f5c004867513a900264e88a2b08d608b433e867f0cf60c8c053837712ce27944568a75140e07dc1438093139e08ec44785b7001215e430986150dda12043c0857308e229ea191c28f051a0a2419180d104f60f2c426437793a613bc51581af045a11ac053896713ca29d450381f7098a024c4e7823b030a28c4447846d12a20fdc1e5884704f62ac441c40a786fe0ddc05382ba82f3275452c80c10c6a275c33a89d10cae0a3c3c387810c8a0edc2308bab023a0fe41fd8179036a06cc551468d8b761a8a32bc67d064603444e186a28c8b25e44d08aac87f30edc5d584cf07f212da31ac3b7162118be1d182f082f3053c0bc46298206034223ac86708e90bde17b89ce86831d741a042c985920d02312c75d0ebd11e6164875e866b11e419a42f988f20be2223c4470ecd18862238d728c0f111c6b842e385c622aa058c0b111550bd664982f488df309c237460396722762290c521139d0c4e18989da846f08dc4eb45ef976627522edcbb313a914e629c89cc8ba71f8c52945c38d3e27522b5c8a9169515863ec8b508a7f14fc4e6455b95de276a28cc4ef1599137653489ce854b040c15244cb82721372255c139027622c2232c3b502a2115c36b431f8db22752174c3c50ac108ae27e822a85cf119426542e5912e276216fc9b313a10b5e3f389068243048416f412580b60492156c77907dd0a9e31487068547149c5de40c1823a0304112867b054d0a1603c8070818303044ea89cd050a16ec2df85270cfa2ef2142c0c113aa275c3f2828505462d244ea80c113ae1f941428ab90ee2247437789cd10e203443d5853c8547276c35880d0850b0a1445a8b4913b50a161428ab913aa03044eb8771123a118c156899d12da16c41518764855b030455c89d713aa0a144ed8771123a118c2e58b2305470f141e18771123a1f944e6887101a229ec531853d1036024c4e7879f0cda030a142c285116a2d244ed428593aa03044eb85cb139a1bec08e822915720a143b8891d08c60ab44ce82c50b620fa40d78a4305450ab64e689d50df603044eb85cb13b6133c114811d15720a140d78a430ee2247423183e905472ae43b8891d08c6047411487e50eb219d4068867b13a229ec0b7802502ee1de40e242858fca27344e986a301a108be4ed81af16a62f2a102c4cf0969030606088b51692276a061c6ab1186013c2cf80de8183275455c80c113b62674303855b0b8e266435886af08c2275c3ac84670ae623cc109891d0cea030a060c0c113621b720eacb5303430a3459240c18182275437a80c113aa27342db89cf0b76275c05b87590dba2ae40d080c113aa27342dd89d70f0203420d0c91d17ca118c33d86f301a22c44296874b1416047426783c512c60fa40da831900ea068411980910ef223c45f088f3026a0a120d0c00113a6269c5818be10c82075444f87e0832701f42ba417d8c8a2c0a0bac1b70372266a0a1c59f1185030606089b10db904062cd88a081b300e415140c38c9a09345ce40c18186) (q (ReplayFast.packedGroup 6 0x10844b4437d873a0df45284a2f87a20e8a515c2710cbe2ca224cc4e30932196a510cd790c96219a1f3c9db099a0edc1f34a1f861a27620f9c0930b3a07ca481c94106911dce3b98902906326744184a1b8cfe275250bc12b02060342503c1b1140d28564ce845d151e18223e7cba908da1f3c69d4a0d9ada2142504ca77019303246cc4a078962182207bc78101ed28161db896984ea15bc4b449f99352269c28d89d2814b027405283e893ef00f41cf4433840210ca4f5c9db0a0a156a219c43307fd278608c819513c122ae4ed84530b6119460a886d682371944522811a840b08144ed42c5899e0b144ed406d812622aa02ec06d00ba0fa2171c2e3183602c44e48bf514663072499c46312650b6601e82d891231bec44849df965a2732413c36b104d26ee33a89d4848706bc12147d38b661f4a4dac0d113a91cce39989da8c8b19144ea48a99796276a36cc1390db118a60958628866b040c19a418f831e27423dcc8a90f711eb637f87ac85430a844e746d1879a1b42080c7dd020102fe05f89da830b06144ed43fb87f61d424bbc67513a91ce63ec873889e71f6c50a41b7879a06dc4e044b393b613cc259460193b6196c552860092d725ac4ed4071862a01c2391c3c10e4513a63f384e8850b06b4142438192ee0e021a6c34d13b51a363ee868c85d71f7417543a787220e9a14bc2971b1926ce1c1880088bb11744ed49a58a0a0a2c0634529825604ec4ed899d0a51068e010801d0345261e4e985ab120d26063d08d1083df08ec38881ee90f324ec43c494787e2251c0b7458f823a26022bdc57b0b1d260623082ec92ff11c44fa44d789ae276249cc9a7127125f6140868080cb2e942d580649077267441d41f180fa06b40e9405b8b5a1eda029c38506fa2aba022c053008a07c2026c05b009a07c24b9c38506fa108a4b4c259071d078e3cf83b10f36078a4b0c1fd032a1a3a4aec779156a09d24abc43907d104a60fe81288e9b047426f8a3715950a5e6c78105052d0af64eb874d081e1acc3e782bc91231bfc58e889092a71a7c4bd865a928f00944a3494393b2095407980a10655135e127832480f727641c3807b06490cee4ec84d7067627aa19ac9d712822daa065c0cb13a9059e112811d066a28bc0b3493593a208ec09a803706cb0d94489ca2f031124464d3859514e5243e37d86c9075614ec2c2881c920f24d44e9471d93b61fb438e8aa913311a2e34f897b0d1501c603d807080cb01944e948d9910626743ac87ed0dbd22c622a8b00915f020c0eb40ad93a61b4c34a80ac90a3361c3bd8a8b0f261ed417786e10c5638747068931154221265e88d9c8f6f052c1cf86c9010e0e4419246778cee2752287c8b91286143a1a5c84910a2279a154c34b0e8e0aa43258d648e1309d412b83e48b532e3c3a887b70e1216a2455c88308f5225e6cc8a76860b1a7c50442fd810e0c9215cc5e305710a1e0fe81ff050e0bf41828274864f020c19381d6912314b413a484b82a2212a0c7c195024e063a442c325056a021c5df45a380aa168a43ec97b0fda27da3cbc22303b115c608e85708ea338146fd8e090f2e387c3a843e787ce276a433c6071b0a366c3b48aa106ae35b46c08d9716ed0c9e4ec805b143e0c9a06bcc4b137a319c06b484d93ae220c3c187590a110c9e02d8053064d0dbe05b836e9097115c40a48478b3e221c1ba432f84b60cba41ece1d107318ac4bf48378d3a144a411c9db099e0edc25a42d1939e2074168854b03d9208613e89c29037223c2c9883c8fff273c04889ba8fc70e941ce8aae8fa709c414c802c8f8309643df458f8b1e144a1c8c39113011ee63aa882080cb276c35389de80bb0174032818c8f5b08a408e81688f23276c3f685b08f1f275c3b889410ebd1e264ed899d121d1e1e2cf85088ecf08944b947658eb22c9a3afc9d70eb2223c284475d861a2afa214cc4313a631642918b8a87cf13bc1f3411b823610a41f6472d823a2812342c9db07661cb2151c36d0545018e031805d07dd01a603483ea86cb08ec342423986ca07ba0afc23902bd11ae454846a8a6314c46044733974a081228ec9a7132d07861d0851d04ed07760ee81e103b11cb64ce85c68e4706ac57c471d93b61a9c555439584660e52302c9db0d3e181238bc0910b651c262418e188b070db42c145b382b616ca036c06300da0632342c1350d0a061a383c9d304661b72382c1b310951c0e0b58bae8ddb02742ac42d191ee23e416846dd93a613bc09981ee85431c4415046d98766282a368c159036604bc5b145b382b209c22a2c8ad143513a645e89b489b731dc17a442781a60c745c2831f16dd08b64798a8511dd00de2308036843f151416d4037806e27543ec87dd01a1085633686c1122229ca0e8c9cd0a76184436441cb939a16fc11640cb8b6e176a056c4e913a500de01b80ad016a2eb201bc9db0fb627544ed89d30d4e16cc056873308fa2a444d089571332138c45d88c1023a0e3c26d8429084e03440a9868d0b3627341128037039601fc0e88215043e108c36880cb130d173e54f85ce8183352422340ad815a030235bc6371a211a8e3d5891c8caf0e2c50c46459386176a2d9c5b313a90cd6112896885df0cd417745b38cea27422c4c837152e20d22bbc58b13991586271897d147513160d78a388913275c3ac888f1359) (ReplayFast.packedGroup 6 0x114c36c40c99aca1cc4064432195521422096c135025e04b458189d2831b2744557815103190a763fb89da850f1e0c3f8830d14fa2182101c8c51a4a18c20fdc01303f508060da8ba503f709445a641f58cd627520f8c6ad0b2d07764ce868a83b7276403e852e836f138c266896a829f0cdc1988aae82230a2c282845081e70f4458640db97362e6407c8a2915b903560438079075502fe373820313a5026e23089d904b62b641c189b306c2168a023c9db0fb6181200fc01f1ac61b545b6831d0e4e02c40058ae518a209ac4de8c5913a6275437d8a3d05ea0d0402389db12d2275c4ec8c8316fe28443b084f914b213f428081af017e389437f8e5104522bfc1a681fb04023814541809b0eb2223c33f867d06da0a8c2d385990eca13d204dcd111a3218645108ba90c5a10a433a8ba6803f275c0238941017e007c3b8888f029e22ec48e87a11185007e33d86d516da0c7439380b100162b94628826b137a31644e989d50df628f417a83411a22271c3b089d712d2011c6bc801f051e276c18682290df606bc0ed84d3017e389444786ff1ca2140427e836701360a341448c83032634940fd820104e22dfc6998a8304fa044468c8d49036e34bc2238e0517521d6423089ad066a27c40b489d1052e0a744338a231aca266c13e89d701ee09cc34682e913a5026e0eb81d900fa04444cd401f88c2275453f89d7008e274c37d86d50706276c18681af0452134c0ed801f1282223c37f80f30b92026c4a087590df606bc11484d303b6007c44780f30b921acc2a885f713a21d944a1889081371d6435985510bda140427e89d1050e08cc448809b03ae07d44a1803d010e035406d84750af9053e2e5858e817f14144ed404793a6275437d89db045229844e88047077a133c0d081dc808f1b545b6831d0e4e02c40058ae518a209ac4de8c5913a6275437d8a3d05ea0d042918c430dfe29845d38701163228443b089d11226275c4a087591c0a35e44b489db035e29fc114804705d2276a023c0471c4a38146bc89d313b606bc728864b0fae320c2148d1b0c32111c3b480bf1ac6181c4338d851b362a841ab84cf15fe047452182030b0e2b1c46889311be6172c68886ee808f27646b281db11320c3427c848b13521464479813504261a043b489d313b606bc4ec84d3096a076c00f8d651c4a27441198e51023a1d341e181f1010e09c4641814f008e10a40c88d1b03321efc30c8ba3000a181c2d68d851b362a841ab88d1126237cc2e883dd064117462e588a51282233408e846104b624741638813051e2c2c2e84321873229b205fc88f13b606bc18680bf0eca17dc3a683211432292a530c67513a9226645d88989227276c4e984ef035e2b8246ec913030d1bbe56e88dc8b4f29fc2d386ef14c125a64b489d51b4627643eb89d6907b24c441e496993a6275457386fb13b6368c1a78369045225a2573c9d313b627540d78da31132061405f88bb110e26a44eb85190eb22504081867d109a23cc5168ae692d3221c0d784d303b6007c4eb87590f06250459b88c30cfa28b44b485c908c203ca573c54b04260922567c783159d1b564ea86ff0cea26c44e841dd93b614140d784b50daa2b9c0ee83a295cb2b94493867513a92b9637f89d4847326a44d082388cc32744603866115912ad606b8bb4948327342e08ab49037211440d41a784662902081c12b02060342033c1a705b9015e08b806703b1007e00b801f00ad28763ab8afa92fb25f414b434b86963632382c75914390c164538304862b276418a88128bf70f3438243af8bee17ec1d74ae1899e0edc36a47618ec2349469949298ee21d64519892895b71a3415146e3863a1b8a306c59d111e1832569c1b10d852b3627e850113c910be1758573085d00560068015174918be0d0862e9597275c3b888e293f717042f7471f93a204cc4fd41c1938e1d8c69984f90e3d06f60de81c102d12b266088bae948329045ec43d787ae385255bc7db16791e264538788856f1c4c369401b803e008400d84cd140903ce15b80f300722f1a55acb57139910be4eb888f085e160a559cae50ab11d264ea87110d8511b6316846c8e6f1d2439b8afa9557319463d446d9a4a11b247dcc430a4618ca160c13d058115a62c585e0858304fc5a741ef92821e0c48e41ed939e07b4160809303dd01ae47d88fd0ad1019e033806b02dd285650a89da83bb2c3408881dc955305ec35a4aa58b7a0342551c9db09de12ca54fc12d10852a5e4eb888f118524a64d3860f8d1a27122c3c5870c1d220623189290a591e464ed86af0f1118564ed86b10f2115e64e78615110215e252fc03d0f6d224e4d18719127e224a1efc1fd07bd010e4ec825b14be2c2c021802b06490d2e1a58d8e952b0f0c2d84a9182320fa2547c8bd0eaa12aa537c4550dad15fe2bf85d6912b1fd444a4a6989c613343004397872e00ec3de4a6388aa0204228460f8c1e21145e24a618b3229ea163c4cd058e096c47f83f4938304544e04a5384b22f0a528c66b13a91f3e6978ba90f9e34f2213c427174d20f670687a5107915c612885708aef273c44782a08573178c2bb82b882af055c1488950947326a44ce8aea87430edc21183f083531b6c1d081a904ed28ce45b8738946309cc3a98afa8d031a04001829692d3222c3b78ad2811701dc04586908843))))) (q (q (q (ReplayFast.packedGroup 6 0xf444e0864113c1071e10e89cf13a608cc1de840508aa1414036822b0b662ba40dc8691038e209a115c45505160ef453189d9061a13341c1806b0b4508760ae89c0806727341c58033133a133c1f9822b1216087448189d30dae1c5c4a3422b93ae278411581de843b190448588f482b308744cf89cf133200043368159077a22f44eb8755022a1b440d98693026a25044744221849620d210ec9cf13320004336872313a501ae43484268047275c0358023139e0a444d2406b93b21e044a2402b87220e0c2ae4023882a0a444eb875504be087439d873d13b20a2c186838313d211644a082b51306008c035849b079e00ac4fe406b80d6274c00082910e7a2764186873b13d20a2c1c1825f08b20ad40118811057614141bc859f0442275c3aa84cf097e01544d486df10ed1056198878113ad102668d862c80d701ac09d812b08a501ae4ea89d70812275c34b828b052226643aa8505134a0c341c183790b3e057403589cd09961052204c9d90f0215aa035c9cf0e22101445e87550a0a01ac22c8941045a0f1c36b429193ae1ca44ec8383027604ac204856d1332000414883150b650a464eb888311b21d54145877f133222f4282894106422074409834882b70a440ad881293c3278c4eb49c1934a0a2c53189d89333274433a89d4928b1f6c2b5426384e20d84131467793a62d94483415d82ba19dc4e8492187462512012c457004923761458656915f054422c852c9063116408847099242275a37cc9db0fe62662330c46f088d0a4e2db86f90525181e4ec8aaf00a60ccc1944543846a19845fa454183fe22ba244c60708df34946974435920e024c418431d83fe15bc559430988ae047451383e91176138c22e42b38ae62a22142c8bb076e05f211ac31d175e11bc51a86e28457167c2a08a5906e507de2ce890e829f150c384411991ba2742059c461097501ee0a787be80e723243b9406f93aa01bc4cd828d074601ec13d871501a101be230803b0716278415989c10456266c14683a313ae25040ba8289016601cc13d828f0cfe149c14289d70eb211844c184890b920c24181830713a2046409383ef0ef215bc0378435137208b411a81f6850b0a144e749e39106077a4f0c99b051a0e8c03d827b13c2149c19a8285139d27864eb827b051e271e12f867d0cfe03443aa836d0d9927064cd828d074601ec4eb827b01ee034203dc9d904b6133403d49b9935213bc47949ad8cea19ac4d889d09323148c3a648499b0a1dec54588491b0221445508e151c2e1ecc4858a770d02365a4bfc9cf170625fa4c4c45308b925fe30b86e492d305ac5d747b389ee1eca4a9c453142925360b58b92810b137c042494793a620443834913908a26f2487c88f14e523163718b928e9b315c5c943ed87e229141f64743960a01a44e545cf93a631642918c6109b5034e0698baf08de28d407842e593b21d0c4c685cf05c9032e3738727170a032c5b7472f8e5e1d323f3c6f7108a09ac4de87e685e71b9c17946079a96181a310cd4b0c41111e6a58446917f3524310476194221d8244eca111a6922664e3876090cf271c69a42f598f20bd2432cc7916fd0b8e1718c5080170b8c00540b18162313a422c0b118a11bde058800a86a30d4437b470186a21c02374c35118990c7618e86e88e4f0c7439340d381a61ba241dc90f13991cde39b827290270ed453747738f0a28c2339c13b0ee5186609d86728ba322fc30c4155916e1742087c159021d03ce0aa80f28fd327ec4ea47898f12276a1efc3df13a513564a989da835706ac4e0443389aa10ca37ec9890df9090e1db82428157053405541938172064a3dccb41139d0cc609583308eef2b544ed41f18fd207c20fdc00f03f51dbe0d58a9e8edb22ec50347158eee28ca19ac10906691a5e3b687b888d71f6423541018d2e040236cc27b0a4d1ab64438a2d10c116162c28b30884f1dbc4c842c998120b8c49386ad19060b245da8715084e1b623f8c7f511391d36135874c8fcf2ed4164474d956a0b2238acc5113791bbe4e98c590a461d12373c0d30e4d1b666288c4d0c8d1b564e98c590a462aaa356c00b18a209aa345c7f9169919be4ea80cb8e22032a321c759107518c627184cf12d5162611487c488eb19bc4e8412f928227fa055c12f0155064e1878192885721140d28588880b02dc4ce8475139a17042dd85bf0cfa101425784a908a6275c3ac83b3076e0b5448189410ae6084c0ef859f05e1101623a89cd0b7616fc33e845304e6275c2158475139a16ec2df89d70cfa114c05b85c104e6141420289d9061a27a2215c5730856275c3ac84cb0c0910163ac8675051627440ae84cb14c5094e20282528c33190c4a6460588c22c8a2fbcae914c517463c08a0a8b53146455b82131205169e0b189e28b2f15bc3bc890286cb274411d813506c9161e22b885b08a115f64dc880512fd077e19081de8aaf276412d830d0b4510ae45a899d016e19f45688a170856114c37a89d912da235419889c30aad11d633589b108e914be1e2886488eb19d44e8442b8fb611ac38a4429916a1a9c2718abd14261f9c4ec43dd9be637e439a862b08fe16a417740ed93c203b21e8c94111ea23a421583f2813f027c4a3433790b628aa092c01902320fbc0928b16813f027c1f542ad84be0ab2087c10f02460f4434943318276) (q (ReplayFast.packedGroup 6 0x2504452891d0cfa0a3414481610e7605644668b34838b07144ec811313a6275c27980f702c219f4068858304f6273c0d0822e838b1a24604800b0e7a1b9c608896905c609ac68889130c4a08ec006811313a6275c0b5866b17ea03c45d085cf113231646308215061a013c45289410eb2058433e81530d261cec3328d19113a19846928d2f038a13bc24a41c582a619f437989d31b46389411d86fb0712162c4c686fd01ee0db44e78429018e024c1478175104e24740e288cb06f50e266888d191af235942448d850ef635941868383099a11841b88a3b15c60f8c5d485c51ada0a5c1c6435b861a0e0c12d84cd072e297c3de42c389d60e940af42158226085400685bd0cfa1e2c452816101a2287446d891d05850856089800d13a60d6c10a89d70b820a1c441878311760ba41e183b712821d6456781030cfa0c8446d8a2d0e9e1dcc1c18a3904f6266c400881086e3096c266805486b727643eb89d6842b0c3408989d3099a21f451d41b993ae0c3445d83c5076e2c0c33686410d822a141ba89410eb2167c19085328227044c0dc83c509350816344823b009e19941e283c3139e258c33688c30ffe17241ad82ba8373044c2c789d88227054c08941879a321222089c9d703721c444e7868d0d12013c0d08759040a0c6c18c83a30a3a039c10a81130476124c0558187093a0ff41f6421582261d644a089a70402133c58683ed026a04b44758b5d0a8e149a102c7590372269c3eb8711139e081445d83c3078a0edc10a8b02840b06e42798711139e06841008204868f19f42c141b993ae274c230804f06e20e245a981a1051a00d44a889cf068e0bac0dc82b487131d644e9846107120f0c45d89d305d208ec0d089630cda20440488691039a209a1c4c9cf150217a42fa82eb121e28e40ba81b90da10dc627989d306e213cc4e981a116a6133c51d4371939e17f42fa876508190ace2678a3a8373034412f87e482bb250415941578bd2273a040c54f0b0500ae2cf88c2801b14140ae8157001a2764040802b13ad02064d2830d139e1c444e981610cfa1cec2ad402b877a00344ec828b08b20c340ab8651157221f40b0867d145a178c2ad89d2801b275c1de815703721164145898d0b161144040825f02c219f4391836d0dfa274c01589cf1432068418b8921022600320dcc7d713ad055e0dc89d7077a013c1458a6304be1f940ab831b100a0dc40d089cf0bea10a21b8cb5313a61a34068415793ae29443eb828b0d12013c059815709e60ef42678a3a82af274c38889cf043e286446e815683730ef422a877e82af0e6404440b393ae1f5c1458465077a298c12f87e509e6094405b85b70b7e16ec1b789c302ae0dc44e7852704fa05f41c482af04e2274c0dc84870fc602ca402c0b71386055c59d47e58fb205523bfc28b043901ee4ec825b099a0cb402a807a87232e841c841e583ca177a299c53310651d9e5d085248e0b1ff433445e38eb2269c2f187048e9f1b7c5e7456982ca15a239ecb850bfe2e0a395c72b09751cee4bd89f28e5700ec4fb46fd81ee160a2a6c8f711f2153443786fc8e4719f4346836d02f11c5e17582a28db31bcc3f28428871736141c546d785d201bc5b888170dae1b643fc46d7902e1fe413d8573138d1b465b889de8d8f0f8439542df88ca0b7c14c46a393161d1a34cc97b0fe215143f989b48d2f1f6c34c421f8292087a244c89d091108ae438822a8d27320c1c7460b80a212121cac4810729178e36386c1154d1736516806a8b5305940b1822a8afb00ec01e8a40872b1e4c0668394843f058c10f426590f2247447488ef125609922b5c3c515b115a60b1839e89ab276c45384d4865b276412d84cd06590b663ca86a2843f087c16c455d914a296c068891d1192282a2abc9d904b61334192451f8b1e276220cc419083e046225fce51080a393a056c88d10fe02b224dc9d90706096c18a80e70923266c4d9442981a21bc453d44279762276a14dc67513a222e41b68527116a276c45d89b1139a160414d867513a2229445a89db0a4e19ec4d889cd0d1a274c13d81a10d150a6e4e78599111e0a6c0d884cf0eca12da1f9c0e707e510563f6806a850f220c14343d184e2216c3b3432f89be0cba1e7c9d318b2148c3a743959b0a289441c439198c20e3e2918ade8717366c5458aa110790afe27584e513c9028e05182be86f3275c3aa832085ff0e544e9429192822132125cd1910cd08ae37d8568830b133451d415993b62e940c2412b927e268c305411592b2256c4bd84ab071d00ce3718b93160e34944eb8b7501b62c7a011c9d70eaa266401183bd0066056414584550f0225044c1821d0fb604543aa83bd0516115410e87db099622f44a08505133e054453186d7139a12442f182ff158610a44ea411593a6147c4ce888f03be27543c08755117a1f6c3668805133a132c4a08455077a14140958139099e27d42be85a907e606c408a890b0b9a056c479421d93b213341c1855682171d543f981c6801b0034408810a838f223c49c415993ae008c1de812b0276115c2298a8f164500ce0ac89cf00460ef44cc88bd13ae1d542828001051611543c089410fe6132c01989d513ae1d544cc80230a0a273c0ac87f309960ef445e8001038e266401183bd13ae1d5428289cf0fe6132c4a0878108aa22f44cf842902a2) (ReplayFast.packedGroup 6 0x14c21b81c51209006e00a83bd0cfa274c00a815302c21bcc00686fb0036162c43884f3054609ec17482b3053200b45a9401b93b20c3400689d70de6058433e85cd002a245c48c877113a61d6434486fb13d629a4481846703ca084c32689cf0caa0b2c2b382da802b006c00a83b70cfa058405a836d001a21c400d80151176275c3b886f30476013c05789410e2e1b644e9891d139e024c17483c30cda03a4061879f01ea022205ac01b002a0edc0278689001a275c37981610cfa006c00a89d90ee222ec2e68941123a02d458186c5037102d600d89d3035e013c11d868913ae054c00686f302c219f42e6801b002a22ec4ec830d016a274c08a87711282247449583c507861d645758a3909da139c28c89b900a6084c32686550ace00ac38c870d0bfa17d42a588c311c620cc427844c8057273c16d866d02f600ac1ba4115832204d428c848a816b22ec22984b1094a0edc025c3810ee221ec11d89030b9625044ce846712da04d44b8819100961c2c38987f1136a1b0405a89e6809706641098135009619343df85970c9e001430f890c8037058433e88aa802b058433e801b13b213cc08a81570e221a344e782730002068400a873282af0d344e94115803600344ec84f30cfa05841b688710b16054c37989d70df602bc0af87170db2274c4e7809316a600b405d83530cc5006e344800d13ae1bcc027830d003613cc0af830d0476055c24a401b801a275c00d81530229057e05782b313a5045633585cb0d52118459182b10379006e186867d13ae00343b8815302c21bcc344823b009e114c0db8515032e066c10687110e161c4c3f889b513421a644e782ab0ea6006c43d8abd12da12ac3df8339022a01541418425070a25cc15f87e308fa057a0dbc67d02c2114c4eb800d0ee21bcc2e58941133a22d423381b710f6293c4b6890314a6089c38587130fe226d436080b50671089e00686890476013c0a9813503221efc4ce867d02c2114c45a81b70cd6274c1868605023a131404182b10f8a13b427382270c0d083628a8197061a274c09984ef0d8e046400d847d099a1efc022804d0652014c4b981e3841a0ffa055c9290b7e02ba00ac3a3002a02aa07ac0f50455055e20e84170231038e3d58088815f25043ac823b009e1c444d38929139e05240e580af045603d407184fb0b3e2d7a016c04f102e14fc1d5802d02ad018e4ed830d096612d427284c900a6018a0dcc9d30e22273c49783c3061a096c1c1893503720caa0a1c771139e19b4038809101be078c0a142cb82ca14ec190825b0b3e2bb43db42b9917611041b282d483cb1d6437d87190e1a17f42fa854b0a9e123c4c18411091a102c3e387c903ce18f419c81e5105d0a6e2fc8ba30642167c024426f8bbe09da136cba90c4108863cd83a70d6908762e08414842b2aec50641c58a9a20ea092c2a306da29ea089c9db099a2c5205ac75704420f6a031c7e306e9017e02a8420801b00344ed85b1116a14a43fa80d0801b275c006805f02c21c8c4ec804f022600344eb805f02c21a2439181530a0213f452c823b0706018c03d8190812f0a2440c40638706250409a83f900f6145202fc11313ae003433586890476013c04b804f04761a2408989d7001a19ac28084fd14b20e0c12d80b5099a096c335846114b204d4031805f160622ec45b8ad902c2034414d827b1336081205ac11902c219f40a9819100f60db4004409793b21a3404b868d08c2269c09a81610cfa034414d836d02aa0b5412f8413080e289a04bc11902c219f4068836d02aa097c004405f880e2b5a006c9d7024a044c37d8a5900be275c08981250cd61bec006858b01ee1bcc068827b13a60ba44cd81c4801b0034089812513ae1a2428084fd14b208ec027821480bf27642c580f70de6058433e815301a2160c1b6827b106e273c04988a50cd606844e986890476013c23082e90ff2039c4cd8271057202d435d83650c46025c0d7851900bd08561c188a51282274c230807b02a6199428a8191040a04d414788f1119a2472102c38304b60dc419681599526291c15d41258cd61bcc0928d631af2276432589d313ae1a2439e8c090dce30444b4800d02b2368c6f9800b05c609ac68889130c4a320c5da889909f21da45458e2509e639445fa80f118b205ac5d08c610d2634642448d851b362a84498895f1bf229dc6cb8d811ada162c23087590df6013c0b0867d02a60a6c1b686d716da08142ff861705d6160c5bd82a70ae60b2c23642058ad2274c34489cf043e0b6c0d0814b0ac6159c10c85a50e421764137826d14e61b7c16e827b0d1504964e9811305d2013c092821506ce0d64037899b0ffe2a042f485fd0bea081210ac9d702260494335858b0df61bcc0e242058e0a19a440183d8838b0e0c3de803d072e096c4e98689009e0d6c2b4808902c2054c10c85e905b61ff414d89cf0ace002439083650e3e176413682d4824b274c08983830a0213f452c82e908c21bec027855700f6021c33580a106ce0d644cd87ff150217a40a9872a81430e0c52c832d0aae0dc412d8461043a26cc15d8027094e127c07380a10052049413a415988c2044c37d85c102a61f5c3c18883050e276412d8369069e0d6c10e83710bd20812089c1c502b22764346811313ae03dc0684159842a071438889cf018e044c006828f13ae))) (q (ReplayFast.packedGroup 6 0x2b7c0c38d851b362a8449888d100f6389205ac51711c102be3ac894111e6084c16a407b851616cc03d40a182d62e82046c75914e6250435a856911e60b54122821304ee077c0d2836d02920e7a03dc3bd14c5011648987e7176a070201dc6fb00761a742dd800d0d8500ee022808d008a1a541c180071b46344400686fb061a01ec28289771c4a320c2f7831f019619f40b0866b01a2302405b84bf139e2e142938bf5124e0b240b581a101e221144eb8d25174225042b98647123a11845da889915e200ea046c69502c2006a01dc9d712821d54116824d1606190401d8141124a232c463808d02ca05cc190887f111a1b4c05a403b8c82275c3aa894118122e145fa80f1124e05ac5d08d250002087c6888e05009e37cc266825b014204f40b287d5064203042cf80ab05f634646978ba9117e02bc2c587e5101e175401d8166816b1b3c24b40af9aca0dc410a40ab85d21ffc13840a18c82093416d855f09a21434499811f04d2023412089090fca0c541f9408d8db609ba03dc30d008a1a541c18007001a023405b85bf05a60bc4293828f13ae167c3ac89a711862c0c4a0822d02f619041228277113e05d403d408d808a00342ed407b934e1d644a084cd153208b45818213048a09dc48885950a660cb2022c0450b7e01ec02285b70cfa270c04689ce80f7276c34f801a80c709c404880c2808b01144ed869f02c2006a02cc1b10d8501164eb89d300c6058433e80d10a4e15cc022816502c60c3437d84cd04b60ba41ad806f0f6d011637d800d0cd61a0c1648d1119062fd44e48927108a26f45da889902d62504282891d0d861a7c7288c0915a61d6462c89d3000e368c174808d139e2e0c538889301e2226c5d08c610d26346444e8661008a236c466873f124a01640aa40458a0e273c64185051c4a0c3462c89d31a2238146f980a106ce266c0378d2516f634bc3e7862110a201ec0228adc814329c41ad80a10bca1f643f2880707b102364e982e9000206840c9827080f735b46b78d6516ea1f64583874b0dd5018e4eb875912820c3403181b1099a2a6451c88f30d3615cc4e980070d3e1aa41e2800d05aa084c03b80c70326266a03bc9cf046e085a031c00d0df61b0a02cc8f3009b265441589550f71001e00385c1001a176a003c9d700ee275c02689db0b82003433e81610df6018c1b480590d861a7454d8505114a07bc49287290eaa1e0c39f83690706250423085c1050e220c516812b0aba21842b688f310c60aec5b882b5132a00f44f3800711860c0c1838acd098601543db861d10ed018e2e0800d0df6018c34e86c280ef1f5c4ec406393ae1f5c4eb81610cfa149c335878308c201344ed85c1050e1bec031828b03de220c51687731186218411e826110d6236c12e406384e61d540008783128211844e9838313b6133412d83971002081444288110502215c42c8aeb1352077a02cc3830df602843de858b0af90136006869f0df61362025c20513b1012634f887c808b01dc0468690807f31841c7400d8de20032017c9d90f520e0c12d82fd0bad00564e7808f009213ec1a2803e801b00340b0801a801b0054282800c805b01144ec400d805e1a240068015005a013c0b081530cfa2b6c11d85150a0213f452c89d9008b0e0c03d403f80b2182a017c23b0d1200344eb8015009e00b44e981330232140427e8a590b960ff40a985150cca00bc279834c805f06644e984ef026627642668a05008a01340f18606805b00540068c830a0213f452c89d70ee2389431b8d790d12302439e86e7182225a4171823b0df6013c70285cb0eb219f433589411be605ac5fa82c901e22e843238bb50de605840a985cd1b4600bc728803f11760f0c1e2887b123a24ac02583c50786003400a823b0df6013c2c588710e2e0a8c09289cf04f6024c33680e701be0d64016404b9aca012c388870b0e262c0c4e7834b026a1b14336819105f606643b084f90ed22a2c692829b0729012e3448c090e7a1b9c608896905c605ac5fa80f11742191c5da89d318b2012c630838f0ec1012e4e9816b0d12302439e8bf501e21b9c608896917423164630838f0476013c33288bb1b460b8c3238bb51be625043ac8e050ee2389431b89d91aca13e46928481019a21246b68ba91a5e34644c083830aae01ec16c87a91186021c0c885e110fe04d410c8264807f00344eb85cb128200fc055851e807f013c344800d13ae005433e8161005e394437985cd1b46320c604873d0dce30444b482e302d619ac5fa80f11742191c5da82c90b9637cc7028e250c6e35e44e98c5918c20e3c3b0803f10e2192c2d4836d054615ec283858f1ac613e43b48a8b0f2620e470e8e0d12622a846cd8d85019a1204692403f801a275c2e5851e805f19f40a986f3095a128445a84530095005600a8161003719f44554015802a054c0b089d7001a1a2411d804f00360f844e9802f0d1a19f448c80d106da1d4c339402f8476054c1f089d30e221bcc33e85cd13b20c3423989cf0586054c28a83c705be133413d80b901a2008c03184c1007e00bc02984fb090a0c9402c87c080371bcc4eb800d003602bc00d89a7002a275c344804f057227644eb800d002a13344a0830d00361c444e789a70e261c2c3ac81610de61a2411d804f0cfa246458185cd11e604d41b2878d08ee111450c8399070e) (q (ReplayFast.packedGroup 6 0x1adc0c3407b95423944501407794b62f92038cbc913ad01be23983c70075018e3a38053898e1c6a028c9411669013655881f6807705444184031876e2ba42398455022100ae0d083a2802b276c4ce88d2800f00ac00380150b761c54068402b802a001c00686fb0e2a1b0c34e80d0802b00544ed869f0b621fd43f980d0802b00ac0038505002a172c4eb401580761bd401d869f1ca21a5434e800d005614144eb807b000e1dc44a086fb0cfa0584341866b01a2149c2e68879123a054c495804d0a0a274c1748941149e1dc400082c903621d6431b89d9099a0c34027866d0466005433285ed13061f343cf879b00a21b242f08271070e00c40438817064a03bc1ac825904ea03b4029404d939e29c444d86a1167e01340574053811e03aa01dc00d005614144eb80070ee225043ac86370df619f4361866b007602dc2db85bf0b7612fc4e1868302a60b242938879149e2474495801513a6014c4d3889f07621ad405687550b761df42df85270f4e20a4366401599062fd44e48927108a05ac6048b8501e22e843238bb50002273c6d1850512821d644ec84cd1be638941868d791aca381402782e9046600543328d250ec613e403789cf046626040d0806280df2bc406688491ada2ea46978d1900ce2c0c116811d026a25740cc8190808b080c6b6402b805616ec34e800d0df61b0a015c02b008a276c34f897b133a2c3a029c9d3134e041a022c9d913ae001c01585cb008a06c434f84e0808b00ac4eb89d9008a001c3b88941114a0c342e5800d077a133403884bd147626a408389a500ed00ae03786f500de1a7c4ed869513a606c44ec830d15d6139c276869b000e13843be8a390d520f141e188bb008a003437d89d70eb2250416a80af123a04d4343864d0caa159c03b866d046608840158983167e08dc3cf858480570f141e1830d009e050c07380fb04f20644029802a805f1eac017406f811a001c00689d9008a01bc4eb8771061a13341de80711476138428589a9113e041c1d888c30b3e020442f836e811b276c45a852901a1020637d86c280e3008c068406f808a001c00689d700de01c44eb8045001a1bec36185bf0a4e19f437d800d13b21b0c05b830d010202340ba8a38811b1bec00680070d86270c2db89410ee22474497892b139e02dc174875911d202bc479808d06f2167c317408d800e1bec00686c30b6e1a1c4e784050b7e02dc17482db0abe158c31c850d0ca6048432686bf011a177c133898e811b2504565859f0c5d020616989d880e3274c4d38107113e0ec43b888c30b3e27641868071016e0bc2038c6fb0d8501be4ed88b50a520342022c045000e1a6c2e089d702061732028c09100e217b45798690808b170400686fb0d8500ee2e0867d02c21732003c03b13b2001c27989da800f1bec003869d001a16ec36140078076358c022805112ee003433582c91a22320c065831f170a30246088969108a05ac5fa80f11742191c5da889909f219f432288b7139e17bc2df89d90d2e39442828e25000e368c702804f1af2269c325836d0eae265c3b489d716061c8c3f280af026a37cc12f87091516002408c81a71a32061c6c28d9b15421ecc53b8d971b0235b45d48d2f1a4901464e986fb008a19f452c803b13b2162c6b180071b46013c6bc89d7128215cc03780b70b6e270c4e780010fca08cc33a825f05d2054c0d08665102209c405580910d220d641a284fb018601442e482ba80df19f42798e510c96274c64185051c4a3444702804f02c21a0c33580d106da30245fa8927059203dc3f2816b02a611844e489131be6097c5da86d7001222645b68569031613e437181990ed2019c2fc81870715019e62c839113a50116003803b008a275c4a089d911da269c3ac89cf00de22dc3c080f70fb21f94057825f010202dc0ef859f05e2019c48e84630a5e18ba040c00d0bb501be02289d70eb2269c4a0800d138a0424322406785160ef42fb404580de16dc4e989cf03aa01bc4eb8759128216fc29385b7139e101405b89d3007627642c580070df60bc42cf8081008a00043ec808d03422042022c06f007627640278067008a38940a880b2808b01bc2db8b8500ce2fd406989cf138616fc54d80b7000e0bc469283a5073a167c64189d70076276420284bf13a6358c6d186fb035e09f43ac852713a6013c5758a390a32143c09a81e705b61594022408d8eb225045758a3916e50206190828f0bba2d642d3406780de199c4e140458c962e1437389d3139e08cc6bc8d111c0a2bac273876501260b7403381f901d209fc2ef809503fa2b8c4c68561039a116c6f98575008a266c70a843107ae2d8203dc88d025501be37d800d00b2316401d89d90b16358c0038da31a223814279864b1ca2275c4a087591a4a320c361869b0ae601ec04089d30076276400381d509e6195c03783c5101502064e981d50076276427986fb001a016404080bb017222a2040c03b13b21bec00680591472162c4eb86c30d3615cc00382f10b3e023445b80d080f7273c5c18617066a29c42a8854b11260204373852706da1bf444d8c090002282c3a58c111be6141c13b825f0dd625a410789130fce35e45da889909f21da454580df015e28e44ca831900f6389448e80450fa202d44d840df9af21b9c60889690c9638145b6808d0dca28e418c80a118c2) (ReplayFast.packedGroup 6 0x9ec06841c38a0a00c412140db970a273c5d48bb701b60cf413e41bd93a609c41d180910aea070c413414593ae04c44e68145037a275416b81f8837b1dc4230811d13b2137c12d838303a6163c1f488bb02a625044ea866b0b8a223c3ac899d1206165c05782490fee01520dbc88f0fe606f20a6c9d904b6078a0a2c13113ae27540a2814c82f7274c09981fb072505364e689cf029a21c43b881a108c213a433e8a1715a2054c0688471136e1eac13d853d0f5a0ac451185b0829b1dc40d08461023a276412d838305da076c073867d142e2b443d381b6828b04c44e781a1050e22ec12e89d5077a19c44e982830cbe09ec0a88461023a17144eb84e9139a1f6c4ce814d0c62171c2df817b03fe156412b859702890a1e09889d7139e068412e89d5139a13a44ce80d1023a09ec358868d058a274c2b8881e850719ac4ea427f8d621fd4304427d9886274c62c8523129a2c1a137c579134e1d643b88941123a02bc116892b0a561482109c5b70425092636f82490762152c3e1424d8c222772109c71105ed042e45a810b02fa079a0fec505077a28ea0cac11d032a07f2029cd6d1b0237cc7028b0918862db44e68a7904260fec2838ac70e8e03344d58052829b11c43424125829a049211ec5b514e908de29a87bb02a605c210dcb6d0e4e08d4105853117e905ee0d889cd10e2093456041059be606145458e05020a35b44728d8102f507de6bc8df3052e07da0cbcdf3030a2a2c702819683f316dc33f80d108e208f200dc67f003507464e68871026238540e883d3129620fc01e8588832f35b40cb40d396ea07e411b40ad88c204740a985c4800b310c5c280d3189631844e78b6d015a2b7c4328005043603fc38040bb93b602e405d8ba51151089e621822683ef23945d181f6844f149402b40ad81a6312c5b689cd18c22b7c43280ad044d09ae6f98ba3052e01ea134c1b1035e16c2133c31504e109964ec89b304b903862da8a5501c1098e4dd89d083fb10ec0fe42618fb6117212ec9d904b60e0c2c781db0cbd059e058816684b30dfc50789670f2d06667028df3018606620e8cac70a0e290c11481d082df08a437f816e849b14dc3ca873908e106de45586b108e21df4198417b954229e45848df90f621cd40db41059c0a37cc6c68d8f020a192c4298ac71aca05ea0f1c38303b5065e6c0819707ee078a07ec3a107e203f42b741979c0a3634082864b1202065a10fcdf3030a1c6c54588970f6237e410f87351c121d1c43a8d8d1b1e041470c8853158d08de5b689cd139e2e0c11b41b98ed629e454581b883b32db44bf89cc83a7137c1704131826227520b4c9b9096d04c633a89d080af136c4c882f4804b11540b48035139a00f4012828b0ae216ac02b8a4303b2074c13a8087000a095c2d683e914da16344388130848b02fc6b6424188aa274c1da831d06d508f62c0889483fb07f434741b99bf206e2019cd2513ae2dd4019881b0e1108de30b8b1e845737ec0d341b9834e06ac0dc40b59a4a275c05a8b1e844f186c380422185160b4a0edc9d9061e076a10fc7b107f508663938542842b276c3f688b5142906de0b281b683c72a84584876b14f22a2c6fc87b11c12387c0f1421396123874315876b14f22a2c6fc81ab1c120e6a108ce250c5507e60d18ae280c30c0403040df917e07e406f420f818219840fcc637150d07363898376829f11840a741999ada07e470a8e17087606145458d8103162a8458487b103f2058470b82ef1216055c34081cc832308cc0cc80410cf60642106c36100a906e60b281b8836f06dc17741c78eb2071a105c16b1591065e6f98d8103162a840cb8b091bf21ec453c81611b1e0be44298157158e0842102c15705dd078e0b081e283f306146c08a8b031607da086c16b021907de3c98aa116f101ee3b488e5151601ea0f1c1e305f1079e4478923091905ee6b6817a83cb0db447341e38c56055a0cbcdf3032e1cd4315815705f211fc0eec7b1034a120c70241cd94f218ac6fc8734838b37e40cb41c19a4a275c3b186b7113106f63a9893c82f706146c08a8b02f61e4c5508165161206e61778e1d036f18ac0b141b39b2e0d0a0d5c4f70f49069e27b8e0e834b24c43d241979262383a0c5cd871b3906166c2877482f736146ce41738dee1d120b3c6f704d5059672787b482c7393c37041619ca21ed20afce510e49055e72886e08293021c289405f80be27620a3ca1d04e5051657e83088287170414341419312276a09fc95313b504f61b889d8826f04dc30c40978616025a095c29313a9043e0d9810e823f047c1a840f3836603ca092c3bb0355047e11a86e88233266c1314115911e1d92077c7110b6e03ba088c66b136103266b28b1f01921c6c53b87510e8e0aa434080af1a4d04361798bae8213229448f893b1239041e27c876a81eb0a444eb40a793a604cc05340f18a0a1352077c54b0c221832074c383061a0b4c4238a4a806734944eb8b85139e03a401940ed93b6064c26984268143276c18681848017002c377403f8e4e304438186e5014200fa075c0db054d03a65ba80ad041626ba06fc46f0c4103365cd86271731032e1e6810c818734944eb8481010102fe68d8d2f176d02d635b82ce816734445ba40ad98de02fc63640ab827a04fc384408f828a051c384408d93b6229c0ee4081819a)))) (q (q (ReplayFast.packedGroup 6 0xb9c0d0803b14b2140400283b70bf625941f682710cda01d40a787bf007201043e58223084603f40304005939a04c400189db0066273c4ea89d7034203143eb8da30c9600ec2828e2514b22db43938c4301622fd411a80d719062ed439781fb02d637cc06789d318b20ba4119800504e219b469281c100ea064c04884811ac60f7c10780810ed62a2c7028727188602c411a80d7176a2e144e78d7903ee066407f80bf067a0f3a067c9410eb227540d080c503f6118408e868d019e22ec1e280e7045a19b403a867b01a214b415687e4819f1a34588825f0fca0342062c46113b2053412d8a228077000c4ed8131139e00ac0988003006627344eb89db139e275401d8e2516da1c9c62180b117ea08d406b8c83176a1cbc0d081fb099e381400b89d318b20754174822f0466064c04880051af202ec54c814d00ea06f40e08d6307be1f5c3e580c309f2368c01c826a805700ac411401793b6068433f8017061a0c641d189d901ce210c34685270259005e454814d0fae005a01dc9cf0342276c17381fb08c2047426788af077a033c0a8803b096e12d412b80dd08d211dc06283190746279419b810f073a06040c180e104e903260d0820080cb19ac4ea4063869a274a015c5fb0055014e13985730e95005e4ed84cf096a0f0c05d868d134e1d644a089db096a2a6400b82f0806719ac4ea401791e60a14057859f0ae6244446183210be5000e4eb89cd00ca005c3ed805313a609a40988a5108c2000c0a9852c80072734032801713aa000c46081f88007000c2418df313ae27340328017026229442e98da316da1c9c6218167028a344464184790162086c06b8bb51132074c6b184f90c9635e43b48a8b00a6274c2918c4b18b2318456f818711ca2a840d28d190fb605ac5fa89d50c2e03241198b8315ee0f3c3168bb71ada360453c8df9034e018c099888f076a070c01983d504c207cc27184011209018e712867500c60f72064c8e51542274c09481d31ac605ac08e8bf5190627542418df3188603244e9812908c204741da8241059a267413a86310b690326712867518121b8c1e7862d176e35b46c081b9099e0edc36e85b5137d014e4ea81f1036e0342019c461076a22bc18e402583b2253200bc00303a62762001c065028a34444eb813116da1c9c62181670162273400b80c913a6316436a85230c4a22d42e98da3023a05ac4ea8d79111e26743ed80af08f6190c3188269125a024c001817b17ea08d462585cf18c222640128e25190619d456f8c091a321b8c44e8661079e18b45db80df020a00cc25484a107da29d40ff8596806737cc4eb89cd00ca005c2e98da31af2192c0a28d1116da1c9c62181670162032436a86250262274c4ea899d0fb6223c45a80af125a05ec5fa82351896173c44c852318b231840128c8315be346444e86610ed22a2c702816b0b6e19d460486e3079e18b45db80df11ca2a8458487b11c4a152c52586111282119c09a82690eb2206c0298df31b46192c4728aa1161205ac0638d63006635b4398821e80a72e0c0f68053094a163c6b141058216358c082402580ca005c09880c913a627544ce87db13ae223c45a80af125a05ec2a589cd0c2211ec2cc86310eb216dc08e894102a20094114867d029615cc0bf87c282f727342db86ff0a71042e2c788091176098206dc43907dd0326032801711da275a00bce05139a019430b81451a22275c0988df316da1c9c6218167016227646b284df04b6036c71288b51282042c4e98c590daa148c3128d79111e1d644ce8467015e240c09a8191002e250445a82a515121e040f481e6802f2fd408e816b08c227540bd8195046a0fa45c18af70d0226bc625843912121c0408f82271656085c5ea8899181208ec68c818709f218cc0c288e50c5a2edc3248d6d1b020d5458487b1190603246d188d90fda1f843b68017086906462c789d88217275c032810b0669036e0a2828b04c9019609889cf13aa047423080651176036c0e98a5d077227640d088550322036c03289d503a627641db88bb0d4e26842e3419193a608cc09985ab01220dac11c87db0c620fa412b86750322156206dc0651176118408e89d5139e275c09881a101b61d644ce817b0fb618c40ed89d304661db448182d5026a065412484a503c5092613f815301a2171426589570ced078e17f80e683b704c44eb89cf13aa019406d817b0fb626743ac88bb139a1a9c3468941015e1f5c2c8817d152a12a425783c50ae619b4178859f03bd05ee4ce81a11176118408e89d9029a137c12d80e707d2240c16a817b087610e409a89d30466076c0a9852c83b7274c4ec838304b6137c2cb867700aa1fdc134417b933e1be413f80d081b719ac4ea4065939a275c4ea858f13b2358c0988461023a273c0a28d111be62db43938c4302ce02c43ed864b00ca120c16687d71b46320c23c81db17ea08d406b8bb5113213e406d858f13aa27642c8813113aa01944e781db023a1a9c4d082c508c20fac12881a10bf62e941d182710cda01d4056814e81b7274c62c8125000a35e40bd8d19030e239455080db0262274c092817b026604a411988af0cee06c42d840db9c4a06e46c08d6d01b634bc69241db8cd62752032c58f13b21f6c09889cf13ae27540d08461023a1d644ce88b505aa18c409a83eb04a2132c032884304e2) (q (ReplayFast.packedGroup 6 0x2e1403380c3020e03346b189d90c9606e4604800b16da1c9c0ca891319062ed407f89cd13aa29445fa86e3033205ac03380c3020e274c0cb8d2518b213cc6d182e51a22067407583f715420d5c0d289d3069a38120d2c16514f235e46c040cd9be62a2c03a83f71542069453c8d791b0102ce07581b6815731644e98b6d139a02ac0668b5b054e21c4059407596da0654371806713b2275c4a081c1170a349462c89d31ac603ac0ce8d110ee201d20e0c42f13ad06e633a89d48333275433a89d0832f275c4a089d313aa276427989cd139e16dc05e81970ebe0d340034197939e27644eb82eb0cfa15ca0c8c0f70cfa09ca05ec4750179062e33e846b04e500e64e98039000d060e4d484ef085602bc13b41599a4a275c5c6818282970a3c3b8814a801f106c007404380862004189414b952605642cb8a90829305240a5819d14ce29ac1038ade82bf02bc0ef40c184da03040af8a8b1aca1e4c325819682cb06640dc416397821ec40b282ef02c6062c52b8190837b102402241b99be606920a2c64b028903ae4eb8b6d034e03ac5c441b791ca06b66c08aa114f206960e281dd02c2069417741a79a4a09120c2c71b030906067028180834b055c0c581910906381448a41858e8e08ac0c5418384da1adc099412d825a1adc097415f84da2e240bf802d02bd04ae08e85c5168903f645680fd0256279a0c0c1850322060417c81830a9238620bfcd7902fd057e5458aa102bd066e550803303332f043d8816105de055c2a4818a832f23940b08aa1032e0bba0afcb09034a057c0c58204832f2c240c58156802719d44ea400f801e004c2f541958e4e082c10c41919c3e08420afce1d02bd062e70e8210830b37ec70441839c4a2e420b0ce2502c105967128164830338942d040c1818206120bfc4470309053e27c8184829703043b44149888e1da20a2c4470ed504ce1018620825f080c6b7412d975235ba00fc01f13b1014e29380528233095408c411b83fa276a08ac66b13a9043e13f89da821b26744fc410b8426273a082c67d13a903fe1a081c081fb25bc4c9896c81f7266c0634039814e00e2071c7a30f3a175a070c9ef02ea012a06fc67f0e45037612d84611689036e33f867d139a170406d85af04e61dcc000825f04cd036e13d859b0fde1a94138814909ad03564e6887101c501f607b81f8803f01f40d6801e819f276c3f988b312d5032614689b2818b043410c40bf911a0732035c5c1154a1fac03540bb91fa250445289488147274460480a2815b25ec33e89f2814b2db44e689cf1706185c3804025981200944e840a382d62312014c127005102064ed899d114e25e43ed896a80f709344e7407593ae1d644ec81cb139a21c42c586fb128219f438a86ab081e0db41518a9b138614f44508799104a1af2031c771025d018630e8984809b19f44e1403b93aa1c3c3f4403987962a8a019c731141100b65e8818a8053045c4b0401f83ae0ca43768324802f23f457a4005939e221c44d4003939a04c400189db08c207ec00289d50b6e005c0d881af036a08044e980fb006a1eb43a440178262054c00189db026200cc00f8501002e274c23084cf0a5a00e425b803b005207fc2ac81310006276c01989cd13ae005c00f850108c214b401c84cf096e00ec0318a5909ea275401587d71b46192c6bc85051c4a310c5b68bf5046a312c39380b101ae173c0b3834113a6320c2918c5918c22b7c3b089411c0a0b9c0b5811d1be6008412b80a5086600b41f788f1085a04d412c82ff15ee0f3c68d889d0cc21da454581f70102358c03e832e8053075c0148a748077118429689d305d2047426780e7133600d40b6819b00760b9c230811d099e095c052843307de0964051403b8ab208f43df403993ae04c4001800513b600cc00f8a590a0200ac4ea849f022a2c442cc825f0fca034200fcc4316da00cc5fa823518961c9c05880d7002e173c0b38341026227344eb800313b600144ea89d31906148c62c8c6115be1d840318e050b6e07ec230816b023a133c6f98d79003e0c3418d8319028607545a989d91ac603ec6d18af704f2192c27c852d079e00e468d84b70a361224712807b032e07445dd401f93a6276c3ac894113aa07ec230811d099e12e454c84ed137200ac016815313a6018c4ed84cf097204542c9809312821d6454c89b90a3204d40ca8a39015e223c2db8461023a14b400f8275120e290c11d885d058207ac0f0867f06d900e644789d31352128c278811516222104049859904ae149c2ac80af0646209a016c25701b5007e04989db099e12d400f80bb0bce258c34883af16b2035200bc9cd0262275c0018033002e0012015c2e703f611840a680c5005a00e200bc9db13aa1c442db888f0b3a03bc00b821309ba19fc30981cd0056141402688bb078a0edc581826f150a00ea026c9db13aa16dc00b888f0542133c25b858f13522764346867d009900ae44781cd13b600ac2ce888f09ba184c388867f042603bc2db89db099e12d425c882311760ef41e289a904de00ee01d859d111e0a1405781e4807727640a68491018900ae18d81c6802f276c4ea81fb023a133c0d0801714b202b406783b7023617ec01d89be802f276c015801680770724138403981f62e1a002c00313b604c44e780c90262000c4ed8033139e07ec230811d099e) (ReplayFast.packedGroup 6 0x1c02c89d88013275400489db0d3e006a004c00b139a00244ea802b13ae0c341c1826304b600bc01b81d3000d00de4e68009001619bc4e789d5005602dc4eb82630b7616fc29389410eb211841c1830d04b600bc068813b0f0224740d084cd0ad600041388a9d007e1e8406c81d3045a163c253808b0ef204741f4402f88c225044ea89cd0b7e16ec293867d009a19ac2b980f7123a04f433d88cd02560142015c9cd0012176c4ea870f13a20034005830d07061bec015867d0cfe2b6c2ab808701c6275c4a08bcc8057118400584cd04b600244ea89cd0bb61c3c4e88115001a19bc4e7830d070600ac4eb87591282118400584cd04b6275400489cd0cfe176c38789d10cde273c0d0800d134e0c3436282e9007e00bc4e6866f139e27540508038805f00bc0568b03117622dc29380690c1e09ec4cd804a805700ac4eb894108c219ec4e689d50e1e274400686950df6229406f8557010e00dc4e881cf102900de025828f14961974084891d10fe249446b82b70d7100ae2b5803f0a0200ac266825b08c215ac4eb89410cf6275433e89d103420c341c189cd00ea1a3401b803d153a01743de8b13133617240da81c8807f031c07d8a4b0b3e004201cc6c5114a275c0768b02801327344ea80090b76002c2db89cf0172274c17481a101a200040c982708013118400584cd007202e44e9830d139a275437d89d7128200fc0d0867f001200bc056800700c2010c3b8891d0d56149c3ce87a30afd01864ea80b9139a002c4e98461001200fc0d08039005e02b40038e051be634946418b6d0e4e0184604819512262ed40b5866b17ea1b8c03384810cfe19f405980ff0466275c4a082e904b613f4280830d0706368c68880d5033a0224147836702ea0d644cd86ab04f6022c04880d90a4e2e8c41380e51af202540608a8304122b8a044c1a108c213344e9830d07061ef401e80750136012c24f84a701ce049c17f40758cfe19f412d836d0112203c0aa80d104f62d32017c9d712821184266825b061a0e0c4e689d50df613cc34f88b5095204f419686c302961d0c006891d0d5600bc06c40098016274c05c803f05d200240c9899a8013275400580b913ae00fc01c806113a619ec4e686fb0142172c0538009139a1bec05089d71282118412d830d0706223c05e807515a605d42f8835a80eb0f9c0038a4b019900265c28c830cd60684230825b09fa140418683831b460d6c05f8e051a4a2db4604819502d627543358bf50dc6019c4eb85cb1a220674452872712262ed42408c5916fa19ec33f867d016603fc4e9823305d211844e686fb0b16192c07b836d01a2002413d818f01ce09c46bc8247029203e403a815911ca2a841ae816514f236040968b750156023c0c181af111102fe2ab804b039e205201fc0b913a6002c1868c83139a275437d8b6d139e2e0c30b8675017e302401f867d0cd619ec0748d2516da320c4ea8675181202e44e6861700ea2e3439380c512262ed424081590fce1d8405f89d708c2002c266825b13a60c341c18da30b9602f46888d650aae04f40d3817f005a2a841ae80e116ea2b8c0e7881481c3066c70283e7076e0382074c0d50f1e001c006805980b20f9a06ac9d7111e0cd44a0846104b60c341c189cd0df60324056800714960704066c35b00960a0415e85ac815b096c18683e7076e2b5c0ba82531021029e0d080ed13a5028633f80ac8087273437d80d5005d00e605c89d300160c344ea89d712821d6402180c7051e05d405089d30016010c0638175051a0a3c4eb8759128202e418689cd13aa00e44ce8105142e114c1824039807214242cf8011022502862668a99123a118c266825b018e0a3c4e6856b01f6029c00880070f0d010e05c89d3001627544e780bf05d211844eb888f066a1d644a08383139a02841db800701d21424525840f0f020d1c02140bf939a16dc4eb89410df61a7c24781050d8615cc006875e815b1a7c05640bd93ae0cd417581908173275433a89d080c319d44ea4053939a273c2db80bc8017275433f800a8023004405c862e8017275400580cd01d627344ec868d0a4e269c34a858b0df6275c4a08759017e19f433580d115b60db42b980530fca247412f806110da21cc4068635000e02bc32c89330da624dc35c863b0241018631a89d513ae02fc3ac8941134e27344ec858b0df6001c057850906c6196443f894f0c0608fc03081a881d727344ec868d0cfa062c2b989d6819b2e044e840b398b2274c291817280eb31644e98bf502d60a9a01fcc59007e274a005c9d50cfe27544ec800b0fba1f64068400b93b2275c0cb89d3033202cc0668df3037230246418da302d60684174800b0cfa2752005c9d513ae27342dd852700162db4393819512262ed407f89d909e6192c6b189c302ba00045fa82710dc6029c0338007018601d408383f71af22a2c0d640cd93aa27342dd8178816727540dc8c0900162db439381951226320c5da80ff0332065c4eb89411a4a31644e989d909e6192c6b18da3139a033434d869d1536149c2b982a3000211ac0ae8d111be62fd40b581a105d21b8c0338271018606740538107000e2a2c0e08b851af202ca066c9d5037230240058b6d0e4e06544898c83176a03fc0cc819713ae25044ec84f30c9627346b18da30df61b0c528867d001a2fd40e0816b0dc6))) (q (ReplayFast.packedGroup 6 0x275401989d88017002c00989d4801700ac005802d13aa00e44e6867503ea007401089d10f7e045c26989d70286007c230867b097605c401a81bb174a0e0c26b4039805600b400589d50012000c4528005139a170433a81f5003a00844e887bf022e134c4eb81ef0286040c00f867d08c219ec25d816f006a03d41c1804f01b6048c065867900a21a94039402d801600140048003139a27644ea868d00ed007e0048003139a1ca423080d10cf616040b7857d0975002e01580050012000c4eb813113aa002c00f81a10066006402888ff04b605344ba4019803a006406e401f93aa276401989d68017007c0158281139a00144ea89d702161c2469280090006172c6888b6d0e4e310c0b380b1139e185c5c180c501ae18943b185b70262368c3ad81a30042007400c854917ea1efc08b8af7023e320c016805709020674136817f046e35e4476845f01de3594604897d001500be041832709ae2e92016c767005d00ae004802d13b6275400189d700c600ac019c9cd000a002406f8002805f0e3c3a68864805b00144ea86a70036002400189d700c600b4015c461005500b6002800900061f6c4bc854513a900964eb833501ee09ca005c0c311ca2a841ab8b891b0229e40d58161007e0bbc62b800b02ad007e33589d48027276c00286a7003500164eb801313aa00244e9801f13b606bc02584d30a8200bc0028233000622944a0878311062b3c0318759061a0164081867d08c219ec4408033145a0e0c13a81a1128603b41b483a902bd007e4eb89d30012004c3f68269133a00bc0028003114a25043c188830eb201b44ea80370e0e057a002c0090026001400188a513aa18543c8878b006e275a002cd250012274c2918b6d0e4e310c05886d518b22e0c4e689cf0c2e031445184db00261d040128bd5090230244eb80f50a961e0c4a0816701fe012c26981af005e000c45289d50cd601642e5891d17ea359468884630cf605ac2a08187033a14b447d8c8301a605fc4be80450e6200b41aa83570072275c00480030026273c44589d50cd60164025830d13a60e0c269802f128219ec4528783123a118c296801f139a16e419a867d0d5a218c51681af0a82249444981090b962a5c07e86f108e20014168856d10ee240c15d85fb133500e601f81b31af21c6a009c0130cd62752009c0090006004c2e589d68027275c00489d50026276c00188a5133a043c01b878101a100de4ed88a5133a043c4a0867d123a285c068845302822354505401393ae004c01b8009005e012c3ac894109a6274c0d781a10326000c4528461023a039c1638168806f275c017800913a627542918c4318b22db45fa82351146004c6418adf0096134c0d78541061a08cc39380b10daa136c0b383411a2222646d18003114a250401b800913aa000c3ed8048806f35940c38d79133a1d640a7803315c600dc0048c4316da19d40514037960e06f40168d81154200dc0048003114a00bc4e9823312821d6401981a10096064c14b8681008202ec05781350c7e17ec1e58419012e0e4a01bca7906ae00dc69286a28067274c0d7805e802700bc00489d313aa004c6218c5916da2fd411a88a30a4602945ea8d110e4e02c436a84db008635940c3824b139a273c30b8b8302ce0d0444c816b1b4619d46048633081206f40bf802d15420d5c0268033190600e2026c02f13a62754025838302c6096c26f80c9029a1184702804d0252049442a8119041a09d2009c9d70012274c6218c5916da2fd411a88a30a4602945ea8d110e4e02c436a84db008635940c3824b13aa27344e786171706059c1a088991b46018400489d3035e012c2698541061a310c62c8b6d17ea08d44518523014a2f54688872701621b5426d80431aca061c125802f13aa27344e786171706059c1a0889902d6368c6418013160e30242638409037a00cc0bf802d15420d5c6bc871b006e1d1c6c68d8f10a62b741548d2480c3320c5838409037a05fc0168aa106ae00fc0198675098d00de00489d3035e012c2698541005e000c452803704b6118408e84a907ea01342cb40438012274c688852316da1c9c62180b10daa31645fa82351146136c0528bd5049627544e689cf0c2e2e0c0b383411132368c32580431af2320c5838409026605144728aa106ae00fc53c8d81025e19d42634043939e2754021404b8096002400185cb13ad012e4ec804b13aa275c02cc7d71399013633581530a59012e68889d50096358c4ec864b19062db43938009188602c436a81670c4a31644e98523009a22646d1866b17ea08d44518adf030e041c6bc88e515420d5c01f8a791b0206f464189d30a4631646218b6d00b1017e2a9802911fe26e202ccb070cea028a026cc831769012e4ea800913b2000c3ed89d700932b1435881788087002400189cd00fa275a01fc165069a381201ccd11098e19ac5fa40378a9206ac1158243030100be4e8867513a9002e05a8184801300bc23089d50012002c01b89cd0cea274410a89d701ea01c40a187d7000e276403583b704b613341c180d900bd00de4e685bd14c9002e00489d513a619d44e889cd0df603d4005800d0d3e1362017c9d500122734452802f0b7a19f43c5867f028e236c56789d6805f274c4ea8009009219d44e8800a8057287c025400b842a27342e086fb13ae03d40a187d7001a) (q (ReplayFast.packedGroup 6 0x400489d50052001401580228013001c4ec8001001a000a002c0030002002c01380108007274c4ea802d003500064ea800113a600b400d40018066274400789cf03420014000844f0896110c28184ff002627641c1819304661dbc0c7862304e20d8412780970656026413a833b0666063409a841f13ae002400f4001800a003c4e7803313a2004c4ec83830516116400081a114320d8400183c90ca1000e002828b0002275c4a0800f139e27540018015007a004c4ec8383143200bc0188017119e00e400c801c806719d44ea400f8006005401e89d5006a275c19a800f11be0064068400f8006005401e803b001e00ca015c009005500a60048028807b00241d640138012004a00cc009003100ee00480ce807300242d840378012020201ac009021d006e004801a806700243004031801225aa00ec0090039005e0048016805f002414e400f8012003a016c0090805005600a800993aa26b4004402b802601e401283c1077e19ac1e84029875a2a345008630804f01fc011402580422744002866b1361008e08e8225146e1cb2010c67513a900460a88010803304e409d87df13b500260048004800f0064003401f852a276a00ecb4713b5005e1a489da802b229c4ed40138102000a008c003044a004a007c47113b5003608e808480030064001800913b6229c4ce87ed13aa25ac271808113b2001c3c481b10e3a274c2a08383001a1e444e685c10262054422c828b13ae286c10e878508e21cdc000856d004e0ad401a800f000600244ea808113b20e0c22c828b13b627344eb821d0fda1e2450d84710ada0ad401a88a7133a00343c887850eb2220c38e89d306c2250421e815e801f250c00789cd13b20e0c15a803d004e250c13a88910502016a007c275139e049c119806d130d00262828008801b276c3fd86b10c11002e00580068007001c001400b82222752004c0090cea2752004c005001201bc4e840098262275400489d70016001c00189790fb6267400280230c522ab2005c9cd00122754005868d134e001c0018759128203dc31489c48017002c4e9800d000a0684517876f0745003600689d2801700244ea80070006273c0058ac50d5e1ac4012400b93ae001c00188a5139a273c0048005051627543ac800b13a606bc0078941139e223c3ac80070006229400489d5000a05ec008831b021a1d3a008c9d50012002c00689d2801f22bc22c8151001a0c5c18c83bd021a2d4c08e858714c60b54487803502da095c09a809302ee241a006c005099e046a005c9cf111e27342db80070006269c346807b0aee042c2a7882d002e14443d786ca80132754005800d13ae00144ec89a5000e000c45384d3061a0e0c14589cd120619ac10e88ff115e11640d08943005e002413a802913a5003600589d713aa273c0028335004619f40f3400b93b2134c1868383000a115412d83bd09c204f42ab832d037e06ec03283f5109622bc4e54009800e2764269800500062294581813501e6036a003c01113b2002c4ea8009001a10140028015000e0f1c018815b053e003c399401580222764002850513aa276c4ce8046800f00444ec800b000e275433a89d0800f00344e689d50b7e16ec202800513ae1d640038527128200542cf85090ae6133c0be89d3003e046a00ac005077a007400a801113b2273400680b70516275c1b7837315d20c5c18c8a6304be0abc3f288210fa5007e0ea8015939a00344e785b713a900464e6800d016e00740028383003e276c4ce80150042273c0158455076a096c008850309fe27542dd85bf0d3e011c1d9813f0eba196c24c805506fa15541f2840707fa108c09b89d1008208c40cf8188802300844e7801f00222752010c9cd001a16dc4ea40158042001400f89db133a273400680b70516275c4ea85bb0b7e1a7c1d98015005a12643bb8abf027e29242e8859f13a2001c019894113ad00ce015825b0706015400284550516275c3ac840f0d66168c4588449087e01742e4402d801a007c4ed869f003a001405b835f062216c2015c9d5003e276c4ce800d016e0074002808d01e228fa010c9cd001a273c2db89d4803f003405b801d000a1414110400d801a2752008c01d0706276c34f80050516286418885b0801b00344ed869f00350036006867513a10036002806f13ae00141458505077a273400689d902a2298c12f87e50042007400f81a1000a0a2c00689d9077a14144e6815114c6275c4a080070eb21fe448d8787002100864e9810101a1007e4e68007139e275c4a0801f0ebd0036002801d134a014c4eb8005003a0a2c1868505070602a44d289cf0eb227344a0866f003e274c284855b0d3e003200fc91b000900764eb801d13b227343eb89d4803b085400e8505000900764e6801d003e0cfc4ed401f803a273400f89cd003a0cfc4ea89d7000a050c2ad401f8076274a00ec01d042900364e689d50df60034361401d93a2275400289cd01ea01bc003401993aa044433a89d08027115c08e809f1209002e4ed88b50b860052004c67513a10016005828f0012000c4eb801f000a002c4eb80090006250414788a5123a00840048003001604c445289d712820a3c144828d174a247433d888100260c34269801d064e29342fd8019133627b413a809d062900864668050803f00dc4ea401d93ae00cc4ea401393ae) (ReplayFast.packedGroup 0 0x1006e0022000c9d5004a000401089d0800327543358003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800000000008000000000000000020084060000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800000000008000000000000000020084060000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800000000008000000000000000020084060000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 78, 86, 91, 101, 171, 215, 231, 235, 250] 0x400088000800000000008000000000000000020084060000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
