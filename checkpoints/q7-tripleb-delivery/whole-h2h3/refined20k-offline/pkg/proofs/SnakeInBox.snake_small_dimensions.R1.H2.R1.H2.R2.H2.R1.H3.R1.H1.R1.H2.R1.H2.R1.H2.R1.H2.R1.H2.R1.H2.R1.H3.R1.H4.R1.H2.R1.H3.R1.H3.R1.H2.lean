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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2762291cc21186d1486636820318dd147e538860a8a3b26743f9851b8eae146641d8a791069145e40f89d888d70ef423545158eae070a288c4d503b1143e4e8819114561112286ce4503d2391a0d2c1450349142e70a8e171212242c0e344918eb226742484503910e112a27fc59f139d13ee6af8d7489f337540f38dd689bb399c26e44f5877a12d2270c9d50b821bda243c4871ce113762438e6e891b12344ec449d91f223dc4f3449b8b9e1744303449793321c644e14489933a122224ac5b50af1124623a8830891f134c25c448d8652291c195442b9c2a10ac70b448b9cb6138472e44898eb220c2243ce6b03d639b223dc47b139d120635886af038511d63fa847488f7180453e860288ef1ab435581c288e311c44e642fd916a0bf2237c86908dd11d63f981c2832306444e844718bae29f42ea446b93b606bc235446f90e221e44ec830d06e106960d281c6840f31b41038c6e88d7133c25d446985c6292416f446783d613ea22fc4b713b5114e1438281037d113e1f583f30132109c0e2444d8eae20c2225c839153620da224c99d0fb620c2223c843132a20ca222c18b13a1110645e88bf038510fe3e587c5038d10f64ce89da8863176c4e6441d89e226ac4e944139082104a20ac38b06e20c5e18b8319037d104e42281c6881f177c4e644098fb21f740e1440793a607e451681f487fb0e2c4e643fb861e0c2c0df43f9862a0c4c0df43f785d20bbc0e243e39d1a3a72162c2c519a50f7e1628cd087bb0b1466743d1858a33321e7c2c5199508de11b8be6879308dc5f243c7846e2f8a1d8c23717c10ebe11b8bde848b09145ec43ad848a2f5a1cec24517a90e4e1228bd2872309145e8424984922eea1c7c24917710e061248bb686c309245da435b84922eca1acc20d17550d4e1398b52869709cc5a8434984e62d3a1a1c27316990d060848b3086430974590431f84ba2c7a18ec26b162509de1358b10847b2c0c13b823d15e90c1e13b8af0860b272c2ad4303938e150217ec99d05f31d6447442f387060dc216ccce70eb633a2162ccc7039e332214ec18713a10a6e03d80708533230446181c284eb0ad401782bc84e32ca459580898b1a02244ec4249975e07345d84245979a2f3c09ac64913a204d432589d2847f2ef45128bbe846f2f6c0f08bdc845f170c4ea422b97362e645b68a1d16dd08361068b951705083613e822f03e309cc5aa8243168e09c459b825d164e09241158237047e091410681f11d363a6455b41f183e22b12106c20d15a509161228adc847f08fc5754237846e2bea115c22b161509261248b18845f09cc121810904ba09ac5b48b6b16b22d4c5a18b4516762ccc5908b1304ea043611e822f15e62bd45778ae3021a2b8213acb0315fe09d213ec273048604245bf8b8116da2dbc13c8b6516a62d1413dcb311652282c595427996de2db45ab8a1716b109de13b8adf03922b8213bc22f15c509d62f989ce84e72d240ef8b4a848704241388b34821309cc13a8243047a08bc5828b0715fe2bcc57a8aef15c60424570427584d62c52139c25d164509c6138826b04922c5a138c25d164909ae58681dd161d097658d81cb163909261158243161108ae11b822b15f108de11f823715d108fe122823f15b5091612282491d323a5c55a424983e22b0a122c20d15a1090e115823d15ed08ae11b822b15cd08de11f823715b108fe11f82431d2e3a54559424383e22b0211fc20d159d08f6115822f15c908ae11b822b15ad08de11b823d1d2a3a4c558423d83e22afa11bc20d159908be1158ad5045e08dc7488e8f155908de0f88aba845f0834564422b845608bc7498e91155d08be0f88abc84572b2c106c9c9158d07c64e28ab880170024535800a83db0024534800a83d70024533800a83d30024532800a83cf002452d800a83cb0024520800a83c700144fb800683c300144fa800683bf00144f9800683bb00144f88006839f00044f78002839b00044f68002839700044f58002839300044f48002838f272c4e389e2838b27244e289e08387271c4e589de837f27144e489dc834f227c00541a58ed2001a0cfc72f00050616396800283071c9c00141738cba001a0a4c6310005051e3178002828b16b400341438b52001a0a0c573000d04f62b88006826f15ac00341258ad2001a08fc5330005043e2988002821b14bc00141098a5a000a07dc0070a520012079c0070a4e0012078c0070a4a0012077c0070a460012076c0070a420012074c0030a3e000206ec0030a3a000206dc0030a32000206cc0030a2a000206bc50f001103362858008819713e400440c989ea0022062c48d001102be13e8004815b09ec00240ab84f20012053c2770009028e13a8004814309c4002409f8292001204ec1470009026e0a280048133050c00240958282001203bc13d000901b609b800480d7029c002406981460012033c0a10009019604f800480c70274002405f8136001202ec0990009016e04a800480b301b4000405780d6000202ac0650001013e0318000807f017c002403380ba0012017c05b000900ae02c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d006e002801b000d00660028019000d005600080150005004e000801300050046000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x329c399472f99461cba3d7cc9f0e5119763d683cf0bfe327432e8cae8bff17fc65e47ad990e1e9663887a198b61e6e6228797986a1e4660f85dd98160ebe1ad8bf687232e7c1b0435b8be217741d7839117822e741ad45dd8bba2faa2f8cb870bdf2d6c5b845c395de170a286caed0b850f8e1f1850d0be23a0a286c5ef1d150f8e1f1850d0be23a02286c5ef1d1113462868e4309a238e2286c50d1c991e3e3c78e4109a238da3c7c50d1c951e263c48e3f09a238d23c4c50d1c911dce3b585f31ba51dae27c8de08ed31d9c2f98dd08ecf13e46ef47658ec617cc6e6476389f2376a3b0c7610ec60b6467947638bf634023b0c5f71a1d1d7e3af876105b233c23b0c5fb19fd1d7e2fb8d0c8ebb1d743af82d919dd1d7e2fd8cfc8ebb17dc685474f8e9e1d7416c8cec8ebb17ec67d474f8bee34223a3c2c50e8a197465b47458bfe3312399c3df0e62197465a47318bfe330a397c3dd0e5a1974659472d8bfe3302394c3d10c06197465846038bfe32fa1d8c393078e18ac1cecbc507390e4e2ee8bee86c3180c1d8839306c22f0a301c5dd17d9170e1a185c304e20c7c13b83070c051c9e6dc838d1b6d18fe44a89ce8aef133c27184df0c7d13c62788576821707340ac812d021515c60e7877f0eaa1cc22b7c1fd022e15c42b7457d8afa276a2b1c9d3024e158a2acc9cd0b76156224dc1cb0929125e24d89ce8017002c24b45d9939a176453a840e829707842148129032a04640a5472582d628840b644bb93b612ec52c84b68153077c05447238976276a390c4b313b51c7e25e89da8e3b1b3c4e946cd8d9a274a192c32513b11c6e0e7873083d707ac4d9450983c61daa0f6c1ed0a11175e2eb89cc8bab17544e647058bb2273237ec6f713a916ce0ef85b28dcb20744ec46e390322762326c13513961932123c1cf048d079e0f388a28dbf07340854327864e2762194c32913b10cb619689d88767079c1d946d9839601c236ac1c9005906360c689d084ff078c13f449383c2052a0f4c1e9092506260c489d080c3077403041f383e6274a365c1f513a507de0fb89d28d8f07b44dd46c58016270a361c96113b51afe4b589da8d77258c4ed44b5896a276a303c607139d18be0e585788c17182c4e746018c02273a304c609139d181630289ce8a27002c289462b870218bc5d18ba504561aec3178ba304562e645cd8ba50c2e2e145c48b730c561af65ab822f16b11aee4e68b8317122dcc3158b57016e2d6235ccd8d0a66363a355c9db133e1a9c2d44699939a1bec2c5843088931d64224469393a2049c0ca81908d1b306c3468c1c8d230f040df46038c062c02245c48b1cc11a062458e5e84e309c459645c38b862cf233cce3b128a38f2339cd3b05e234f2338cc6d0dc231ba337cd8d108e363a333c887139d19861c383768cbf1a440d481c703c6071232eccad0bda32aa32dcc7b18fa31b46378c61147e316232ccd3b0f9a34f232bc6cb13a519561b78a1506f1194e15e89fb0571063e0c789d08ca325dc4b889e68c97096c26f83ea8c93210c41f89e68c87095c21383ee8c7f259c3ed89d88c7b0df41cd83788c6f11e40a884508a8726d42a145ed93aa1c6c4e743a38746273c2f1c59d0c01177e19c884713b1173633e867f03850d663f287e10385083631b8639046e09143148bcb049217b41ac820d0212090c1398bab175a09e42ef80bd96b22d5c5cd8b9916522cac05e85cd1399177e5988b450bbe2d645cd8b3b0bc6273a2efcb5316822d445b38b7b17062e421acc5df16c20d6431dc22b16ed17b61ac822b0bda2dec5c9820d175918e62ee8bf28c6f30146018637047f08fc5fa46378c5218c65e383ad079218b62ee8bf08c530e3c318862d172618a42f68b7c8c632ea4317c62d171a2e0a316c62916f22ddc13c862b8c322d72314c6190bbe2d8a30cc3490c32186c190831d0c0608f230dc271165d18662e18b3e8c07180c4e78aff0aa62bf2301c9d115fe014c57e45ff9972079465d45fb99ea078c67b45f79a060a3c68245f3939e371c44a8dc889a338c42318e328917122c72e84d11cb5122e24589da8be339f40f68e7e8bdf3a140058e868bdb177c5b383530b86179e1218b428bbf0d2c2ef834184e20d022efc5c3168109c65948271139a021c59545dd97d21a044ea45db83de274a2e7cc6d044231ba2e1cb3909fe2cea2dac1c70b63077c0e245af84a60c92292c9cd071a0e0c29284308b5b20544ec45ab86120bfc0e245a993b6258455089688b4f07e44e945a580b601740ea45a380d6019c0ea44b98972276a2cfc9db133a22d44b0458f915e22c40e14143939e18140a1858d8c22071a2c4c1ab035a06fa2bdc2bd04ea0fcc1f580ad0af515f64bc88a712d515ee04c81c48aef1d6441d457587160e342b9c5dd139915c650681d88adf07f408b81da8adb1e043c381c28ad7115c1df83ea8ad3109c21481c48acf276440d8a951039050e4e78605028618022b2c81713b1069641d81a51061158e0fe81f68abf07fc0e2455d9c2a23fc70b455b885204641f8421198da084463745598b02175a2abc775038515562dc88608917396c72e848b12fe27622a3c6e50dc6279a2a0c9d50e221a9c37b453390a621340e345318cc22752297c4df064914b6514818c8a57240448289e68a5311d44b04527917222dc0e145258b0e) (ReplayFast.packedGroup 6 0x22223b4c7270ed11dce3938db50ee529962e18dec94c7170c6f74a5b8b7616fc0e14a5790ee1b1a52ac1310dbd00ae0b4802b02dd29462908c7a9493247c49289e68ddb273c078854902851bae37686eb038d291e43986c693771d544dd4a418076089449742ff9a760bfc69e49ef90ce27ba51ecc6d043e31ba144c289051a06fa518c9db0d4e26843614a2d9736185c5cc4a2b93aa2a1c2a04a2985d60bb44f24a259106218250ec3f704ca0b9250bc6731a9128562e187271be6349c68d8d2f1a9635746b88d851b3636bc3b48def1bfa282c6fc8ded0be636ac6cb8d811ada356c509c6731a89282e33c8e0f0be2226c3e987cb1413121c3e884dd13f5205e493891c841b048440b820d140f0674603420d8c5608322e1cde311763792286c50d007a170a4fdce7b07c527de3468bf4806300c422b89f5823a05a24a4c195129127ce30381370c0127c6309861513cd27be2c585648a2f29d428b49ed939e071c2a581428b2f273c30785910c0d126e2cb849a91eb1d6447a49eb84a621d6133824687330e6443a89d893d300d436a49e3813a071236bc59d0dad278627784be80e7023403949df934227762ce883093af383c44d89ad0be3387470f842b1c0a382226cc7350e35117622e84d903d917be2f8822b0bdd272e6a289c99a3234ba0cecc1b033a307201bc1c5123200dc0b549c78826146422587510b26071a4e2c599038504865df81211779270e6fc8e089383310c62549bf918226ea374cc6d0dd231ba4dec11d07e126ee39c871a93730a5c14981be936f35946b649b599aa097c66b49ab884a26aa0a2c83b028a20c2083cc6d0dd631ba082cb9b1732041408381c4834306840f4474d838e104c3a6883c936736146cd407380e61b624d8c04b129924b61c383709247248c49689e6935f383470e45df8bbe07124d6c89d0f96121c3e887fb09ba20124d5c42313c9266e1ba8a4f06e126666258c60932f15fc3174991939e183c2c98606931f134c25a463788ae18da4c4c9d90e8626342b249858b3218ba4c0c9cd10e214f44e6858b0e0e175a292c251037d0ff61fe838b0c1e149249ec0b3016a06fa39fc93d123e24722b8c73f0ae125fe0f98a290d95251e4a386c492d724f4490c921123905ae0b58a2302e1259611486fc82ab05540df496387760ee40df4961822204bc36f495f856e291415d495d939a161c3078430915722a445581c292b71cec38d49539152254a4acc8fb11fa071a044c0891399255e2f686fc92ab066401c87248a5b2744296844492a71cf42b84691877e1a424a8c22d046a27924a7c11d08c2096c3258a5d07d1253601880b5029e1b524a4c11902dd25164ec84d300fa0c9249cc1b9036e06fa49bc035121d24d61298246926709440df8113078a06dc498c12d0dbd24be230811d1237059c5178168923306540cc81c4922f0214192490f84b6118415a490584521502480c039033205b22e2c5c50c5d067e3a9871a830b06140cf88e891bf37d470548dd9bea381a3b2cde91b7a1d9246ccd931b4d233e3d88d82919735a46c148c59ad235f2461cd411aad17de2fb8d2a917f345469548b39a2a34c23d7c7af0bf522c66398c88914731cc64747c98d4231723e3cc4718b91f166238c628bbb177461b435b86b6304a3e0cbf918251efe1ad8c0c8f7b2fe460647bb8f7a1eec3e38dea8f7b1f246fb47bb8f761d943e28dbe8f771ee43e08da88f731edc3df8d948f6f1ec43de8d7e8f631ec43dd8d6a8f631ca43dc8d588e5319743db8d428cbb17dc3d88d2c8bef17dc394874f0cba33722fbc5f71a2d1ca644f872911431eb4650489f8f9e1e963d28c8a8f9f1e6c3d0c7a118e91e6e35087978f36317a350c6a10f231e5c62446a18bba1a3e3c88c388bbb13442dac5dd184513461ad83af875e303a14dc1cb00260fe414d435b89a20c261ad8bfa85ff0c243e787d505fe16d232fc68f0346197a24ac7f50afe072c3508599092915864db85608c3326d448745f18c3220522f7c61906c32e241b085f11741134630c8391872217bc5c5448b89a2122a3e6c7cd09151f4e26887d2913b1f343e9489b9c26388a44cce111c4522567098e2091233844710488d9be2380a444cdf11c0121fe6d9877290fb362c6d048799b12368242ccd8b1b3d215e6c48d9e909f357c6bb48439a6e353241fcd391a9920e669c8d4e90531d846904747992a1d1a412cc970e8d208e6358c7e903f31a463f481d98d6320240dcc3f18a520666208c54841b08346174817841a30b240acb8907211866406861916bd20365ad8b7487c739d41f148059ce60f8a3ffce751cf11fee7398e788c5318a460b462b8c523052106c629041a30621d8c3b117f918a63fd862d07920eb4315862917911fee1d88c008ff30ec45ff43e39cee0f8a243ce69090d122e72c848a8fa7395c24546819caa1a023e8ce530d01134671784d08f9b38b4268478f9c561e3a3e5ce290f1d1e2671387888f931f1c6f347739b8a1dca3b4cdc30ed117ce6e084f90be6373a27cc4f91bb91f1e3e287c71b7617cc6e547c789f237623e2cda50f8336443dfcd7b0f7b359c3ddcd550f7334fc3dbcd290f6317dc689476199ca1d823afcce30ebd1d7666f875c8bf7336c3a745f78cba0b662fb85fb19b20b6467545fb8bf633e22fbc5f71a0d1d1e65487468e67))) (q (q (ReplayFast.packedGroup 6 0x133c0ec4bd983862aec38d4bd7822a042a268cbd3139e2e0c51684d097ab2b042d349d793ae2f4e5ab80b716b12f466268c6109952f3e1cc8430979b2c5c69945ad93b221c42c585ac89eb13341de84f514761c7a4dec45713792f1e3bb877d03852f1652f84b895371a6c34e81c282b723bc54d88f082b305640ad8316806700a401982b894db095c3218a2707e515ce2b9843114da00f41148168964f0dfc59345ab9a7616ac69e4bc38e5e2f0663b8c8c977f0b4c16782b8977b22cc5094bbb8706243a5dcc11307d5019e1928067065917ce53185f3024226d428687b91b591cbe531872e8f5f298c3d7473394c61cca412ca6310491d1e53187468cbb298c32e45f794c617da394ca630e512ede26683b707e5222e2dc888a976b0bc415e4bb38d22115422846799c0a2c747068679113637e44d68df30aba387220ec41d05f1132626184c915d52ec669a8a16975f276c3f686c29743046c21483f0938331ec32d867113811f5669d87d51a79132e2908c7683db132c0f648dd9c32386c2ae8df311b92dc670a8e1712162dc25cfc97915292e760ec81d50452021c2eb409981320fca595c9d910822caa5c5c20103f627925c3c9db0fee1b0a5c0c61d0c46142a531cc9b04523262314ca630c522dfe51a8c108c5318a46144a35983630746048a35180d2dc670a845d1c2d2d562db89ce969f19d44ea4085810a08940e98a37946e07425a6c7530a9e070a5a5c59d13e5098e131824688d711ac4ed4aeb8336065c4f24ae38b0218ba570c831153e20ca054c1c51582020c5708ae315d602a2544ca8912392d261c1825b04e92d1e5fa8b15166f3094613819d180e1ef2592c28316492cd639c83590e352cbe38885b70c0d2cb63f9844c80a7014c4e74b2b8e82145a594c413038e1d4441d4b2787122792592c38306f12c8e4e685870c1e15ca51fc1e10b19208e636821b18dd2076411881d18da31bc6328c59147e315a43fc87f11191dce3b9888c963f1dcc444472f8e5e1d72315c62b1851298e3148c2a911b298c4464b1d94c637fa58dc5f30ec3364c6d6475f8ebe26d43b08d2296331d7c68f4b178ebe34722f9c5f314c91da66d8876895bb250c24289d091571d2c45549eb81d223042b6825f0e350c2e149830b13d526ee06e8adc922f276426f89168ddb03bc376476d8eda26ea4dfc777137d15c6454857095471a742c185c492c305344b0429b801a0a6a140c3cb050106a63f781a888bb10ec5514395872a11724a9c7e112a52c563fc87c08f1b1e343c581c29623267435f46bb8d3e1aea587c04b05b52c366d78768961722ec45a84b49613012c36a4b07926a06fa582c7db13b52bee45a89da95bb036c3ec875715b92be651482bc845f0f0c1e281be816f02dc11789cc95ef21fc4444af59a223462579c4d10bba2b7e2918a068aa72b7c33789d880a7014c2a989d095e3219c4ec4aeb80b601740eb4ae99b2e2b9e5328dab0be52b964bf89d295c7019c03581d695c3018c03481d694db27342188a6d0ae51a8e35286a303852b7e6c6833f1b1d0416010801f020a273451689ce95ab018c56a48ab91561cdc38d4add8b1e1cf438d4a539a76294c69e4adb91b21d9256cc7951a211dee3c585cc8aaf1dec2ab4ad78aba38246f98df895ab01a40ea4ad38156168c0e24ad193aa1c2c37c86fc9117222c567c86710c12b363b88463123905c60b889ff02dd2b2e34b859b132d0be64a082f88b7b16f42bf869706252b2605581c4958f074c03281d8958b274c62b867118c231da561ce1d0f9527be4f789d8958307f42af4abf861a134c25f4abd93b613bc0d784ba95771fac3f781c286271fbc2cd862e85030c4c127828110e9196e63e865b18ae318255cc99d0af91bae63686eb18dd290e15c8a43056d2a4e2208a92954710e40e2890915452ade6cd8e1d1b5e38343b48ab594c637f2559ca4306512ac635389a112d9195e3888656950723cc54188ec81131bec2c585d6810f021c0444aaf8d3e25f44b64aad8d4e267c4b64aa587ee0af2551c1dd038d2a863ab871a953b08940e94a99822a0faa54bc25f0e7a0c924adc77512b52a564538a93933a25b22e3c8a70b8d2a1e04183288b8f267423a896c8353171c4c241a3983630740d181a903891636307858c94ff095415e4a7b815e071227ac9db099a13d24f0c25707d1275e2f78b8290ef133c4f0486f93a204a40ca818c8dc721bc43b89e68a2f276428b86e28cf319e44eb43b1824230244e88bf5033a0ec453bcc11184926b633c89ac8f9b19e43e6487f8e4e21fa3b2c5c30e4e1d923c4c6790f111eee09085c30e4e14344da87bb1c1517ce39385f28ff304843fc47af936a1eba3aec9b50eb91f3e090850d0f9e323a3afc9b50ebd20a64da88288c5704843154a7382420ec21adc50d02420d6a314c1210c511ec628689b502421ec46be465d824226d4286865c8bef143409089b50bed1f26090850d0f911e6e090850d0f351ede28689b502421eda394c50d024226d43948d568f7f143409087be913f0484286889e94d7143409087cf19111776090850d0bb91346090850d09a117be090850d0bdd1a86090850d0d42318a534c20d1035299e1068818919f04844da850d119d227633c889c891719e424547d38cf21f4a3c7c6790f1d1f2e33c87ca911b170c44648898b86) (ReplayFast.packedGroup 6 0xafa511c28913d113062608a229ab7122c3c484870d021ffc26e83e294470fcc51183ec9aaf1c3437e4d5383320182319c7430c6623826a8c9f114dd340e3388c58993735043d745b19c2a385c285843b087216c25f8c03917e1082e6368c6f0416326a5ddc14d17d5084601e8bba841f184428542078506081c108820f1a05353e21c83f29a9b383462f889b1bf237cc2ae8ce6841f31b4637820f04160fda6a2cb1d1c19350667f88b0977b2ef462d4d3b87de297c1f44d399a22349c69bc67319912ef66888bbc9a6338343b48ab4998333042eb4d2593a230240ce879a8e0727342c586130e0631ca684cbf513a230240ce8d089a4734bc16044cb958a132a686c6751a1934862c7891c97ef00ec5fb4d1f99221cca68ec69513db1bec37e451f93da163428f41ed89fa0e240f64d15876e15a46204bdb823a2f6a687c03b12f9343623f89d0807f00fc5644c25984a30ea159c2b30569342e1748a7e8cbf197c60e42c19a8a316a159c2c1056534263de85229a0f06cc0da81be99a71dc46694d0199aa385a55bcb0d1b2e3402510cd4910ae312457b8d711122361455b41d783aa28840eb4d058a46313265dc9190e49009e117814f08c20f1411782891976009c1a682b49a072c9c15d4bdf8cfa2f7c2e648d791b6235c2b24d0195ce19e267fc5230f8d1bb603b81f28b2316443764cfd8f1233ee34084dc99f3346c6974cf795ce34646cb8d2f1b0233d66a28c5b1ad933ce5098c5a99d300d43924ac5989a2b1255bcab71359302e55a8e5119d12b1662b8ac518c2302a678cd8115d133be646872e84ff07141fb827e99db00e417782b899d72db44e689cf170628b43e44ce99c1a339e70e8ce58f962822671c8a5102d2be61418af883db089c0f649ff9396316a15dc2bd13fe0aea670c4cf023a118411783ea99bf227c3d74cdb9176229466cc461183d335e4488ab5135f26bc4d64cd5887210ec0e24cd3914a250440b4cd1916e1db25f5c1b717d5248e2b08544888f111c4914a99899e2a62432c8650ef22182667c1c3154716645514c5598aa333633988c2999722d44ce8aae999322fc46147398e722a82281c0ed0826164c281497d87160ad235dc9db12fa1aea663c43711e513d64ed830d09e91b8663686e118dd320614c85a897bf15b4640449b9ac62f7a23bc477093514e629c86110bb11d2e3a584d8998b08040fd8b27188d330e3a8851899731a9465c4c99980e32644e84cc1827a10c24e5cd271a2219cc4e54cbf8732219c1b84cbd90ce175a65dc03513d205e40b6419f8ada067a65cc59b15c532663df8c98833f1cf4457819e994b1cf40cf478f8f1e28224c4c58b131132862c085990b89326e37081c4973f1f6c5cf4c998a4627dc3b24a139a4e346c6978a129127224c3624c138fae304a4f6c59713d9322e07889ec990f160424d4c818e7a1d5438d4715939e1c543944c0d84521bfc60646ed81f603cc2c6860b14e2165a2a4c58d0dda152453cca790c1531fe3c68c7d910e218263dc9a705f1263e4ed830d131d31d6095849291171e0c4454c738bb200f4610ca6f184210c25f4cbe906f131c63ed8757137d31ae62a88c298d3240c48389e698cb1cf44f74af38eb22bca019cb99020a00cc0e24af3911e23762ce89a715c11ee67028e0911b9131e3e884dc8983130426389e48bef2f145e98b6d139a273c5c18a2d0bed19e65f686788ecb2f145e98af28be71f7c5e28bd30be514363ef8bd3178a298c3b289b50a1a04843dc8da698bf2fb45054a1597da1f7c50a49ad97da26b23ddc7df178a2f4c53187ba91871f7c46147cf97a62f143e7484f8fbe213a27dc7df09f50d6e5e9835a8f631f7c5e98bc514c61ec262acbd3178a17da3e4cbd3178a1f223cdcbd3178a1e6a3dbc7df178a2f4c53187b68f7f2f4c3df489f97a62f1444f4a6b97a62f1453545dd97a62f142ee45ef97a617ba291cbc50a451a865e28bd30d4129a65e28a68841b2f141068c3f987e3152467c7df178a2f4c53188ce890f2fb424344dd97da137262dc7df1ab5314e5e28c3c98772f1461d4c498fbe3572623c2bd04ea02b45604c458446065c0b74be18a7e2f8415e453f90e214fc2eb498990e22622609c7831825310608e84cf07e9308e37d86991846176261cc9cf0e22163461ac51f0c0d28ee3ac88f28e3f276c38f8a3b096930ce4d48ae097c30e645f04827904e2b8a57ccb2715f130c62c586fb0b6e16342078699184700f4610c3990569307e08e84cf07d5304e43385c114491ca64e785b7111e26444f6465d978a1f7c5e9865d11862fbc3944a0997da1f4c5044c0f8a42315a606c11702e2026c0ec4c0b98f2310c3e34bfb91461cba5fcca4b05652fde230816897e702bc04f81c497e311841594bef94a6349a5f6ce63135239923efcd5117da35443ef8d5297db27641888d5294cf2f1461e8a668cb7319c32d4a6f886229bc20746e18dc2083c4e9467b8cf6054c4e84beb822624c25e2cc31036230ca528c9d318b2319452846a993b6133418684b48363275435481b113a51c864ed8bc50e412fa616582bc948700e41778a4297cf096c117802705691e1655a8e0c8eff1dfc3c281c282ab055c0aa41db8ade076a5f2c8b10f5d2f8e12d84cd07e52f8601e85d697bf231456d41db9582071404181da97bb31b41058c6e97b7)) (q (ReplayFast.packedGroup 6 0x209467186751a121f142658c930e661d7c604867f1be619f40ce8d27139a21c43378e25123a36a465c89d318b214843e38cc71146235c35886ef19061cbc3d78e510ab22c6468d8a130f3e34cc5d88c5b139e17dc69e8839189235cc43288c3109e21646d18d6f15ee361c6db854298e3276c2cf8c711baf1ac42e64dd5939a21c404485371baa149c6f74dd58cfa36a46f74db99b2e2b9c6cacb1d1c1a317c44d8df91bda37ca663c9cd198b32844e746bb8eee37c2065c0cb0afb22d466d89da8a87366c6cb8b0d1b29032e06580c593b626744ea857d08c21aec08e86bf09c60fa40628de11462274c2d486b103622b742418283198a150c11381d898e716940e240cb94ea032c4ea8bdf939a2d525dfc64518f506de0db81b90511032e0658a7594823782535ce511ba9291e0a7814d037d227e53587ae8d971b2c2d381350839032e4ea80cb0eb2378456e848308da0b4c16782bb0712182c21b89d501960b4c16782bb07060e343ac8add0ace032c413c78113aa273416982cf0576182c6f0846d0906227c4e9837f07122e2c0d785cd0b0211845ed82291bb5159e48e8463177e00f448e89cd042216042ac88cd0ace1bbc41388f2886f035c230811d099e269c5df8ced07d223cc01a843b087210dc67081c515f206d41118ac691af320c458489f99722f7a305c9cd05a6162c37d84611bb5032e065856180760e2c23082b2842326ec2e640cb93aa27345aa80cb1bc211b424189d515ba15144ea8add0cfe19ec33e80cb139a378437d8df101ba02344e68c7f139d032e06589cd13aa26ec10883b18cfa296a108cd270ce634445fa8a730c52299c6298b4f076230ec628881d13ae3424626865b104a20a44218de1090611b42b08add13aa032c48e846303da240c62187c518ee324c3998b171a663524624884f137627343378e250cfe173465c8c590f8e228c39789cb18b635cc42c89cf139a16040f689030aba0a0c702866f19421bbc64188b10f5e34e46b78d871af2366c6c08d970ed21dcc4488ded1c1a2c74573821110ce368a108c5d70422235a2b0c9d5019626ec6f8447b9bba2732065c9cd13aa2d540658de108da120c4ea8add08f615162a280d788c2133c08e83e903da0a0c676846d0906274c0d780d7198a2f6c57282230b4a2be421a84330389151623084cf023a0fa40f689cd134e32e42a1c11d08c219ec2e68c450eae331c57c447b969e032c6f0860b13aa2b74712867d0cfe244c2a1867f0cfa216c42e878d139e27342c08a050352166437786f1086211c4308803d060615142b0830508f5150e4e789d3033a310c2368483040e0ec461d89d71a1231343e284cb18b21f1c451872f1396316c6d1866f0ce6349c6888bf514e618a46298c510cb6324c3998b171a6635246248d731b5a366c586855d1c0a299c40e88251052210c42788590ee622444e68a2d1b4631642ae8b6d181238143378bf51706227c6cb8ae7163a38346f68e1d0eae1f2c5048e51133a2e7c4bc88f3030a1bbc3788a4711fa23dc47c88fb112619340a189f10c9e17642a1803d024a0c0a305cadd13aa182a44fc89f0f5e34e46dc460b939a32e44d385cd030606144e789a7139a32e42e6875711e619044d387111126273447d858d0b3a0a0c2cb860b110211844688d010bb231cc0928a751bad340638086f90939240e6368c6f0b9e085c57c48219a02385235ac9031c2d032e4ea89cd16aa27344ea86fb0cfe19f433d8df51bc22b74046891313aa19fc33e867b1bc211b42418add019614564e686fb131a291c4d38acb03861d5c0c188f311ee23e434a86fb0b161bf456887131042279a065cdf10306273c4c6811d13a606bc4e686fb0506118461181ed188a18443078af912b20804273815b11c204d435a895703ed0236141846119da27342c5846d0906336408e84cf03da0fa46228af90192032c21a8433086e07140ad81350a2a274c0d78ae503ee02340bb80271bd514564d38acb0a2a23ca410c64910da20826fac9d50f1637c62e68def9546273a6f6c55d1b7638747288ce49bd70a0c4e68cd90e4a0f1401a8be1062e0aa45f44de38632378a6f3c5db00ba07da6f2c035045d378e18b822f177537864ea8ddf8cea27426eecbe10571376e4e682cf17c22efa6eccc7717f5340e1868d5e97a3340c5e840d7818a11840f681af0506035c2738cc515f2088c5ed4dd59b0e37526ebc41312b2161c4104dd59b362c343b986791b972b9c6dfcd971b6d142620989590a12071a6ddc481173d15264e780f10a910bce18682f28f9f1f3c3974089811227324f9c95911e5165e4e7859d134e165c30389f312b2056c47986410ea216326dccd6f1b6f35e46c04dad9af23612054c56f09a602a2432c88710c929e62c985b28287273c2c68a79028526be44889ae9b532f1c39c81c29b4f08bc38f4da5845e307a6d0c8450dc9367e29187c4956f36046cd8ab68a0703cc2814d9595ce36226c9c7c90a4222c26c8c30d164915563bc88870aa931fe43385b918fd1d063e58d5a8a131d443a0850893f305bc4fc816c9b170ec461d4d479a8e316a6c4cdf9163a317a690c9270cfa19fc5e38d209af716dc3888d1c898326ac2604d778b961e326bacd191a45340e6818c769ad30e2c15f4d6193a230240ce865c9abf0e0c1bb4a5792561c2452b4d5d87ee) (ReplayFast.packedGroup 6 0x319a73dcc2313991b2e20386ca98431f5c63f487798422732350c1af10ed17762ee86a0981b1bec6064dd78bba375a711c5cd13a9375606e8e2290cb1f5c43249f59baa2742454c6ff13e91cee454873a8bc7178c4e7448f891e276a6d0cda113b1376e6ed87409cf31f6439c4a578fb6332a4d8c297136125de4bb8a56957b2af44ed465f8fba197a73bc7dd15451dd606d87748bbf177c6c64e75870624da588cb1113b514a606d80e913b626742944e738046007c0d14e718bda1c442ed4921927624824f1c3f113c605ba02bc05500ae075a737c11d1cdd39ae01c8e6a9cdf11843254e6d8ed2365c6cc866f1aca2312732ce6513b127764d389dc9cd70bbc4af498783c21ae24c1c983130e279a734c3f710770b8c50282e48f1f267441d46379c32393c3c743858a0a0ef431b437d870a0df45754e6783fa0654249414b83fa052a26bc1ff09ad177e6c785530bbd319e37f8c0d18cd278e01589e29ccb093c192407b93b20e1c03d8324950f020c0ea44d78106074219dc9d909ae0cec5434e018fae380254fca9f13a91a163428e63945e062201fc067007e0cb25eacbd513a53986441899d0eb21fb40a24e5f8106075a72ecd8710fa2bdc448889d07c6131c3e58e5b9c3a383455a8b0d1cb336dc6ce4e5792821e0c5444e558bb2103c3828087071a0c9233bc67713a9394e424885113cd2fc61778bf08e771cec55047b18f622b6c2868e4d8cde3592725c1c504ae113a6ebc6a119dd237e67d874111be375a724c0870649391e443844c98eb194c23d406b810601ac0eb4c6792aa0712032c06500d515ee033857a952b1fb454a47b9844607622b5c11d0ad51d067028dfb1c121ee470f874088bf117c4ed4ab393b22acc193406b93b201ac5598c749383312c5288c67138131d60358065064d0cbe12d832e958b15a40e28ac118e91a864eb87f91822309462686a1158a1e6a722c9db099e0edc25a46578cae3852721c88f0b2620f2720c259123138c63488e3082cf0474113816693eb08a44fa4e3f83621a7c0eb4e3d93b61fb42cf455590d21fb42aa4baf93b626745d74031844a00c26eac199008a14b2619c75918651f3e1868b868f37275c3fc8c11184a1ef42918dd518861e6c3e78c0f17f5175631f899088bf13bc22f453d939a21c429e85d4953b047454e4bf788122fda63ec7d718f938ee03b806d1a75026604c83ea8843099421046858bda1a12698cd811a621f2a71cc4fb10ad38de20d8e049c6b24f41b84a6191522982298c5311811330e2098cc3038d38ce09a815a9c6306fc2c48bd687670e6c1d94e2f808a0b7a716cd391add38ae49e83769573276c3ed8ab8999f012c2c44a918812333a342c1350d0a0a724b0c1b312c11c760ce8c248d9b1b3438e8a9113a538a63c688609c4f028c560460180a618022f1c7110bc5388e2208aa09c431d6c41846b58d6a385270dcc770e65384e4798a8511dd384649387711239382e4e6853b0c221c1254fc5b7111516b654f85ac9c0f35246ae45978b2e273a701c6591a21348e3d5891c986330c44e644c1876e13022d9c6e9147a16ca3ffcd270ce6348a2c8c5870b210f8e3ff83e29c0317244324597911e165a55fc1af157d35a601d8d688a9303bc2a44dff9b2e1da26fecb191a6537de6cc87689b43161c6d04a618e7a2a82402c99d14751fee3fd8804931f17b4394448f931e29842474415929a10526fac8af194937c62f787bc9bdf35246634deb9af22312247c30d091d35d66ba8d6c9a63365c6988e1c8fab0b046a387d5117e1bac5f24ddd8ed21dca065c4430195376e6fd8e091c3e1f2c24587ff07c633ec6ebc789085638626eacc4318961f1426549bf8ea626fa6adcd871b352cd670c8d5a957b0edc2678abc913f310c3cd8be5181e227a065c0cb134b27546864947934a251a0cfc67d033e173232fc5bb197116ce32f8c1a8b23071c20985b288ef16444e740d981ba036423b47758eea03a459a48ab81b603744554825904a1d7a3a3c7470ebd36e641288289b271d1c41447ff890e1ffa3fdc4870ff53576624884e9a7b31246b94cc7989235c2315c62b18a518a63148c528e67324c3994c27984e30ea28fc51f139d222e68e89d48a7314e44e647e38fc6222a652c7d919491076277841c965f2cbc4e749eb81ba27aa662cd7b13a931a61e28bba88cb11940f64989931227625e8ca6f13990c2e1dc830a937f1f9c4df430580a60c12562cbd115892fce0358bf28f5f364c3d74bf78a4e36a2065c11d01962d1e112867b17ed299e01d838b1ab9150e18683871335032e06589d5139a150c35dc5bb0b7e149c33e8da88a87032c4ea854319a21aec3978cdb13aa032c2a18cd10d761e7e56e8771123a1bbc4e688710b9a1eac2ac472f93b6375a35dc9d50196150c66889cd0b9a331232bcc691c2d17de4e9859d0cad150e06589d51c0a2b746f08c710a862fd4539862914ce314c4eb8b471876314440e86bb1886312c32d88250ef2368c3be87771a4e2734438866f1c4a19d468485cd0f8a32e426589d318b2324c29087c70e66228c46b875f0e5e1ebc58c8d1b142634cc5d88c5b107231246b9884f10b236b46cd8b0d0ee6331c35886ef1ca215643398ad9117e230c6b78db71b71150e66d8bf514e618a45338c5313ae2d1c61d8c51103a37546218c4b0cb6)))) (q (q (ReplayFast.packedGroup 6 0x285a76fc2e904ae0ae20f5c64903d529b60ff856914d93b762b68a889db722ec1db8bbe8ff31fe46128c27146a2882725c59d15c1156e2ad8e4a9d533aa44e843318662246238dc25f0cfa19fc2e6875508121c6a76cc9d904b6133403d4ed7935213bc4794ed58cea19ac52089d09da7139c2768a289da31dcc5738d4c9d9f367c677cbc319de29ee2908a7a9cb3361443e8af71cb2360472e8b0d1c2a385c6a6890b15ce2a346cb4917870e245a765c9cf17063b2a766c47516213b2e51687be9a9b2c746a64d519aa22732764c19d19fd021626f80849d7f25e43ed8aac8ccf199c3004cbd9d6e2942570c88f15c12f8e5108cfe94f7315c67f451193ca2e2c2884a5387e229141f6498997c6026453d444f9042225444e83e3098e1f2c70e8e0d1c0a0edc227474393a631642908c611c3516b62d689d88d1b275c6828bf50d1a294a2d6c743131a16b44c44a6994d232f26a5ce951d6e20745288ebe8a931a242a4435b8bde0d6a663cd4b198d34f66a58d3c9abb352c6ae4ec79a9234f241fcb19107d34d658c8d349d8b2c5c41f4ec3962e34d2399cc790e6533be63c8cee8c5718ac628420d8c560832314c629189d3ade3148c509d2b18a410647658eca1f1258ac7650f8d275e3b28c4c8ff3275c58a47c993ae1fe239bc737038517762ee87c89d170a1474a477f8efe3a2a717c8b71d6d1c8e39189da9bab38bc4e6411583560452543c4d5150d1a861db86a0986b30d44e740db81b63752356c7e90d59321e0088c869d0722ec7414e8f8eee3a3a530c7d914c13aee0e5852697bb221c55d8860944b19ac53a476f8ede28923a3cc090c56362c75d8c830e8e347c5ee8ebc9d831fd45654cbd903a32f275fcd1f0e8d32f665e87468bdf17bc3fc4ebd98a2313432d4ebb841a3ae6628881c8f1f1d643c746bf89c6133c35f49358452246a202c40512693ade3c08aa09d6b15a466a88048d0b27442f681350d092a661418d028af7276412d830d0af5278e1e28a9891bf37cc6fc85f10f96122c46f83e2814f029c4f146ed8036046469d8bf30dd9029e05383ea9d6719fc4ea451b8fb2146a6eac0e908ea3752418c59d110e20c2578cd65119637aa529c19d13a11ffe3ff8a5305811fc63c187f1061a2bc44304d478582351c5f788be9d631a4c1fb4c87802a321a757c1b51a0e321e1288ce08d5b1ab4643452f93b201f4297433789c6133435f4331866e0cc45754451851614142284ead8dce080c4e94eab88c2276412d8bb9070639d41fd857a9d53398c14e4ea79a4e19cc4214ea59b0233cc6b64a7d956a29f2603c9d1180e1a346734cbd9382347a4bec9cd0b8232f21f3c7770e750f961f283e712f9390e4228e42812b045c04a81d8993332643e34a8f951e27424c3c6f90e02279a4a2c9870bbd0c564ec8315128925861e689609d470e1c71a4723899e0edc391483f907220fc5f78d329443275c3de460d8b3a223c30646d782661b5a0e0cb17108634cc27d8a20837b06f40e081689d331d6c7094ce7982230921ebc3d71c2932f665e89cc94db29b456047d593aa1c4437e474991661f5239bc7490e6e2f623eacce70fa903be621852119bd03b607680ee9917219c2f0c58b0bc103be0778c8a8f3730244e88bf50f3539c645d8add081623ca67dc6e31c1518264a08783123918164e786050c1213fc7384a8f824e06547464095812a026c0b74a5f951e276a50bcd27163234cc41c8a1709f6331c6c2887d15ee22446cd8b0d156a383470e87cb09161fec67d87891c3238246fc8ae71b2e297c6c04e2f8df63a6236bc9d10d1711fc14e46878e221b5a2a4c5490d161a1c4ac815a943b0fdc23f8e2f143929e61fb826505c1161e2c38a78975f276c3578bae9d43276c3588e3c9d3f273c30a88810c0d2fee0298add0d160a7252fcd1914bd1f263e4852117f53a760ca803e9d3700f472a4be793461c6449f889294bf1ffc6b6405993b2096c52f8be700b20154192479b833a1e6a29dc6110a763952734c2831cd13a662c28bd09d2f15fc2eb49858fea26121cbc3970076243a74ac45508f21142382c2bd07321c1243bce7f10ed1c1615c803d0ca61c120d4c57f035129e6307884514f13a4e4ed88b51621257e73f895e94ab273c31f859d165d045608a8a549a9f09646a74e918cd62752673cbef05812f764eb8d088dc31b845ee4a7d9c1a2254673498184a215aa148c9cf111e178a0abc157052227a2383c9a9133a1c8229ec9cd13021c1c2c58a7d0a792f7633886eb13a607745ee81c49d1f22dc73c4e8d93a2063c50281909c8f16744d38e468b93273c2ce88870e2217243034e8b83861d4c5ec4a8d8d7207742ef49f58cf62b7454689f488bf276c26683b708bd3a2618689d89d0f13fc2ce81f2943b28740e248059282201272dc99d106126b66b68d8710fa2bdc4488e5b13593a0e0d88e82951f26745888a8f0d853a165738deb9bd63662741c4b10d8537d63c08df492972e0432b40af835e02a2051c0a3015e0fa2005c94b00153a06029855110dd225e2bf8bd08017225c0054e7f807a103a543c201150d39f61488936950f10cc23340258e4a009429649f9823206544fc459193b611d42cf40fb89be2a1a079c0fb01da03cc2c84c1d899e15dc4ed462b8c56306c3148a7314672fd45198c1c860700f41814c678df6) (q (ReplayFast.packedGroup 6 0x34f4339820d0c5620746dc88431c0e35e46c2887d19060a0c52c8cfb1c0a118478a8e2504b60e0c52183970576342c5b6803304b611844e9803b0d1217b402982b702a62a0475840339b4600cc26cc1530d2500ce2ef83f70066366c54087af161a295c69c87731ca235bc26c457b93b2358c337898d14ae35b46cd8e511bba36046cb87691a9a2b9c6d182b70fae097c4f744d999e23532082c66b0af6358c6bc89d90cde274c0828689170630242f78c110e3a3c543708da31be60834315881d1a2232f46dc8c831a3e3b1427d885715ee389452b8e5117ea37c462c819d1a0a31844d68d19198e36146cd8b0d156a317c6fc8ae71b2e36046b684610eb2014c087867d02a61714204871b16da273c5168e77152233ac3d7856d09b21d222bdc2830df61bcc2274275870629647858f071502096c230857b1cea0aec13a84a7093e08bc055804f0dda0712370c03b0df6170460989d906d2113e55285e9139d04166f98689181208345c185ef18221c74315881d1a2232f46dc8c5913a63c547128d790bda014c6938673108604144ec8d630cde295c27d8e5110ae067467d8e05089e274c6348461020a27642c5803b0df6014c1828153056e09441b4836d0daa19f40df89cf03963082227cda315ee320c68f8bcd1bde36146cd8b0d156a35347068ae71136365c6728d811c3a35b470a8e1713fe242421c86e1178631846828df107c319ac5fa41059a4e1a24604820d170617bc608871d0c5620746888cbd1b7219cc4218df318b2274c01d8f151c4a35e42f6805304b613341f0866f14ae39443358bf5033a33ec2308df11a0a38146308743179a381c42b82b71b460a0c5a48d0f15ee320c4d68b6d13fe3b1c6c28d9b161a2ad4227801f020a39643d78e2c87c3133412d803b14b20a0c1c18a811e0e3c2c23083e11cea0aec253849f045e0fdc02786ec856f162c37d830506d20d3c15a403b81860adc4ec803b156e285e6fa810f0cfa18f654889ce856f00ec4e98ab7142e2294087867d02a63c3418683830d1217b402982831b2218f423082cd05ae0e7c15d82b70d0a11141278035083a132449c84b8956f35e46938689181208345c185ef18221c74315881d1a2232f46dc867310862b846b184fb13b219bc42b8c5913a6285c6d18f151c4a17b4029819d19f6295c728866b17ea37c46828c610e862f346f78d851b362c343b98ab7135a27fa570c283139e17a45aa86fb154b0c341c1825b099a0e5c74d890e942f285c0614a8184b613340334a17942e0c3402985ed0d12274c50b81530d26096c26684611e3a0e0c14180671549285e4ec8f1c87c30a0c755403b80760f841e28f02929b2764186838313360a0c02c45dd810e39fa1f0c03b1e090d1e6fe8efa8077054c01d420b9a32331a01dc03b01871c444e7403b8d1230241068b830bde304438e862b103a344465e8db918b2274c230819d0cde162c6f98f151c4a35e42f686fb00a63a445fa8df11a0a318452b803b13a6118402980c31bc60a3401a89e9139e0d1c73b8f170569030e3ac89d308c2273c54085e90bea39dc5708707036e3c5c686403b8dae381478e8da316aa0a0c01d828300a617b434489d30dae381462c819d170630242f78c110e3a37c46828c61041a18ac40e8d11197a36e46f98de3061a25344f48d63139e2db4675840f068e28b42ee87331cd616c450b403b9e32273c2f4803b1a1a3b7c1eb83e104b624040618d63041633ac7704f1d939e06a478dc67d18413c66267871e9e2f173412f8f129dbb250476e4f158a0a057449f4f138fb238ba198c9d904b61334785806706613c466828ef89e1f34146cf49f3828a27ca207c137081d3c364bd85c6807700ec73f4ebb8812067a73dce7717ed29f66c28a7c8e370a0c687894d0e363aec499471b929a24cc0e5856d0e3534366878e7a99f704cc23f8ea8882b04cc6868ea8818731a42308283082a030c48d4cc79a6a331a35ace151c2e1ad4285890719f526b66418ef692fb35944d6492395761dba2f0c137024a1782182c03b007a25f2181c30512460c0a207c125081d3c2e4ec825b099a0cb2691c7951a453c26452877b0b9a24744648aa09e0f276412d84cd06493c1673789d89e0727641c1825b062a08bc45cc2891ce9171633a89d11172102429388b513b622ec52089cd0b02273c2cc888f0b8a06c42678c3309751fc614a838482ab220c3f84031837e05540184f0189be0cba75fc8a71d7d3bfe4e68b6d145a0d6a6eecd790cde36046cd8d971bb92ade4ec8d630cde35b455b4c9b93a631642908c9a9dfb141427a4b819702142c31286569df719cc6f74ef998c23bde2908bc294fb366c57b8b0d14f93bd66218ece9de7096c15f4ef1815a0afa44bc6fb112d3bbe0cc804500c13b0e68c8ec28bc31bec2f04eed84522f6a745c4cd0e3d268e4ed8d07091d256e0e18abb0eae256a49fc3bd1d151b1649f89a30d89245e48b89d88af7276426683830af53bae3aa87f31dd3223c4ee41a7834e20d23b7c8690edd2d2e68d88b28cef1c445a54263837e0fec131415d82ba19dc4e84ee788ae00aa22cc15108b225526abce0717de35721bec5b70df2355a199c9d915d60df419983289dcb1fe4603cc0717e93b8e0ff8e5e998f37bc6638bef97de34ba527c2e1149e0b7272dcbd509fe396a770ce1b1bb2) (ReplayFast.packedGroup 6 0x2762092c1250506043c10689db0b8200cc37d83590dfa19f434e8a9b0f1a0cc453086fb0a4e1e342e08737056d0d66019867d041a276c2e086fb06b21a7437e4359821e2aec4e981c3039e0e0c1868283154a24dc4e78939110e1794383844c824b27644338683021e170401986fb0cfa19ac1ac812519161bf434e8e290bd6273a15bc30d0506118455282b7147e273a198c3830df609d448783038b160c12092c12506050836019869f0df613820dec2b713b1069e63089ac80671bc401940c393b21ea41c1825b1c92175a019c345034e1414019405f93b20e0c1984033834e00cc52c805f0ee21bec33e89410de6043c0a9820d117624740de80c313a61a242f680530d26250445d8acd05af276412d83831e0e2a041418d230f52021c1fb8d690bad02664ec84cd08c2096c1c18f0b15020a0c04c83f7131200e415f420d806619f408782d70066017c6698f04834f0d143f8867d021e069c0dec03305ad069e061834513a606bc029868900be054c01986f3021e19f44918345037a22ec4ec830d034e274c390841d0d0a08320d3c8bb08ea12c425283b712ee1dc44b585ed100a334c4a0899d05fa25b409a897103220d7438587131d82388c36081a713cd0d760cc8173026a379c32689191d6a193c0f1861912190d1608783378cfa16420dec1bd0066276433e810f05af39ec4e741bd861a06f452b8336837b00cc02f82d702a606f219bc0c31e32274a0dec66b19a61aa42308c1f056206f216bc6890bda014c19b82d701850cde33e810f08ea017c01987710de6334c4a0899d116a0bf419b896b159a25b44028d4f068a1c2c3898ec11c461b040d38650868b00cc34485ed00a6054c09a81911232267433e810f08ea22d419b866b13a60c3466c811d157e020c158891b09da139c113833285af274c20a420d85ae2c9205fc2c11a79020649e854280bf017c019857b13b6141433e810f139e1c4473d89d309ea276202fc6890cd61d1c6418c09170617bc608871d0c5606745fa8df11a0a196c68f8ea702a619f408786f3006615ec72889db1a4e35e42f680531c4a11bc52c89cf0e321c3451685e90e22274c62c86d718c238144d68e7b1bfa27646b284fb1df6361443e829b1b46017c1ae8367069a02041068d9b161a1dcc6a68ae71b2e13346348d811ada33cc3d780bf16d9020614d85ef18221c74315819d1be2341432d8d1f1a4e37f473d8d651df6276404084cd18d202fa02fc0330de6043c33e89cf19061a246048b830bde304438e866b033a2fd46f88d050e22274c62c8c61135a014c2f68e7b1aca1d1c75384fb0bd21c3438c857b13b611bc7128e51050619f414d8da3181217bc608871d0c5619ac0ce8bf51be2341432d8d1f1a4e37f40a986d71cf6359477d8d791b0a21f44ec8e050d2628b452c8345041a366c58687731a9a2b9c6cb84cd18d236046b68cf30f5e2db41c3805e817f02fc2d78e2a868b0a6c2f78c110e3a18ac0ce8df11a0a196c68f8d271bfa39ec6b28efb13b228b452c848d18d227642668df30bde304438e862b033a37c4682865b1a3e349c6fe8d651df629646bc835f068a368c72c8d6d19e61ebc02f8b6c891b1984040429b90d21b82040cdf31cf6359451686fb16da225c6ea87af178e1ad46798d6d0dda397202fc9b10bea019c0408253091a24e40df805f053517d612d846114cd11be1418e250d1219ac3a38c8318122e0c2f78c110e3a18ac0ce8bf51be2341432d8d1f1d4e054c33e810f0de600cc2bd8e5113b6349c6bc85ed00a6273c38c870d145a17a438889d318b21b5c6308e05135a39ec6fe89d91aca0c3427d8efb1b0a21f4237871b0bfa072c44b89b10be917f6641868918122e0c2f78c110e3a18ac335819d17ea37c4682865b1a3e349c6fe8efb1b0a014c2f681530dae08346cd88a51c4a19f408785cd1a42256c0e78bfb1b4604b45868ea30ee619e45b68ae70f5e3a946cb446f981217bc608871d0c5619ac0ce8bf51be2341432d8d1f1a4e37f433e81530dae39ec6b28efb1af2361443e89db13b20c347028693145a394423786e11b4624b42fe8b6d1be61ebc1068cf31ada29aa2fecd791b4624b42fe471b8bde304438e862b033a37c4682865b1a3e349c6fe8e7b1aca3bec4ed89d9061a28b472886fb1be61334634871f078624f45b68dd5112e1ebc35a8bc719e625f4376cda310d22f72370c77917b917f672c8b6d1ada1ebc67945f593b613346d345c58ea220ca0d3c757034e2cb22bdc99d139e17f42fa8495165a1732019c0330a1f276c227c59f116a0416294803b8fea1732019c0c3006604142bd8033020a1bec01d8df50de617340e589d318d20a24227403b9e2a00ec08280330d12140427e8a590bda014c287457b93b2285a287c383114a25044e984610662054c349850f03220adc09a828f02b6233448e42b78706096c5408f0b16922b2415d420d8d2633ec4528d8d1b1e154c54685df0672246447e89f51c660642019cd270d1230241068b830bde304438e862b103a344465e8db90ce6210c0828c5913a600ec78a8e251af217b4029866b17ea06742308cfb1be238146828c610e862f3470389ad1a3227fc6978d3d1b0a21f42bd8d271a221a2401d8c091706014c2f689d30cd62fd46f88c59033a17bc608871d1a0a31844d68d191a5e32f43a18bcd13fe))) (q (q (ReplayFast.packedGroup 6 0x320c33e803719a619d4693819d18120cc40d886950d3e1a744e98c591ca20adc5e38da319c619ac56e89f517ea362c3a385cd02a614b45398eb714a2073c0ca8d1f0bbe3a9c27d8857139e2e0c5168df103ca37f477d8d851b362c343b98d4d15ce365c6c08d6d19e61ebc2668c6916da26c449e81bf00f601cc720403786621bd4198869d0102141401b80b312821bec087866b0a4e054c3b8891d159a2764266830d018627e416b403786621bd437d80810a0a19f405983310d3a1a7c728869518b2274c0d88d271be6320c71289d9061a35e46b28e05021e1a0c33585cd18122fd46c58747039e0674634815314e63adc5288d1f1d4e13ec4e78b83145a0a6c6f88da303ca37f477d8d8510fa2bdc09b8bf5033a37cc7128d6513b207840838e591ada33cc5f28ceb136224f40df8225122e01cc01b4137826e31a44ec830d13623b640df41378d6e2db420787af0d72285201bc259006d04966a38d6c810302042dd869d0249020619886f5066204dc0d889d90d3e276c18687070d520f141e180b300661bec4e7808106b227640d8869f13b61aa40f082f281871eac061435993b20c346c883831e163c1c31f85d5010e103c5e88533038e17942e242f393b20c3412d846107060a0c5408f0705e60fdc02a8de5057d0d1670a83d710420f54033433180661bec5aa86fc826f04dc059869b0aae21a42e0810f17ba273a15bc8a5021e256a09bc5c1024b00cc4f640b3826e27640598a5713b502ce37d82b704ea0cc46bc86fb016604dc4ec858b1ac604946d18b550506295c728866f190614147128d111c0a1a0c33585cd18122fd46c587471bea3c4c0ce846114e632f46f9825f1a1e347c676840f1d8a16c451084fb03ca215c1058a7c866304dc4ec8a571ca219bc6bc80b30a0a38946b181250ce6349c6418da31a223814341866b18122fd46c58747033a29cc65e88431a3e13ec5e688571bde36146cd8b0d0ee635345738d971b0235b44ff8a2103cb316478889d2816702cc0f28b54816702cc5aa41c18eb22504479817305f103060ce8d04816702cc09b89d90f6603044528ca50b99030614180b30f6a1ecc3ac8941026e276452b8e510cde1bec0198c591ac604946d18d111c0a37cc05a8d791c4a273c5c1899101da153c2a88be70bde142c2938c091d2a247460884630e3a3adc65e881d1b72320c37e8d1f0d362a6c7628409039e2a843a584fb04be1bac42b8af7135e2ad45868d9b1b0a082c5e18c6113c603041c58653127a0b341b940c188c628b42c58b6d0e0621dc4eb85e50c2a111c5fa40b381660c6c09b89d90df600cc4e98a571a4e07044c68b2b1af202d47128c830dfa03044528b830bde273c51686731a4e04dc4ec866f14ae31642c58d63024a368c68886fb081e3bfc375871d197a352c68f8843179a13ec6f7885714d635b44ff8bc318c21acc0ce858706ba152460441c19706273c6bc8e51026e2764337858b1ac604946d186fb1be6320c05a8e25144a17bc33982831a2238142078eff0e3a07042d8850b05de0ff4307895e818326c46f140b582a224fa059c6fb00660d1437e813713b200cc37d81250b160a0c4e7833113220a0c09b89d914ae1bec01989d3041a162c3838359081e178465f80b3018202d411783e50e3d0d6609b89d9021e256434d898d114a2a6c204875714c21cf459489f30c6a2444470434593a60a0c09b89d914ae394437d8033041a162c6f9870719061bf41a2840f0bc232fc05980b5045e3c621a2c12513a60a0c4e78b83068a35e401986fb026e27642c58331132217bc3398d270cde358c6d18d111c0a0d6409b89d902a238946bc8b830bde273c33982831a4e19bc6b181251b46344470280331322142c0e0871d18223bfc604838b0a9a142c34d8d790bde3a543378c591b46381454d8409039e2ca4083881f1b26210c27d885715ee26bc55a8b0d1b3636146f78bcd1a3e32f438e8eff029a38d21acc50b127e0d621aecd050f7e3b545b643599c4a07021a2c71d1dfe31a4230838b1a1e094471a43318c7e17ac1bc8655179d070665e8d4b1a3e070209bc6fb026e0ade34e85bb00661bf209bc13704eb33144e7413796aa04dc4ed869f068908360d886fc826f04dc15b810f0cfa1734293856d0df600cc4a08505123a1d644e78be704ea236c466873f124a08347174275939e0a0c5388aa504ea17943ec8f13100e112a15bc13713a625041c1812500661bec3d982831b221bf416689cf0d3e153c29382b71dfa247215bc46304b60af2106c8f3132a20ac4f88c34826f1bec01986fd050635e410685051c4a0adc09b8aa4856f19cc6938683024a19ac3a388431a22320c5fa8a731b163adc5288d1f179a381c604869f1ca20674339828318b2274c1c18da31c0a0e5c7358b6d128a273c42b8a2d1706375c3d789ff1a723b1c6d68d6f1b3636045868d971da1083609280330df61bf434f81b10506273c6c8863f061a0e0c37d890f08c21c1c55283970d5200f44a685e501121ff44018836824b04942e081e58066222a092c125056e0494341820d13b61704019867d021e274c37d805306b20da419886fd0d3a2a6c28288a50c1224944a987550f061cfc28084fd06d20e0c0a989410b8205544418abb0d8a3c24430857111e6218c15d899513ce07941678a290a5a130c74e42b79826) (ReplayFast.packedGroup 6 0x21946d18d7910ae2bdc3db8911139a273c44ec9d511391ede3db8d2716da1f2462186290ff2270468f89d30a42312c62c8c61178637f433989cd1d8e33cc64d84d08f6f26cc58680f38f0a22642a683e30a861f2c70e80f30f6e1c044ae494b8ce6349c3e48c430c521fe44e08d1f13a614846258c5918c22f0c6fe819d1442326c6798ec713662c3453488431c0e38146f985b10e3636046b78c6b1705251e6f087f11c4a0a0c7488bf5190627344e789d51222067443e893d0cbe269c49f8da3128e35e43398d270f92310c31487f914d2210c4e08d1f1a222f3470382831896118426786750b9a302428d8a21108e3b3c4ff8653065f358c18683831cea0c8c19749478b3a269c48d89d50b6e118408e84cf0a8224140a98ac70e923034596863f106d24fe4ea865f1e3524f64e68911126b2754496c65f0185248e4ea85b70a8224140a98ac718cd246e4ea85b708c206c475787d502a6245e01a88a89223378474889d908c20474267830d070621e42468807029e00d465d469b9af237cc2ef869a81b31fd406c48959d5e00d423085b71d5e22540a788a88d0737cc2d78af71c0a1a0a486c9cd113b3a3c3a441fb83f61ee244bc03d17390cde0d8858903920cda3a4c5b70cfe173424087488ecb1a9c28741a38346326a1e9c9cd10e2378470a87b707a62c8c4ae803d126903ce4e68871023a133c1ea87b70b2603cc3b2895c8d0735b43414895836206bc3ea89d290fb118408e8153120121e64ec809904b60e0c297822e864701f41918da490df310c437469b9366208434d486f9b3e074a41bc1c5103e2782415c1b1035e167a40fc3f7038a028441d4807900e2762315c9d91c0a37cc6d18383068a18aa409c9d91cea1f4a403c0a304b20cb23a0c43b0e811c7e6bc866f184216bc4d98d811b461c7a3fec7db16211f4e4ec825b070639bc29786908ae318a42b847bf86fe2c9c5c587b88ca738146f983470ca51ede5b8850b158e08a4705475385de1d4a3cac5370f2a39e424047b5961a2ba42fac7851bf222642f885f48d1338146f98d8d1b1e154c337885316e2359434446b9870614ba341cd810d72356c34147a984be021c40983268e0b096c70a8e1707b210ec484890b0b1a077c1fb87048ed306c40d785f68d7338146c685530cde26dc35c476584063bb23a9c039081d1d363588e288c332db476589cc8aeb137c4a745738d5a32020e9ce1b14f61cca0b4cd6d0c31025622a8169006a273401e8ee7051626042c48095158e07640e981c5010e078c12b858d07d215cc2ba8871188d1d262c089848e8307f424943d99c2a2dc41ec854783fe03ea0f5c54703d516ce6fd85e8810316cc3a0808113ee11ba3a3c60f17a11d0677b85b28a5f2764187852e8e7f22646ed471f95ee2c3438f45b398ae31844e98bc30b663b3a390c7c91dc91c7e3c28ae90c6f38746fc8e090bca18da1ddc3bb08fe258c4dc8b0e8e3b276c3f688b514bd17d62a885f48d072c343c2885915d22bdc6fc88991c12387c341471b8f0a38743e5885915d22bdc38ccdf90bd6382459a470d935607a2381ce250f951bc63f58e468cb33b1c1c5865915e91bb638989468d671334197455b88c2156a329cd6d0d66385470b843b0b5e2bdc6c085c5161a1e1444c86b30a9a385c1f1890b0a862a3432946eb88fe21ba370c3fb00cd18ae6bc862a8c3321646ad8b1f0c3117d62fa83e28daf16bc4628b1f1bee17f2362c7591dd11b060ce8ce68d7337cc6c085c5161a19843c28df911322ba42a68d8f0ff6214c35bc54316e22b0a35ac54307c51a0e2a686828d6716bc6c08af70b8a1a6a354cd7706261e321adc19d06b51a6e4488b0d18150cc642b89b315ee0cc2341c6830ff5124644789c509211a266b6862a8d0b10243a646838f96150a33bc6b90a1626cc30c46619be617842f887cb0a861fec32ec48b0cab22642f2842b1c09194e57486518f9637e42f8464f9bf21782326c75313bd18ae2d78d8115ee15ec30cc891161a18562a887850c1b0f8c70e85f48bfb22443c285511c3a1fec2fac7cb098d17ce3db8d990be517be6cb8b1a8bd72c7444a45e9963a383a2f2cab51129178655a8e0e8b8b361c6ce45af9b0a21e22bdcd851b3915c674a881c8aa3393c44e44c79c9e131a2a6ce511139152672887d28a873944263429b8b720a6a27ac00d144505562e0815489873b344ed43e587ca2752246ca8113b111ce67d89d086fb0df44ea446f88a21d9208ac3bb022911463fc89d684c70a24131444f911e30ca1ebc7110b6e0f5a226c66b1481112e6b2865d15e22314573874115b61ec454681c11a4d0d6e1ad8c24888f229448f893b1239105627d8858881f118477943fd859a349a0f3ce5303cd0f9638c86fc87af152c308860c87ab252c30f8b80872f276c1868e8a81831f24608871d0f7e030477c438b9d8e2fbc69e43879736189c5cc436987ee3bbc0e24367899e2e821aecc6f1d5a31b21accdef1c06082a198cb0d05e7394466b42d79492247215bc77b0421056633b89ce826f0304630410f95b6041e6b088c481672d347254037876e0564239845508a100ce01980b3006e16ec061ce8f0b9900ce01b80b300661bec74786fd0d3a1732040cd9f1ded00de01b807b93b61a7c22740738fe6173201bc0811af235944ec80b31c0a014c18685051c4a)) (q (ReplayFast.packedGroup 6 0x274c0a581330ae6118408e827f18e62f5211acde1019a273424d89d5139e0d9c1ea89d30a6a16dc1418461023a11fc11a81b1035a1a243ca82c7858e0eec4ce8c1c8f2b0b6c382826702a6255c38fc9170b111c164ea86d78cea11ca344c47f05ca11a41338cce846b378414180cd139a126c4ea89cf06ce0f544e9814b143a349c2ba8d6319062db43e48c430c5210cc4e08d1f0a42312c62c8c6117860d1c3ed867314d2210c27d819d023a10ac6f98e9117ea1a242f6822d046a134464d8cf31ada15cc4e981ff0b6e11fc56385a5044e259457286af0d6213a438f8a291c6e0b92344c9cd1bc2033424d8283139e19de1b383d513a604cc315814b143a00843ed811d17aa16942b9c4e31d2514965c589e509d23a1a022c04505de293a13fc021084e095c051827e87770a0c23f82db0776012c29283ea87ab27544d086a70cfe15ca1b3c28308c2047426783b708ca0d9c3218a530cee274c1ea81af03f618ac1cd839f135519de2678461023a246c491462b8032006c50e4535829a04521eac9d3026611fc26783b7035e13bc1ea81ff0a631694572449b819a116e2ba89d88343108c22d81a0884329e40e243d58ad210840e24169945624140a98170819b310c6f089cf0936276c2198c4b1906275414188b508c219cc7028d271be61f242b88629139a267406687db0cde1aac2d489d318b2294435886af0a42347c4128ea707aa07746108da306aa38944868d11169233b47358c61179a358c12f83991786381c6f78da113fe142c0b443d59bc2126c4ed8283116a275406686ab13a604744ce87db0d7e16a40d881fb08c2273c26b87c9188618a46f0849b13b60a0c45a89d5019a1aac52885711906347c4128ea713a604744ce87db0d7e16a40d881fb0a421abc3588c590ffa27344e785b708c219cc7028d271be608a41138161158238fc04381651a222f345f38e070346358c6f78531034f25d44e685b70b620f5466085d9100214d40d345318e3e35b44ff8bc318c2312c288c3370ff1135e0ec8ac104ae05841f48389121a311a219c7c90ff20e56360853117e90d567488458866f3a445fa41a78a3a12020d1c11d0706204444b890e82cb06c44e688710f2a2e720b0c25708660fa2066c49b13b626746418283116a118408e86731a4e1f2462185710c5227646b28e6f07061d4c2fe89d318b2294468f88251d4e13ec0b08d111026342c5e68e251bde069c3398d651a4e320c5b687c9188618a46f089cf093627344ea85b70bfa294468f81611a222f346f7828313b20e0c12d82bb05d60bb44098e25121e118468589d30ae2209475384fb0ea6137c08e83e91cde276c45a8a2d1c0a37cc1148227044606ec0b287050a8e2fd46bc81c51706134421a846f034628a44a880cd0ac5069e0ed81b11d2238f43e78bf50c561fe46b68c4b034e27fa0b0cde1093617f44e989d905060e0c3a984df08c204741888de1139e126c4e689d50b6e17f44e989db0aaa368c4ec828307061d4c23084df023a096c1f48c83116a28b45b68229044e088c6bc8433158206ec0ea8337010e05440b08bd11c4a19d45fa8611181225144a5433793b20a0c1c187531bc2273c24d89cd13aa16dc2fe89d3023a118426f825b07d2089c1118433158235e411489db0aaa368c6b28b6d0f92310c3148a510ae2320c68f88251d4e13ec2908c591cde267445a8a2d1c0a349c6f9854703aa071448c8cd51706021c0f0835b17a2312c30786110b1a31844a287511786215c7388a83068e2bdc296867700961f4c712431189ae14444ec84df023a135c14183830ea6118412d83e9004610b4403883706220e6c1cf835510560e5419b4511838a3a440a98948866f07ec28841bb93b20e0c4ed899d03620cdc0dd87cf1cc910ce1418023004210b4219883707360e7c4f245fd93aa1d944ed41a393a614845e189ff1ada36042e285af163e310c2fe86d71bfe34e42a981a28ca737cc2d78af71c0a1a246b689b31b021ed224dc6731a4e1f2462186291d222fd43fc8c8314d2210c4e08d1f128e274c2908c4b18b231845e18dfd1c0e37843f88e25050624444e78e051be6273433787b713fe3b1c42c8d7913662c7c24d865303fe080c0fe858707ee2dc4448854d07c6150c3e58e1d0f0a37fc4adcd811ada358c12d83830575194e24d8df30ce6349c3e48c430c523a445fa87f9190629a442189c11a3e251c4e98521189631646308bc31bfa381c488866f0f6e27fc76388591bc206bc2678d7913662c7c3f88e25050611840ce89cf1c0a2f6c0eb8229010e194c6bc8c8313a6148462187f9189631646308bc313fe19bc4e689d50b6e219c3eb85030cea33042858c09112228842a68c9b07c634e42a18d6f1a61194e6d186530647358c73a8322893737cc70289110cde19cc69387c9188618a47488bf50ff227046418d1f128e274c2908c4b18b231845e18dfd0f6e27fc7638de1035e04746bc89b3139a273c4ea894f1b462c343c28a691086381c42c8b1f0fe238940ce86750e92302428e8a21108a326c69c8d6f1b021c6c5748b710e7e151c24d494f8b6e219c63e878b0e911ede4ea8de1139e2f9c488866f0ce6349c3e48c430c523a445fa87f9190629a442189c11a3e251c4e98521189631646308bc31bfa381c0d787f11c4a27342db819d023a133c7028df310e2) (ReplayFast.packedGroup 6 0xbfc19881ff1582378401b89db1d22273402280b301da14042308955046a133c25d82ff028229644ea805f1826368c3378d790a0a38946218b6d17ea1fe462587c90c5227043a18571104a274c641852118b231845e1883f1c0a11940ce811d1be6008c12b80a3150e34ec21687bf09a2326c68d8d351aae215c57b869b06b2358c03e8f008663075c0278ae485ff11844aa89d318d20474267822f051200d40b6819b05fe1194230811d099e095c0518a871a761efc77842ff958214c448c4235808a378401b89cf13b63a44076814994b2140402f89d5093e113c66c85991e2d03b66218b6d1d222fd43fc8c4b0f9218a44e080b30e8615c44128de1139a011401b89db139e27544e98c830a4231646308bc3107e050470285b7190e11840ce811d099e37cc6bc80ed061a0c6c18c81551bc627646b18a471b4613440e4866f09f6255464d82351a3612ec2358cc71c4a0cc434183d3177903b64e989db0eb225044ea8461023a133c25c8b0b09da3b5c02f81a502a6274c0a089db099e12e4227859309fe25043ac8b0b1dae107409a81070e0e070444785b708c204744aa81c517aa2b1c2f6896501da0524661867f081108d644789d31352128c278844f19b2210427f859904ae149c56081c1131e1b2a0d2c257073502ce4e68045006e02cc4e7405f88ca321c23082c3028a017c17f40b393b6275438885b7111e16741eb81a5165e19fc30986ed07fe141405988bb078a0edc63d8235150a1032059c9db13aa16dc44785e3099e12ec73789a913b2197c33e80b287ff223c37689db07fe16744478b2f0c261c4433f81a507ae16dc4ed84cf096a12e472288bb077a0f144d48235081b10342ce888f1db60704342440d93b20b0c45c814487ff0c6c36242ff948e33a20a2c46113b20b0c12d8da482832af44e9410f838615b43a54037808a27344e781410fb60b544e9882b139a273c0a089d5006e03364608748806f03342158df3008a27344e781411bc23a443f18da316da1f246218571028a34446418d930c5210cc4e08d1f1d8a15d46b184fb0cde35e442b8af705aa274c2908c4b18b231845e1820b13662c342f28d19033a2fd44ea8a2d1706134464d88b30ffe35b46c08ae91bf217a40878133111e0ed401b82ff08921ff474384e3080226f2087ce250cea043c46f42d593aa1ab416a85cc85ff11841da845914d908b630c8ec88283116c066c9cf028a34440228de10f92310c2b88629139a08b417f89d318b229442908db9116a1f8c6d1819d13aa35e4447899d0fb607043c789c707762fd43fc8c4b0e86318476281411c4a320c33a8bc3181234645108d351aae326c45987ff0cb20ffc6f98045139a273c11687e31b4635e433781451a221f2462185710c520bfc5288db91bc2274c4ea899d0fb6223c45a81c1138e0eec5fa87f918961d0c762852118b231840a08c831786346469a8d5710ae2bdc702819d0b6e19d46048a21193622cc3ff865913662c343c288991c4a152c308894105fa04d441587591c862e0c30280cd094a39bc6b143ff8766358c3294141939e08b46f082ff13a627544ce87db008a025644788b50382271c1dd854b139a184424485990d7e1d642db811d1282054404a82290cfa17642b681410f850eee4e685b70dfe14e21d9ce6f101222ec3fe439b887234ea17fc9cf045a2bcc022422d9c0a27344e78a2d028a34440228de11be62db43e48c430ae218a44ec8d6509be096c1cd8e25116a250411689d318b229442908db91af2223c3ac899d05fa070440281351e0a0bfc0a3c941116a19b45448781028e124217fcbf5023a067423089d5020e1fe41f48b8309a22a3417f8c4b0872242458a846f10de1c543948dd91d8a30242f68d19041613ec66f85af136622cc3ff8b1f1ada36046ff87851132320c2258da31cc21fb422e8e830032396a116c045128227641c1825b139e0514116888f0eb2153c3c382830f8611845da439b828a0d5e1458812806f141401b86a0828b01146f089cd139e05144ea89bf0e9105163b88461023a276426f825b070615d473783e91176054c4a089d50cd624044478759133a201475a81c1028a1fdc03342d5911e1fcc32642c393b2096c35c427f8d621fd436142359d3e269c3ac8771128224740e08e13125614ac28f41a58b6e08d20a2c145034a10fc2a587c2846b1c4423b422d916a3bac5df8490820f04740ca8740819b35b46c08df31c0a1e146218b6d139a2ba438d8ddb0a162dc456d8387147a041a022cde1139a033402289db099e0edc4e781a193aa2af44e9811d08ca294c21184250342140448d866b10fa156c2d18ad5158e088c4d58a29164e0eca0d0c9db099e0edc08e8a5312c2321c23088951c8a1c8c18c831707fe291c02584f506ae0eea022c9cd1bc2033424d89cf06ce1f6c1ea89d3046a20ac1cf839b0c7e27544e7836707aa274c0a581330fb616dc230847f05aa17b4116804504ca0b0c0d0822d09aa136c4a88aeb0e19068613f80190332068401c83690c2e181c29281678cd6059a13fc9d302962b040e2811d03b216941138ae5135610345294045939e0d9c3ed847f0ae601144ea83d513a6052c230811d08fe09fc56081c503b2075474885a5044e01d457289ab09d219d40a98a5315d600944b142d593a60d9c4ea879505aa1b5a3cac47f008a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a46f98c8316da1f245c189cd139e28b41ad8cbd1a3e352c4ea830d164a0e7c1c1899b1bc2274c02c8397076e381433a866b181216b441f813707a6017a09bc03304b635e44e789d517be0c3459282830ce60e0c15d83fd0066368c4e689d50df6344455285ed0c1e083a02cc46105060c341c189d514ae02640f3805881d3320c5b687c900662e0c4e689cf145a0d6c65e8d1f1a96368c1c1830d1bc20a0c59289d517be35e409b8ea71a4e03a433989d30df60a644a18c090b5a37f412d84cd08c21d4c1cb83b71c0a19f4335867f122a032c67c80bf0a9610cc6b2894d0d060ffc4a2443394c22a4220ec8a5131a39dc3198bf685a32db43e489cd145a0d6c65e8d1f1bfa37bc05f8d6519f214f4065429999062db43e48033170627344e78a2d06b632f468f8d4b1b460e0c1868de105062c944ea8bdf1af204dc7538d2701d219cc4e98b4f0cd630242d680cb1bfa33e405f854b03ca344469c84db06b236041cb8b0d083a0edc43f8e050bc5079645289cd13aa1bec67187931a463a5c6904137859a22944a08e11021f096c15d40e99d66030634f84328067273413a89d50cfe0a0c33989d313aa276452b866f139a358c6418da316da1f244e78b83145a39dc1ad8527197a352c68f80c10a0213f45a789d1181216b441f80e90812070c5fb8d11041610540198d27139233d46ad8b0d0ee6043c6418b6d0f922e0c4e689cf145a0d6c65e8d1f1ac627540608b4f13a230242d689d91cee03a45fb8d11041619bc33989d30506149c28084fd0812070c0198d27139233d46ad8d4b107e10546d18b0d0ee635e43398d2713aa276452b8da3139a11cc342410f9be6193c6e540cb98b21a6c4e940338eae27444ea8e77139a16dc2c586fb1282223c6fa856d1e263b74230825f0cf6032c63a82eb05da0bc416887c30a5a00cc0cb84c08183273c4ec80c101d303a414c40c19af2320c5b687c9170627344e78a2d06b632f468f8d4b13aa276473b8bf71a223b140f28df31bc219cc62c89d314ae19bc6b18da31c722bdc06089d513b2273c73b8bf71a22070c2048df30a4e27342db8a2d17060a0c52b866f0b16358c6418da30df62db44a0856d021e3c4c48e825f08c621dc61886110c1e0d7428586751812186409b8bc3041626cc58685e50b261fec2a185c70d0a1e12060cd27179a37bc4d98b0d0d0e2ba46c08cf513922d3c60480c08d372fd40ce87ae8b5b316406089d283cb275433e89d91bc227544e78e771906070c6fa86751af2302430c86731ac62db43e48b83139a273c516835b197a347c2d68d111a4e2f346f7855d13aa276452b866f033a07946ba8b6d0f922e0c4e689cf145a0d6c65e8d1f1a963444762841513a6368c4d98b0d0ee6360457485eb0b261fec2a185c71a8a1a1655e8e048c9b1dcc2f143f9845e114c1fc8b068bc7193434245859a8a22642c283e3098e171c56b85e28d1b2d2c09246859be6193a239c9d90cde358c2d684730c99195633785248a9338143c285488c9f193c32a85930d0a0f8a343cdf30d0d17ce46285f28ba738142e946878c9e19542c987fb0d0b150c2e385e3085638144e145f395b616cc2e345ed979a272405f854f0bda2bdc6b288910cde17ca2f6ccf50ba20d642f644d59aca33d21bec8ad09aa0df44f3413786b604da2e9c5a30bc615cc3fd85970aba38622e8cd790a95123e4e789d50b9227542db848f134606c40e487d50ba6174433e86a917b917b657b88910bd91a0e2cc8def13662c343b98cf919ea360457486079a8a22642c986070ff519b6586839b0c99199e1af866705bd194e33f867d053518164e88c090c0919366a288990b260f8c303c5430aba171a302c19d113d15262a485c70d6917ce4d985ed8b262c343fd87850b8e150a286c50d1bf61eea2f1ce1f0e05152670e85488b8f387438145a39bf638222cccd1b1a69165e7128cfc8b2738942a645859c4a15422b9ce250f99153e70385ae8a9735742d7453b89f616ba29cce0710ad14c670388588a4b357442c451f9a8e34f226dcd471add0b061608d6e85330a644ea410f8a4e043a131c25504c5109626d8424881b269c20644ff84fe276a27ac6eb13a113c67648c9889d319f44ea44db86b61a3226ac96f132625b2251c7a30f3a175a24dc25b08c233b468a449593b226343f08c6488ef1f6c4568979156111ce6888cf688d735e42f944519bea1d22227c28d1ce90d6e1ad8720841b17b45aa820c889719044d388fd1282229447a442393a23024211444993a211cc025830b127110fe5aa8956886725ec33e85c6885b2db44e689cf170628b458a422d981208b44e84425833a3bd2211c19d17c508d6093823482c72b140b181da87cf1fcc1f3441d95d239341cd43e587ca2732206c6950db6190434343ff8a7627321f2c5850e8d0f4e74789cf053339dc2e641e78cfe19f423a89cd0d3e1bec2db84950b9a2f1c4e68495053213344bb830d06fa0f9406d8a931242097c4b886e313ce27c46a88e5511021ea43cc81e68737232c74243599b6e171211ac1171ccd03b60eb83291c4e0c92040c8a51282165a022cbf508a2310c040879a806f27346f0803713b6118464389cf13aa16dc02280b3836206bc0da8eaf13a6291c01a88a90fa901166f08153006e276c6f08e9101da140405989d308c2133c4aa82350976) (q (ReplayFast.packedGroup 6 0x386c0d48d6504163b0c4ea89cd139e28b45c18571104a3b146d18303128200cc4e9822d09a60c346218c5916da2fd43fc89990a4210b46ec8d110f9218a45288e1b035235941058ec313aa27344e785b7145a2e0c2b888251d8a0e0c6d18037114a002c3ac8c83169e2f946b08b4b0d1a0e6c2e88359161a1dcc6bc88c5080a2b6c6c68d8f10a22124141867d0cfe11d42488781154227ac48e844708c22a5c15a892513e2261c2ee430399062f945a5868d0ba20d645868773059a0e6c18144058066274c0d7822d09a63b8c6f08037114a083c12d8461023a12a41fa839f1d690b260198c4318b22fd43fc899913a614842168dd90f9218a45288e1b04162f9434683591d8615c44128ec51696174458687730736231416441a98066274c688852116da1f24621862914a231645fa87f91332386c2168dd91d8627544e689cf145a2e0c2b888251d8a368c33781a91af2320c5f28b4b0a3e19544d98b0d0ee60b345748d8109b60c0e33a8d60835300cc4e689cf13aa08b41c18037173e1d24377851d1006202c238803d03510b46771825b08c204745f882bd07ea07ec0e28435145108b611689d513b2273c70089d50cd6358c1168033006e275466986731a4e274c62c8de113b227344e78303033a320c621830b193633e467a852116da1f243148a51170628b41ad89991c360d1c2b888251d4e37f432a86751812368c5fa8c551196171458687730cfe3a3c3378dbb05a108b64ec822d13aa0f4c3398d630066274c29087c9188618a45288c590a22266470d8d111a4e2f346f78d790cde26cc2b88db91d8a14ec6418bc3139233d46c08dff0ee6101416685ef118a34e45f2867508460f82202c033006e0ff64bc8a950d620ada1f2cb0d0c990f4e60989cc873f19ac1cbc15312a90c2e5b689cd09a20e7c30c422d9a2227541168d6313b219bc64187c90066310c3148a510ae236e462c89d30a420c2c7628da30cd62fd43fc89991786082c20a8d7913662c343b982cd15d236041cb868c873f2fd43318c08872f320c4e9852118b2310c5f2867508450c2e6418d1e8607310c5b689cd139e28b45c1835b133226b2178cd810ee60b4657482cc845b275468889cd006600dc4ec866f13a6368c5b687c9188618a452885711b72358c6f0852118b215744e78b83145a0d6c4cc8e1b1d8a19cc1688d27179a35e46f7853913662c343b98675181208b46ec89c919ea360457485eb033a320c5f28cc9118a2b6c2d985c70ae60f8c2cb8e190a1a0f82168c033006e11444e642cd8bc61a12164c033006e15742f58de1033a27344e78a2d1706274c2908c5918862db456d85b30b8e15cc1f185971c32168c2868e05029616aa14ccd111ac20f82107c55d0bd616cc35085d282c700cc07dcac10706161470280fb0616113c2c440fb823a06a407d816280ab31542f9403393aa00cc02a89cd0b7a19f433f85cd0eae273c0f3cabb110e277202ac0550066275438e89d30cea2744634867f0cfa0a0c0f3825b099a0c341c18753041e06c434e8a9b0a4e073c3ab820d064a3c2c4e7827588c2096c4e686fb0b82021c43b838315761c74308829b089e032c0df81e1023238ec02785331a762fcc0f989a90a31083e33a82830706096c38e867d0cfe19ec4e686fb087e2a3c065829b139d08364e686fb0b161dd418281a883cf27344ec88670b82079c4ec867d0cfe1e2c31e41e798fa273a0d4c25b08c206a20dbc9d904b606dc15d40cb88c2273437d805906060ad202ac9d50066032c02a41b7891a0fda0d4cbf9121d032e4e789d308c2275401989cd0cea2294329871d0b821bec33e867f0506032c074c69d15360adc3bd8737092a016451f8aa481970a0c33d84610e3a273437d843f018306a454782b700b33a240de4055939a16f433e878d139e172420685cd0b1a1fac455403393aa01ec4e68275139a27545aa80331bc2016428089d5061a273c06080551d6619f43358e7b00bd01564ea8033061a016406080e91be6320c5b687c9170627344e78a2d06b632f468f8d4b169e30246f085ad107e0a0c1c187530ce6274c634846104b6368c37d8d11089e2a9415e890f1d8606dc308803d1c0a25142d8866b01960c341c182cd0592079c02a40cb819634e45a584db017e14941ac8af7161a22446f981b70a9103a652b84a9013103066418b6d0f922e0c4e689cf145a0d6c65e8d1f1a9627545a78c091bc216b441f828300660e0c3a98673099a096c4e9830d1b461bec06080e919a6249c1f28eb307fe349c4a289591bfa0b4420e85311aca19ac0658cf919ea0d64586887f041e38142f18dca81d327544e686fb0182320c5b687c91706273c516835b197a347c6a58b4f181237842d6883f050600cc1c187530ce6118412d89d3061a368c6888aa5057a243c761860f0c220bc401e8945041a00cc12d82830706118415e844f1bc2274c63489d5061a0b3416480e900a9083669389c9017e1494335867b019634e426d8359161a21fc106867f0cfa2564452898d01121424219880f0c6a244c470420d9aca06f43368a8f1c0a083422f420f861a273437d845f041a112202aca9907f2015478341e78cfe19f412d84090112203c71785cd039633820dbc25b061a117c1db8bb7036e101449c413785de00e46a940e98cfe19f473b8eba818319fc06040598066) (ReplayFast.packedGroup 6 0xe8c2ea815911ba184c4ac87510eae238c2c6867d0386047c48e8447124a29244c181ea808b08b40198c4316da27344e78a2d17062fd423784d10f9218a41ad89c113aa377c0ce81d30ae2209475380d91c0a002c32f81630cde35e46938da30ce616744d380370aba28743158a3d190601146fe85390cea30243028cf900aa358c2698281061a0e0c041829911ca348412d844f0d66047415d8d0715a5015e4ec84d3061a275438885b71bbe11fc02b863f14aa180430b813708420a6404188e715660cfc419405781b2381423f89d907060c34140803309a608b423289cf001616744d38a1d1532364414c808300d6019419d80570a0204d43238d070666291c025818c8533020c26987691dc6075c10f86cc80ab0d1c4d98b0d0ee633d46c08ae90bd6164c16683e318ae01542a1422d939e002c2ce89a7006600dc45289cd1282112c3ac888f1066275438885b717ce0a445978c391d3e1ecc309884b05ad036674880d9036f27544ed800b0ec903661168b6d139a273c5168b830066310c5fa846f09a21f24314835b138215c41c1830d0606349c33980d913aa377c0ce81d3104a3a9c641804501da37f46bc81b7060619cc0198c4316da27344e78a2d17062fd423784d10f9218a41ad89c101b227546ef819d03a6349c64180451bfa03b405f8d7904c615c44128ea70ba2002c337893f1b462c343b985e315d2360416086750c0a0a620dbcd6519ea36041cf8da30ca606da1cfc0bf04c6174458687730bc62ba41bec87d0bbd0366181822d061a00cc26989cf0016167401b88a5139a275438885b717ce3afc3538e9f169e274419c84ad0a8201ac33f867d0e02340423a837d12760e7c31f80d8873f287474c8e688673273c01989cd00161c442ce85b71d3e1a9c01b8be70a8219fc33e870108ea0df422380d90c7e21746c840d98016273c388859d134e2734596849701b21732181c22d006627344e7800b0b3a269c01b844b0eb2223c17889d507ae0c341c188330a663c2a178c00b15e6273a116c9cd139e2764005822d1af22bcc693893f13b219cc4e689cf0cde358c5b68a2d170600cc6218bf508de1f24314835b138215c46d18b4f0f3634943998825107e0d1c71c89b3161a1dcc2f18ae91b0233d467c8c830c090a6669c8934845b27640b1c00b006600dc077c47713a903b64e68b6d17ea13440198b83139e28b40228cf90cea1812005c1630066310c62c8b6d170627344e78a2d06b626644e98521001608b44ed830b09e237643e4862914a2386c01b88a50aaa2ae46888d65041603bc72b866b1a4e321433989c917ca34e407640ef93aa37840ce8bf50066310c62c8b6d170627344e78a2d06b626644e98521001608b44ed830b09e237642aa8d110f9218a45288e1b006e2ae46b2820b02c622947508baf0cea1e3460481a901de349c67c8d390ce603b20b1ce910066274c2908b6d0f92310c3148a5118b22e0c4e689cf145a0d6c4cc8e1b0ae22094005822d13b60c2c2788dd9107e378401b8bf5033a058c4ea8555157219d46888d6518123b0c10580ef16961a342e883590ee5058e6f0819d17ea00cc6218c5916da2e0c4e689cf145a0d6c4cc89d30a42002c11689db061613c46ec8037114a27542aa8ab91d4219d45d78d111aca30243c680ef035234e43468d27119619cc0b18c8308d508b614c89cd001600cc01b89cf13aa194c4e9822d05923782076cd7901d90b2623282830706134c0d78ee304b6047415d81fb07ee3b4c11a83db09750a66019822d13a637844e6800b139e275432985b9110e0a643f68383133a1194141830d09a606bc12d8937036e0b0c634811d0576049c0fe83f903f63b4c7438e2085331fb40198037139a2e7c43386af0e99098e4d983590cde1352076c2c106b23604736400b9d2200cc4ea803700162294076820f93b626741f384ff0b9903b6141822d07061d4c019803713a608b45b687c9188618a452885710a4231645fa87f91332386c4128de113aa002c6698ea70ce6349c6418bc31bfa10b45f28cf9017e03b45c189cd139e28b40ce8675181231541608da306b22c342db81af09a6083c0f0856f03fa045c11481d5010e128c5e886110c1e251428485311aca1dcc1cd82cc841f368c58686730bbe14c46bc82f081db00cc4e989d5006e002c4e689cf0b6e08b418684d3035e0e0c33f83e71b7612040768283045a0e0c3a940ed81da021c4c285cc8353276c452899d09fe250433e891d0cfe173423a84c311aa2a820b1c28313a608b41c1825b08c22fc468581628017378401989d313aa002c6218c5916da2fd43fc89990a4210b46ec8d110f9218a45288e1b035235941058ec3139a273c5168b830ae22094762819d1b4619d46048cdf16961a342e88359161a1dcc107839b19060a62107cde113a6275411683830b0a096c26f844f05861184702839f029614d44b182630dc20712005c03313a606bc11684d31dc611941868c4318b22db45fa87f9133214842168dd91a221f243148a511c3606a46b2820b1d8627344e78a2d170615c44128ec51bc206744ea83831b4600dc0058d270ce60a0c64189c917ca174467a8d3906b20e6c5868773059a35e433a8c0905921ec46c68d8f041e0ce428084a905a1002e01989d3188631645b68bf50ff22664290842d1bb234443e4862914a2))) (q (q (ReplayFast.packedGroup 6 0x259c4ed40b1870202c45d18b9b173204340588ba304562e645cd8ba50c2e2e145c48b7305ae1af2086c9cd01e902c61218245170a0434137824301620b5c5ba8b5b0686062c138831f04ee01441838aed13fa2bba137c243139a2dbc5b980b105ad04365b68b73021a0b5a058cb5701622d62136c9d515161bda124c0bb017206fa028c051160109161788b8c84870bc45c7418b83162cf211fccad021232aa11dc1090e1e274423f804d053904c6098812f13a61c3c4e8423786ea29341b741eb85060e84136413b84b613341f5410993aa08ec38b89d081a307ac4ed40bd93a6190436d86ce814f08fc31c8237048a0a445e5824904f604ec0538109048609cc5d58b99175a2d5c13c80bd16622d140688b5717322ce406740d196a62d045a88b6716f603445c8413b84de2d8409d863a84f704ec115827b16f62e4c0538bac847f3014601823f0c620a461c7830305e22e4c148827b16f90c0e5d482f1171a2e145d38b9b143e2e62178c29116f22ddc13c82d7847a2d72148c23d04de2d8a11ec3490522186c190831d00a208f2148c18b167d014657e805115fd09f66e383a71b9109ee1378b6706a6062c2f3426f86960d045a0818b9672024c59d418797322e6c3138621038d01564e8818700aa062a0f7c13501261b240f740718396169403a807084db0fdc0e2804308d109ae0d6807083eb07bc0fa80570abd0976311862513cd090647e88f911ee23ec0e3861d0c3e279a116c4cf096d07e63aa800311dd07c623c82de83d712f451c84b283a729641bb41b7916a26744744093812616844e9416993a6049c0fc416390f622144f3415793a613bc0a1c09103dd04fe04889a113a504ee0538baa8273072c2c187e50af1034e4a189d1009903460688b84814f029c5ca8b85021a029c1218273172a034c5a18b5316ca029c1398109172a034c5cb8b7b16fa2db45b78b6116a209ec5a0410d96ae286c5ac40d3970a2ce45088b3a814f09f40f882730486042412e826b16d22dac5ab8b5916a62d0c5a28b3916662c84589810d16062bf406940038e56000a004c5070011029627b8008812f13cc004400584de0012040c26d00090006120800080df04fc00240578276001202ac1390009012e0528004806f025c002401d80de0002003c005003a001a00bc001002e000a007c001001e000a005c00b036e0202005c9d5028637844ea866b006e0154005808113aa0a440258057023d020602a89d90016021401b404b806e002c040807f014d00de4e981628017002c0ae89d50cd6002c01b8169045a27540e981b705862d3c4e8816313a60a6400581eb088600dc0db89d907060a2c26f825b08aa2d3c4e88163004b274c0258025006a055c0ca840f06c600fa14cce31039e17320f5cb4f006e06dc4ec800b050a27544e8838302d208b40e9847902a20b0c5d981c91cfa07ac057c4e90385015e02b80ae8523015c0ac422d80ae10f20f5c05701d9074e02b84fe836f015c55c416980ae03620b1c5fd00af275476a8056815f02bc03c814300630f041df866b0061056621e8b0515f61afa03fc07f023d050e5a789d10016113208fc11d044a28dc54e40a782a2029a02bc05700150156022805481db0f9c4ed40d9914e276a057cab9006d029e01b8033844a00ca042c11d0109015e28280568103019402a403780aa00da032c44d13a9015e6f0800b016901564ea86750016014e029850513a202d2029c9d500f501164ea8ed48067115c08e80a71379002e14181b7008a00cc4ea8e910cea045c00f802313a2246400589cf0e2227342e0867f0cf605c44b286f10d4500ce02b89d5061a320c01984d30ce6368c02288231ce6008c00d80370aba2db43e48c430c5227344e78b83145a16dc1ad89c114d2347c6f080d91af20c2c748806517ea20fc0408d271bfa03b405f854b04c62c343b98675181218140578b6d139a002c02b89d5139e3a446418a2d17ea00cc5c180450b6e1c4433a8c091af21f24621862906b6270468f8e73061601946f080811a4e37f433980ed017e29a441f854b01b2368c411801f03c200dc2ae849b023e359402a8d8d1b1e21340a18053026f054c27a40af9c0a178c12d80af139a3a445fa80d9145a19bc08f8136815f359467a80550736251469c8c5507fe315c11480ae826f349c3398033104639cc01b8c4316da344469c82c106b20f9457488cf0592315a08fc9cd0016197c7478e228103002c4e78711139a16dc01980370522020423f867b1d0103664e685b70046007c0058117123205a202bc9d50cd6002c02289d9139e27546bc866f1bc200cc01b8ebf05e2349c5b687c9188618a44e68a2d17060d6c4e08d630ce6208c739855d17ea13442378c83084a074c5348675107e302471c805680cb3c3c6774045808a3a4202bc7c9188618a41ad89c11a3e368c02a889f19f101160db80d91c0a015c4ec82810066134c4e689cf008a16e4005859d045a0c341c18065045a015c4ec89cf008a002c2ce89a701b2381401987ed1062239c4ea867506720a644e8835f1439019624789d506be0db43888ddf08fe2874333806b00ce0a8c683867b1611015e4e78045139a24fc0054045939e002c2ce89a701b2381401989cd045a015c4e7800b0b3a269c06c8e05006600dc45289cd13aa1c442db8be70cbe3a7c022863f14aa) (ReplayFast.packedGroup 6 0x71222fc81708be247224acc9104ed12462308c4085f70bec5c5448f845229ba242c37f07122c9c575822302e111ce5f581be88e3047426783e886bf0d7c4ed43918436078c1c8446f991a09c2235c523189a3182233c0750db1040e08189e4845b22ec45a822c805f06640178724856b0d4415a4361845e0d8222fc463183d0a261e2822f0512107213dc27b1bf5114e6f0847888a322944bc8aac847f08fc666440d9ac61032227c2d90cde09ea225c08f03890ffe4ea8a9b07fd11261548724888f0e644338372822306cc088443f8e7a159210dcc6d043631ba219c08f0b4d044608886de885b04742134425884a070a213c4e312f20faa016cbc517a600b21cecbed073909ae3ef8bd3178a298c135423f97a62f1411f430797a62f14183434397a62f141a142d98fbe2f145e98a6305b10db65e98bc506d9003e5e9800e84572f4c1154309978a2f4c1844363978a0d8a053cbc5014e30fa185c7df178a2f4c531830a827b162c37d8c23027a175a212c5270c8a23a2211c9a7114a28ea1b8c37114320de2210c08f01c10f464d383d0801b00d405d800c883b00d402343f384920dba028cbc517a6310c1a188a300a2303a1afc8b50d55090e5e28c3d06bd087e4ed88b50485086e10f821b03890fbe1f98a2707dd0f7e6cb83de881f22c4181440d918a09ea19fc3bd099e26f206ac919023205b2067cbd301aa033c5c28b99001d08ee3fb87ed0fb608ec1bb41e983d2279207acbd3067e03d2202c087086108561fb821514510cfe19f822b145a2e121ffc9d50df609b21f2c27117810f7e1d38df884e3298c138430394c60c0a13bca6304ed0ce6531833884f3298c13c423f94c608fa172c8b512822472023c0bb008e1b5204bc0c9012e0fc20ecc8e9154e23aa0c7c1fd03b104ae4e981fd0256063a170c2e514060b821e4c47f009a0b6a058c3c916fe02c461443dd809a0e8416d43db9b360f2c55a43d797ea0f3459b409b83b22b1c04d83f687a3191c4a188e8865b034c14e424593b20914506832c85af0b5c44643cf85ae2222138c2710eb90a461488c28879302c4615427d8ec209f453242c59b620b120fcc0150791000e001875503f22a1447943cd86561f02189c697062504364d0810c879736bc16243c9863a21d21e3c8fb0ea223b21d7c98b0d8d0c4e2c1831286f70e841bd40e581ca2804073433b86762222016c00f005a2b7a1d6cd97074f29946d5827c8747008400c89d31582023c4bf439f97362e6407c427b91b209ea1cecdfb14150e6e3bd89d483372794236819b08890e4e4ea86fd04da042438889d1009a038211dc38313b103d64e68b6f01e904c6098823a857f093c15f4391847a1ba40e3434b908e119a0f9c34b13a9063e4e981f7141e07ca0c6c9d1031a28040c742f785ee2792002c00503890e3e119829c870309b437e81090321062e270818b0212111201bc0e3006e037a1a4c99f0d8501a621389e080c701a403181d081eb0cfc07a418b93aa17041364121824230244e88bf5033a062c53b433b8e4e0cea13dc5c30e4e09ea13ec72704f90cae090832a860726d41814051824201441a48c8e8523048414843758242062a058c121016109ae02889b5024209ac6be423f80a204844da823e860f0484028830686870484028834285b301444da812105b10db6028812106923222016c12100a200b2007c12100a2003a19fc12100a20cfa115c12100a208aa184c12100a20c246314363814e206a1afc0a710310c2e09089b500a20c2a162c72705890b5e3938db505ad0cce0e2856904ae0fb2112c7e70fd2070a063c225018d0bc623c84850ef2205a053c1210666281c14880a680a30bc401e805081eb2e6c07a8b9886830d7c4e9423d98da1b9c637422b847a08ac1a04361899e12fa139c9d30db609ca134c269048d0d7e36e859504dd0d6e09a88e886a7218c435849c84e71904139434b8cd219940e143218222053436f410b837e1624085431f82121bf218ec3cd079606fa13dcde91b7a09ea185c26b1b0508fe11f8d2a86070c0c2fd430786123172016c02d186d0b6613583211afd09ae135831f1ad509ae135831d1ab109ae135830b1a8509ae11f83071a5908fe16c826b0e9e08fc66e42d985b2345a135c34b04d622821a5c7a506931e841a1c79706131e44347802d8b6a003e1d7833f06110036007800d03920124229802c847b08f440a4341847a0d8219fc23d07210cee6d982d684f3325413c4339992e09e2053c0a7185d0cce0538c2c847b203411e8b5e816302c460b429181623052053c0b1014e30620c5c18b17f902c6199862d07920eb4058829117910cce0c58c008657062c5ff42d79b8a0b5a162cdc3058909f66e084f904fa373a190cd67063f355418ecd3f061734a4183cd1305b308fc16c4279995209e213bcca704ed09c665182708607327c135423f8f5a0f3c2ff8c9d047e32ba028caef00a10bc6576805085af1dac13e8dd2858b1d9c13e8dd084f71d8c13e8dcc84f30b143a2823f196d09de1ef8731047e32d2138c3dd0e5a08fc659426b87a2180c11f8cb083170e4c1e380b1073901461a1818b04e20c7c13b830700a107d60fa89d284bb072c048826a848323dc47c825d048104e62e5869d027109ce36989d284df1b444e9424586562762063c0c71399090e4b489da821b)) (q (ReplayFast.packedGroup 6 0x2b7409c8197016e17041d0827b0cde349c3398d1117ea0dd4058824318a62d3c0908c3b18a220745b680f51a12313432d83391052210c09c8c430f8a132c6498277162e34cc6a48c49109e27540cb80b7139a170414183a11a06358c6b888591b46378423684831c0a38942ae820713aa11444d3866f1a4e19cc6888bf506ea02c41218c53169e048461d8c51103a2db407a8d09189a196c19c8829108604e462187c50996324c13b8b171a663524624884f032e02dc4e685c1050616dc1d08d0303a62e142dd8de108da120c5028c09033a2b74712867b0b9a1bd437989e90eae060c0c288f30c8223ec47f818700a229641bb811d099e234424884db090a145c2b2849f094e0d2c0438201044209ac36c420793a6316410387c71af2228c6c282711b36272c1e58c5b05ae35b44488d811b2e0e9c58e8e0d1c3a1f2c245848713f613743e88e510dea2e7a13dccd901ae118408e84cf073a129c1378ced004f0fa452c8027087210ec038c071038909be4d3815b11e619143ab8a5a84d7024c137419782723784236848313aa2b740cb854483db0a0c1d0839c832f19bc69386731a222fd41ba80b10486314c5a781211876314440e8b6d01ea3424626865b067220a4421813918861f142658c9304ee2c5c6998d491892213c6f0846d09060c4c4e9820718b21f1c45182711396316c6b988590aba0a0c4e68c09033a27547028add1c4a19ec33f826b0cfe19f433d89d3035e11b42418a0515ba1e2c3c68dbb039608cc00684db02b604d40c8819708c2133c14481ed15f2124406484ba84d7368c6d68d9b07960b5c448826b0aba38143378d270ce634445fa83750162090c62981211876314440e8b6d01ea3424626865b067220a44218c430f8a132c6498277162e34cc6a48c49109e11b424189d3040e31643e388a304e2272c62d8d7310b236b46cd8da307960b5c4488c8311620c0c69c8d6f04f6274c50282330d26273447e88fb0b1a274c0d7846d09060a0c23081ed02ea00f408e85d9188a08a457c820117b509ee6bc8d811b2e0e9c58e8e0d1bda38743ab87cb11e628244ce8e5084d72e140048c830eae35e445883031a7235bc6c08d97074e2c747068e1d0f96122c50484871ca227ec4ce84dd11e61a0447e88fb0f12061c70c826b04f63822189cadd13aa37845a78c09090611b45b680f51a1204e40908c3b189a310c3e284cb0ce6349c6888bf506ea02c46298c510cb6324c13b8b171a6635246248243103a0ce44148843109e0c4a1cec3c5078609241b78319062e053c144405180a209c44e58c5b1ae6216423084f11ac6141a189c4511ca2273465c89a718860a0c5b686731a4e0674688866f17ea389433d877b0b9a368c0e7875703060614479864111f623fc0c3839d134e273465c85cd0eae23cc47f88fb0c82073c33d82830e221634449800d062606c437785d9007a118415c8725023a133c24882e9078a0a2448c8249062e01c2189c59d0e2223dc4d386fd15a21c04680864906250e765c283a1001a01441a18c8304e211844e581ed18b6240c6b98dad116221646cd830311a212441e58d39078a0a2416b8d6f04920c5c68181d31ac6159446580871b2e09741d38c57163a113c1ce4313910220f209cc1391b4627546658e51139a162c1418d270ce634445fa83750162090c6298b4f024230ec628881d16da03d46848c4d0cb60ce441488431bc22814604819d0cde2b74712867b0cfa0ebc05b85b714b627a464181cf030632441d082771a062c5c6b18d3309f635246248d7110b2074c2b286e5131a21046f9833b0626274c11980df01220a2423943af939a275437d867f0cfa19ec09c8de115ba023448989d50cfe19f433d89cd0df6162c1418b4f1bc211b42418a0515ba14544e981af023a08cc349846103da31140ba8af917c2139c1d183f686272e144d38671030a19040c3830918ee323413889cb18b635b46c38d9b07962ad462f8df909f10bee43983ae856703e42104139939a275437d858b1bc228145a7885f10b61e2c21882830cf6173455181390626024c4e983a104661a4c06f80e106a203e4261417593a608cc67682b90e4a0ba41fb8175158210ca004cd270ce634445fa83750162090c62981211876314440e8b6d01ea3424626865b067220a442187c50996324c13b8b171a663524624884f139a37842368483140a2754702866f1c4a19ec2e681cb1972274c62c82330d2614840d787c7114609c44e58c5b1ae621646bc8d851b360f2c16b8009163a0e9c6cb8d811ade34e418188d68013383444d8ded19c2118401a8ced125e0acc15c872500120fdc17d8175086511264168508888f0a9c22441d3871a074c2234509905e23ca17dc2fb1581141e7288da31b5a35b46cd83cb05ae19e427cc3a71b7d13c614184f088e31cd43724163910a21ec38086f9093a058c483847089ef00dc1fb44f3939a2b2c2eb85370a4d0dae267822f09690ad61b582b489e30c341c18be889d30fdc0e2826105c513866b98d851b360f2c6b682d71b0223346cb8df3074e362226dc9db19c223fc117849089ab048461d44d190da1a62261c3f7057513065cd80ff173112de14b84b71371040e2e08d1c82032e640808102897f2b8c0e144bd9a820c0a25bc22f17d512ce11980de894700d415c449b9c1a0b1455a449783c2) (ReplayFast.packedGroup 6 0xa420c9c09d00ee064a143c317050d04fe09f85da8403360410087ca81ef274c11981af0746023c27380e101ee2792064c2e905de0322162c2390a25099613282e905cd085e0a88919032507b66368c6f0b9e086c10b82f505ed032606481ec856b1d6c3ac83dc81ff0acc07f4291933a16a2146c1ab17ad04364ed86a70219050e1198142843b09241bb4205840a28a210cc077013a0632064c21d04320712052c0c9014a124a144c9d309de04cc2ed428787420fca13dc8bd0ed9040e63b810284f308ac07a8b85198a2dba014c9d3134e00a213bc20713aa1f643ee85cc81ff03fc0e240e382ee038a10fc9db0d4e267c10f41b983720c1c338840e84e30a1c251426f8eb60d6a080c101173509ae6cb82c4847b08f40c3425d9b320b12121c24906f5081e2298206836b092400681b484430a0c1bd421584561ef2108c30d07060dc2103c003134908066cb849b1c3907e67068d8707b506e662180518686103c607805082af274c00481bf0372055a0fac4e5098a12ea0f6c215042628a20e9c08f03e9055e4e9823302ad06d61d08197862e08da0c2c86703a5060e19c875e82eb09e43af416b867220a20b1c2791051053e1488c52816302c46294103992609da046c10313a9004600881f8808f1c2417d402b99aa34ea001c11d00062d1a014c6450bed000e00189d5139a1aec00189d500523344015872f19b62754001802919a21e7c015c57d00562b744ea800300521dc448e8463011a26744b6859f008e10b2046c00315ba00a44ea802b13b61dc448e846319a6307c023ccd1139a17346508046805715f44ea80030052334c4e686fb023a08a456e814f0ee22474231808d133a15dc2cf83e9035e2b1c015408d939a275437d80030052334c4ed84cf0452047456e814f035e2b1c3b8891d08c60fa4015cadd0ee22474231811d045233443ac86750b9a19ec4e88ae302de00ac0bb8cd50119053e66889cd13a632e42e64047939a072c5718093008d04f64ed81af1bc60daa090c4cf0969011e1d083c3078a08bc124804901be0c7a014c00313aa381456e8de1140a31c40238bf506ea02c41218c5316da03d41eb8c3b18a220740a78c431896196c19c87791b461df43bb828f1a4e2734438866f1c4a19d4684867b0b9a1f1465c84cb13a6316464985210f8e09dc45188d70ebe09c41818b191a36284c6998bb118b620e46248d73109e21646d68d9b07960b5c01486b10dde39442ac867315b222fc4618d6f1b6e058a023ccdb024219d433f867b0cfa27346d4845f039616041e2822f137200a4377853f008d04864e688710df6162c04486990a7e14dc09e88bb116e149c2798a9b0396265c55189d301260c7c5dd83a11372038406f80ff017609240908de3027104f637d867d0cea1ce46d4867b1536072c65c89971546274c04984b70279058e6cb83a71b2900a6267811d139a32e44e981af0b02072c5718ca101260e8411980df0d26038405d8de3045e24c456a81bf048e09840e28919005203fc247816a829f273443886fb0b161a6429f877d0eee2a6c37d828f0cea19ec2e681cb1972265c55189d3012604f618f83a1008e1a4c07082b31bc608bc07f8bbb038a06fc09cc261048d000e001857c824319d433d85cd0d263284062c2b30389000e062800314e9009e6f18009851a053a001c02713aa1bd401389d5139a16ec00480b70eb2378456e8003004e27544e685bb001203763c085cc8007247410884630cf61bcc2e68cd912aa2a8408e84cf078a0a241f481b50632022c0018233012233540ad826f11e604d406e4003839e274c4d38c7b04de1904001834108b901c603e825c804f009c53a4003800610e421d824900e103764d485da81af02e4045c08b08cd02360ad88f3135207ba028c36d0605009e4ea80090eb2378456e848308da0b4c16782bb0712182c21b89d500120b4c16782bb07060e343ac8add0ace209c004c5611bc228145fa83750162314c5a781211876314460489d515ba27345b680f51a1231341418051123a118c6768009011a02dc2e080271996394469386731a220dd40588243103a196c19c8829108602dc2e082830b6e0e846818d6309f616ec48e819d1c4a19ec2e6800d19061d5c3a58c9104ee2c5c6998d491892035c33780b70b820a0c2db83a11a06358c6b88859170a368c4d3867104de23a43208187061231dc64682711396316c6bc84e081af274c11980df01223382013c0d719b20474267826f03da129c013408d80123784236848313aa2b742a289d515ba014433f867b0cfa0024141891d08c62d3c4e68de1140a162c37d8c2308f60b2c06e8283139a1bec33f867b15ba269c56585cd0eae1d2c4748641027a219c04640dd93a604e406e874b011a0a0c4e686fb0b1611ec4338c7f0bae04f401e81e104660ad427b413d939a1bec2c5847b05d2175c09e803d038e077c06a83f6801301444e689d513760ec45a78de103062b744ea8051123a118c621891f13760a0c4e68a050cf619fc2e685811972274c0d7823300121a4c6d1817510ce00f443085d70dde058c2248ae2829f053c20e418395ba2754028891d1376118c1418b4f139a3784502858b0df6308c0c189d500a227344dd8acb0b99060e4e9847b059604e637d867b0cfe173454d8aa3063e1a4c15983f680a30a0c4e68de113aa)))) (q (q (ReplayFast.packedGroup 6 0xed4536840681e337e42294051847a03c4028438789820e1c4a244538bd217ac2294391830e00b2028cc43081e0e44028444f86760f2c22742b984560ae2227c785075a18da1efc01502d90c063c28e1d0f9621641d6833b0e3108266ad88cb07960f7a102c20904090186180806087bf0f7c22744519a6e2312225cdf30895113e6f98450888335b42278e151c2e10ec2d7833b1b0217141e587851132113c2a68e1707c6242c2a18a8d0881117e1198199008219ec0c8445d91760edc518442d9af210b220fc8591ab60f3c20f44538aa21832228c5e10be21f2c2a1865d07c5113e2d78d810676171444883cb1815112e6fc866085e7215c4d9833b05e511266b6842c88830eb4328442d8b5e360419d857b083f22441e5861484fb365c13e40a7814e20721edc0870c5d0f5e457842c8337066c4e843cd87ae070a090c12113b50cfe19f83da871b107c4ed4389879a276a10ac21513a9063e0c789d0858b1404162426585060992193c32713a902f64e989a701790c9e5fa84d5035603d438783891709085610a832707610e2654f8b6e852f0a0c6af40d588c23b7c06a425587060952149c293052e05b2173c29f05cd0dae28084ed06d5035606a81c4840b08141fb4379871213f41bc4273829a0e32075c61701d502f613982cf01790bce1e582f288472504211443780120c5a139c9d3134e09ca219c00902f331a40bc81be82fb05f40e2416d849205b40df443188320f22169c0ff05a50e961d08a9885030a0410e42c589d60e94162442d934e12743ab88f301bf0e7409a80e2809f3c1c02780de854b363419e8d8e82433abc090403f854a0bac01f44298cfa197c75d441d990610721c6c1950719107e22086aa847f0f145dc4101820208fa20cc419083e3aa2051c0a313b108861868383044110864e98c590a4212f220ec52107c9050e0a189d288230d946d1426588fe01341d08264804300840118283074228721f7c9d308962f521bac9db0fe628c215cc0f5180d005e51482b8802b005c00a89b906e90f6e22b811d07de0fa445d84e3162103d607a8c25184e28d41d843cd8fee2c421b9cd9f06c70f9413c8a7a86b70ec467f432b93a631642908c61020506ae0d58c25184e28d410a4327970a35ec5b742af86c60d6a13ccc7908dd02c60588c4e849702c462840a78162029a016c02d0f8d03d607a83cc845703d419541ab84560f32071c94301c505a60b489d280df01bc4ed4071817201c20bac1ab0495053e604814f09aa0abc6418175092a0c9c13c8ebc86b720741ed8174864f3144528430f91821732157c0a71d7101be45a806e836b11b416f418f829a04b40c84071861e01c20b6c3a107e5038e0698add13a20624517818e80e701cc24c84a9095a3b544e685c10b6e0e842dd85bf0882267405b86f50cea19ec33585cd13a21d5c3f9804d036a2e7c557811d0506118466c8373053e27ac12b82af05be05b40718ad5123106d61d089d9153101ce76a89cd0b7601cc37a899d1daa27342dd85bf0882170405b83a1082217343ab81cf0cea274433d896d074208dc23081b5095e10b41ad825f064d10466c889d8864f245455040a384b2028c193440b874628721d4c1df10410dae11c83a906d50dce1bb84ab06e50fce026817881cb2b542d280e486b725841ad811087db2b74709402b84be00aa1c7c9d108fe04cc1c78233009a398a097c135025e04b463d89d2871f2744026847f071d0f76205841105b5020656e89431282034c29682db13a20b7c0408918827f26a44d0813e86eb0e841ba41f186060a541d0804d010207c21edc9c10929087e27184d3043d0f5e3ab8bd88783197c5fb43b181ea1ef20cbc009032d0e3e4e88133071d0ebe3eb8ace874f0e7c2608497030d0e764768aab11d50e462608390871b048c0c8437b8ef2338a1bac26707910db64e8812f0d15092e09683208273092c09c43298386155c19443359b1a0cd46c7436b8906144a1a5c11709850d26231892912a90cb6492870110d625cc363403f899200fa12ac2550575063e56e832c82d307f40b4411b8786167a04ec11b031d01de04e80771d19093612681388277133409d825b11fe0fd213cc2791a110d0e1db89ab07e10ce64e8823906710d0645b878b12390ce64e88483009a0ea416f83f7013a01dc0c4432995761cea189cb9b01fe2e62165c3a71bd50a7604980bc84db2e8452282ca843309b437e89d1021201340a9829c824304844ed42178126085a036c21900da0fa20a7c14f183602c41ba8a3281ff185c07f430986d6276a17ac94105e907d60fa89da859f0424167428d87820a3213dc7e704f5074e095801913a6074c0f542e19a0e1624170425389be094c2b5430788720fa2122ca2905bd02ae4ec825514fe02ac1224303852a11e41ee42fb8742013401b404b80960ca210ec3a104390bde05b85c106ed04364ed87ed021a2aa451842e180de274a130c3f70192397a11ec1b9047a103a10bc8830911010e17082df008601240e28261037d05f60938216818f170405b80c7139905ee0be817b05b50bd656e80d305b6292c16e42e9939a162c433843082f3024425940e382f2038a169c09301c10b3e04985f901bd01be4ed86a7069101b6036806f0319006600c801b000e07aa165c11b08520fb20c9c11b03260fa2148c9db0882) (q (ReplayFast.packedGroup 6 0x38941418b6d1d222fd464189cd00062754488819d10fa24f432f89a7127e368c0368d790ce6349c1158c43016203d41578843138212546888bcd1c0e0a0c6258461099e19d42e68c090a360ec4423837313fe1104197406d8b3a269c48d89d50b6e118408e84cf0a8224140a98ac70e92303459683ab106d01761418009050d00a63518028800f310c5c281ab189631845b6800707ca09e40f1821b098200b2007c9db017202ec68383088007000c4ed8de1001e0024643803598d205b2007c003006a27544e68de113b6141452c828313a6002402e8879125a344432f866f1d5e11840ce8e251906133c0a986750cd619fc33e8c0917ea149c0078d6300fa368c1a7877b079a097c13b8ce1057a01b404583f6801f0024757828314b20e8412d800f01ae338202ec9db00123abc6438461023a0a0c52c850109fa0e84267804d01720d341248ce1045e291c0e6811104ae12ec04c8123012e017432f867f17ed017673581c500ba08c40c0824480fb37cc5b6822b1886029c0b180b1170a06ac4e084951d4e13ec6258c571a4e2f3477d88590676274c1d8805108920dcc6798d6f041100d64e6800313b600d41108de10012023c4e989d50136344400189db006a08844ec866f1ac637847488009011e118464187f11c4a067408e8bf513aa054c33a8901181201f204dc9d91259023e1d083f3027901f65b6822b188602c45c281ab055e270424a8ea709f6349c5e68c4b18ae3bec42c89d3000638146f983b1089201441b98cf31ade232c6ad826b079e1e14225889904fa15341f185430f963874410839f147a19cc16c40358006276c6f08e9119061fc47128bf513aa2e1462189cd017202ec09e822f13a6315c33981211cde10444ec8d790cde197c0618d631a4e34445b6822b014e02c40d589c102d6210c27d8e051be6125401a8bcd1c2a114a01acd631a4e34445b6822b014e02c40d589c102d6210c27d8e051be612545e68def05e6385c484800708dd003e230811d099e096c5218e6f07d220dc253809f03ae01f40a98ce1006a0352003c1ab18962db44e68c6107ca09e41ae839080070e8414189d5116a378400189d3046601344ce800f13b21f6c35f882b023a118402e802f03ba006c003819905de00e473482df06d21d6c56e848308da03f447988e9026a05cc20988350126169c5c58166805f118408e83a10506274c119804d106e06540fe81270ac6027424980a50f72038c1138cd511e61d6c15a82e3090628a2007c99d0506023c45a8e251bc2000c4e98e051be6096c26f8383005e04740ce84611cde1214676890f05760fa46858c4705da320c04d81b11d0614a43e785a90fea0d146b281f317ea35e4007409b823a137c1f483a1046601343dc805d03b60714113815f086a2be42418192805f000c4e980710706137c12d899d07420a0c04789d5116a38945b6822b188602c45288c591bc2349c6f980a70cea30243608c4b18c20cac0c18ea7023a06742308e6f001219ac3a983e9045e2fd41d88c83083a10846fe846719e6346c1c5809b023a137c737899d046601343f687791d06017433d802e8137368c04d81b11d06041204dc19d023a302426f82330a4201345c28e051a4e310c02e83a9103e0ce4216856f085e10d46b782270201003e5b6822b188602c452880a7092a060c7538d2713a6148462c8b850356312c63083e51bfa119c6888d1913fe0e2c2d789cd1ada36042e283cf112215441f184c70f9638743c2826b04ba0e1c462800f08e5023e00189d31bc20544073809a809700240b6403793b200dc047808306ca0d4402580e0805f137c119804d0d2622d408e8081123a118c017825907d20284056883a805f01340e28919005e064417181350eb606da04dc8b51bc20474119804d08f2115c14683a1052a07c418182df1d2200bc0be803704920efc129800113b2109c3fe406f85662f42001c9cd133e275435388b5000617042df85bb016e01cc1c68b870742123a001c9cd1bc227540018764807701bc1ba803a80070e840a984cf08c21a9c08e804d0006042437e896502de22a40bb80351d5e2b1c04d8c6705ba095c0508d3a80073a445a781d101ce22d44cf80a30fb604742308901099e013414180091d5e000a051c4cf08c2047402689d904b639bc69d84af09622d3c02e8e9100ee24041fb81c504e2028c03e8ce084df0c540df400380ba122c06a84870006095c151891905c609bc0c841d1990e133c23082830cfe19f41e089d904b639bc1868383047e12a412140e7850a0e12031c3a1052d016e031805b01cd066e6c68d8f066a177c19e80550906066a02ec5a515aa038202dc05d00b60742247c29713b1122e56e8943090f01541fb82de890b118412d80711cea3692227cd790cde30842d789b31b02368c22740a78162029a220ce051be60d1c220416f84521bfc0b740db8b221ac42408bc701b511ee1e583ad0be911265c2847a87e3166c1ed43d99c0a37cc6c68d8f0aa619bc4298b711aca11221d4c3a907b10d0e1a183f101fa15a223dc0511a6d11be4ff846e81e321641d6833b01e111ce2108d3888df37cc4ec8d63068e35b42d78d81067617141e5844b0f0a0eb444c8d8d1b1e154c2a688550d6e1fea233c6731c0d01466218b6d076233fc02889cc88a737bc179441f9ada107a11ec45513a6) (ReplayFast.packedGroup 6 0x2b940ff8eb480db000c4e68007003a1f8c0178de113a6321c033cc6900b9016e1d98d6300f900ee003801d1bc200bc4e989d5133a1f6c0018094805f001c00e8af30005007600380031bc200bc4a082fd1e0a051c4ea801c805f00641ab40079bc2275408e8461000e22ec017857514ba0ee44ec800912c600ec017800713aa15d44ec83b711761a9c4d085a88077274c11981330b120244203813f0fb61afc1f482570cea117c560402f800e22ec230811d13aa000c6f080091d221d644ce801d0fb61afc01789d304663a0c40282f9026a041c02d84a50075016e13f81530b9a24044f5830707dd00ee0a1822e805f378400189d5000e3a4400e87db139a1a9c609835f023612a41e2805c803b267400488bb08c204744ec82c309be096c11783e9100a0be401d843b087204d44e98233072e274c4ec838304b6137c75a83ef00ce1fdc4154007939a000c4ea8e6f13b2358c6f08461023a2e1400c8d111be62db41158c43014e02c43ed866f005e10ac3218c131b46320c0b18e9117ea03d44e084951d8a13ec0038e6f13aa27641af8de113aa00bc748811d0d4e268460e846107d6094400489611a0e0c5c0df8249011621f42ad400793a6316429085350466052c0038d7900b6346410589b3079600746f089d30a6a016c099814b046611641f781b10b3d007671280f11b0235b43ff88b3081e01341d0801c805f39bc4ec87db1bc2000c4ea800908c204743ac899d116a0be435f813507d609444f582e1064206fc0e585cc8033378400189d5003200ba02dc9d30266321c0ab402f939a00bc43887710012118413d867d0cfe0b940a985cd090208943d581cb0ab222a41588da50b3d00be3b8800908c204744ec825b0706192c297822f0cfa19fc17287a701b500666f08009005e22ec3e989d5077a1aac4e98e910d22072c0a88461023a2404001827b139a1f6c4ce80190d7e16a42df816503fe2b0412b8eb5067d00be6f0800300121f4c4ea89cd04f626742e6811d03961ac432f8c1d13a62604085402d87060fec1bb401d862600b200cc4810521000e6f089cd000600644ed84cf076e0684001801913b6133c1db826d1bc204742308c8712c2190c00483a1049207ac75780e480330e846f08003139a00bc4ea801906ce0f544e985350b6e0a0c230811d08fe00740d881ad0d120b1c16d870504ce054c18f871e803b378400189cd005e00641b383d513a608cc4e68de1000600bc141867700330a0c4ea8461023a11fc0268019001200541d083c905be021c11d801d029a01b200ec3df037e274c4d0845d0d4e30742ad83eb14a6016c072807505460a7c2018229003a0ddc06382188053274c7478029078101b63ed806d13a9021e3ed89d504920534036c11512c2274c518865f061d00be22d800398863784001806d13b6023c6258c8313aa0a0c45a84610ce638146938df316da08ac05380b1139a267401787db0cde1aac2d489d318b2294435886af0a4212540c18ea7010e07746108da306aa38944868d11169233b47358c61179a358c12f839907ca381c6f78da113fe142c20f40879bc201b44ed8283116a275401786ab13a604744ce87db0d7e16a40d881fb08c2000c26b8b6d0456310c0588de100da276c14188b513aa00bc3558a51014e320c24a81831d4e274c08e899d0fb61afc2d481b103f6148435786b118b21ff44e680030b6e11843398e051a4e37cc114822702c22b0471f808702ca34445e68be71c0e068c6b18def034e113c6b689ff07ca31846258097866e03d2047cb6d045603d41ca402f9bc201b42fe89d313b20a0c1c1875309be118408e831100da27542fe89d313b6276426f88b50376276414183830ea6378403685fd13a6047426f89db133a22d42a3802e80fb37cc2d7833b1c0a0f646b689b31b0211ea036c6731a4e2db41158c4301623a445fa80f519060abc42189c1092a01b44e985211896316463083e51bfa381c6f087f11c4a0a0c48880031c0a37cc4e6866f00fa27fc76388591af226cc1e7808f012e07fc10181fd0b0e0fdc5b888910a9a0f8c2a187cb1c3a1e14135895a812f023c6f986731a4e2db41158c4301623a445fa80f519060abc42189c1092a01b44e985211896316463083e51bfa381c488866f00fa27fc76388591bc206bc2678d7913660f3c3f88e25050611840ce80031c0a2f6c0eb8229010e025c6bc8c8313a614846218b6d01ea312c62c8c6107ca27fc33789cd13aa16dc43387d70a0619d4660850b181222441d8854d08420f8c69c85431ade080204bcda308820c8a047cdf31c0a244433786731a4e2db41158c4301623a445fa80f51382320c24a806d13a614846258c5918c20f946fe807d13fe3b1c6f081af023a35e44d989cd000627544a78da307961e1415788431c0e21641e787f11c4a067433a8749181214741d88845084234e46b78d8106020eb45b8873f0a8e103203ec9d51bc2000c5f389110cde19cc6938b6d0456310c0588e9117ea03d464182af1086270424a806d13a614846258c5918c20f946fe8e0718d206bc3f88e25139a16dc643811d099e38146f9887110ca368c6bc8857067601f448889cd0006227203ec07d1a4e2db41158c43016203d44e0849513a614846258c5918c20f946fe82830ce637bc6b1830d0706087203ec9b3079603ca036cde10fe2))) (q (q (ReplayFast.packedGroup 6 0x15422282df0a0200fa044c25b099a118411f828301320f0c10e4047807227544e6888b0e1e274400487130e16042400b830d070619ec12d84cd08c20a0c1d283a1009a02e41178077037a197c02385cd047e073c10e4077823201dc1fa4047914a19fc4e889cd00de197c21880a50b9a244c48a8757008e02247094039939a275401c85bb002e37844e98c69001217340e78071037d00e64ea80911bc2274c00b830d0706273463482830ea608cc10e81cf0786093475983ff0cfa19ec01c8a8f091a0712049c3f704a9024603e801793aa19fc00b4013802602e40cb4089939a0904268849c802f275404480b70122378400b8df3139a276432f8cc5170a1a543388a570cde162c6b18c831b462db41158009033a0a0c1d0804d030a19d433e866b0b9a30240a783c108122fd419381cf01660854688824b02f2025462b80bd092a11ac0c38ec507ca06e41058b4b024a10546ad833b0796193c27c4089939a024466283a1050619cc5b6822b13aa222c3878c090136092c389870b0212378400b8df313b2197c2938b85134e19c452b866f1ac6320c6d18461033a19f433585cd0cf60f042048bf5029e073c3ab8d11042a01b404a8c57092a11ac76283e50416105419d803d10da21cc0c286570492044c0988e05007622440d2852b0b260e9c1f181b90a862d2c04f403d88c2269c34a89cd13b2162c37d869901123304059803d1dbe1c9448c81df01f2071c14e8392802f27344ec865f0b1619f4052840903860a3c00b81cf10da21cc1d0804d030a02dc05c82491116291c084870f0e161c4c1b683d68123275433f89d50cfa0e844e989d513b227340568039039e02442db80b71bc20134219409193b227544e980ad0072073c6f0806d809a08cc1d08283139a31a40048249037e05b40c2809101d61a6201cca5908120e8414189cd0b161bec54d8a5b1522070c03683ff0dfa072c049803913a2118433d8109045e01346348933151e03840b68877049a03fa056c9d3015a073c5a7806713a102ce4ec884108e102b64ec89d313aa295c4e68a5b038602cc0e580ad13a102ce1ff89cc80730e8405d8038815b002409e40178cfa005c0e140a58cfa29840e140a393a60fdc093820503ed027e2e38cf503f102762cc8def13660f2c16b8cf919ea36041d68606813708ac36082b8812b341432d408f861a0e22045c47d0589021e13989d080fb0e846c8407589561264353847707e23992037c67f0851017633f867d139a1704010858f03861dfc0e7825f04dd00860e5859b0fde1a940df83db1cc9005e4ec898d087d00564e8804d07420a0c2348015004211fc4b08009049208740df8d0701160a7c15482a7055607d450e8919002e04a4118818880230e84141805d06e211fc026801104ce0b9a036ca5b097d01a6095840a80c309540e2405f828606fa02dc40f008327446048040801f35e400740498eb620ea020c19d06b500ee06f8e1280730124167401d875a393400e40378cea19ec34983a1061a273437d80b90176092411781cf027217342bf899705a62f4201ac9cd0742249c452867f0df61de419480350afe01ba01ac67513a208cc48e80e30cf604b4149802b8742020200ec8cb0595003e228825c800f013411983a1114a0bc41bd80371d5219ec040812d1371000e4e68de1000e276c2308c87003a27542db80b31bc2054c00389db1bc23a440158501001e274c23084cf12aa00d425d82ff06622b046f0800713b63a44001800f005614042308035099e12ec17f814114b208b44a0811d034a056c09a8142806b000c6f08007003a276c748814900573a440078de1139a000c00389db13a6009c4e989db13aa321c26784b909da017c60989db13a6019a007c9cd1bc2000c0038e9113b62754643811d099e00240078a5910fa00ac1db826d12c20ccc06b81be803b001c4ed8de1003a378400389db1d22321c230811d099e1194004803b14b2140401a83b712c201a452981bf0492022c2ad891900720104497822313560d0c0304035939a378400389db1d22000c004803b14b2321c01a802b92821d644ea8009028a321c230811d0cbe016c45d83c5045e384c124808b0cf617344aa802b1e25016e32f8cd91e2d00ee6f08007139a000c4ed89d50012321c007803593a600d2007c9db001219fc007830d06320c5c4ec822f0642197c293812e801f0c241618c13001d00be2db87d4803b0024757401992c210da007c9db099e12d41e1800f074208da003c003139a001c01787db05aa274c4158de11d2211841cb89cd000e00bc4ea80cd003a000c4e68007005e378474887e31b462db41158c43014e00646888c8302c602c404789c1092a3b142ba8d6309f619bc6bc82d513a614846258c5918c20f941058d190fb608cc4d983cb13a6052c2ba8d63033a04745fa8c8313aa10ac6f98c430076274c0a58461023a0ed411e8643133a071435f85a48077389433a8c090762108445987ff1ada360407884cf076e0a242d28332805f116c00ec007003234440018de116da08ac62180a70162273400e802f13a63164528852102d622d43f18da3023a06744ea8d79111e26743ed81c109121e3c35f882b138e024c0ee83bb17ea03d4625832b18c23b1401d8e25190619d41f28c091a320ec469a8d57084222cc3ff865900b601b425484a114a6) (ReplayFast.packedGroup 6 0x1cc035804d074a0e84130802b0706003400188a519a60aec1278249025e0c82015ca1d05be20ec56e875b03b204d43228321043a00ac33f84748057073c33f80750849009e2308058803b0004006800301dd005e4ed80010ec9001e05f82630ba20f2c16b85e3075a0df2000c01d0002003400389db09a6274c0d78de10466000c452846507420a0c00b8127022e158c07181fb00563b4c0244017803a0a0c1d08de1001200044e9800d00e20e0c026801713aa001c4ed81af09a63b8c1198003114a0fdc16f82f1057609541278919037e19d40c7401d802e275400689d3000e276c0d7800109a63b8c6f08233000622944a0860919a61d6418683d308c219ec1a4802b0706071400e400793a6378411980170002003400188a50fda26744158027009a27540038b111d422ebc33a84e30f1a0e3c77183a1005a054c547402d87ee0a0c73482df0eb62b7447988c71239001e4ea800d13a6005c3f6882b0002134c7718de1000627341c18071050600e4232836b061a00d427384a5094205d4121824f0cea00b42aa8006806b009c14183a11bc201344e9800d002e1fb441582330002000c452856301460b7c178803d00c100b615d834b03f628a2013c9d3001a005c3f6882b1bc208cc0008003114a1e0c3048cd302a6085c1c184630692275401a81a90d960c34560801d850602aa00bce91001a27540018017114a083c6f0800d13a62754001801719a60a0c0008383035e134c2328ee3046601c4004804d074201f41d28675003a378400689d313aa000c33f8001070627341868cd305060e8417b836b008e01c411981af09a63b8c232899d07ce36ec25484a1090205d42b180a30492010c1278e6504d22b740ec8d2103de1fd41ed401d84b6118408e8c690ea608bc1fc849103f6092425d80a11da613a415f80a902be01da00bc9d5004e005c0d8850e802f0e846f0804d050600344e989d5001208cc0008003114a00b40258673001a274c2908b6d0456310c0588a5118b22fd407a8999020634446938bcd1bc2000c0138ab91aca37bc05381831d8a35e42a78001046606741c18da319060f944e48cf506b236041e582d7002e0eb400e825b17e2177c69c8169019e1082016c063005a023c09684e31dc600f40278675010d013e141809307dd012e00689d5004e276c00188a5133a13fc0d480dc807b0a0c000803788c2290a013c00d13a63784232800109a606bc004807107060dac1418461045e009a015c9d3035e00f200bc28313a600041c1825b08c22fc46858016804f342c1684001800200340018ab913b1000600089d91bc2274c0068003114a2754669804d004e1de467182f10742119433d836b05060b7c01582eb05da380407b40279ac62764006800100062754669866f16da08ac62180b114a2029c62c89d30a4200dc0c18ea71af238e46418da30ce6349c33a803f13320f941a389b307960b5c0138d8119ea33e4207804a804f19fc747866f1b76009a000c9d9000227541e986731ac600344e9852116da08ac62180b114a2316401f8999020634446938bcd1bde35e433789b3014e05ac762853b19060f944e48cf51b0209ac16b8039059a09f44628d39081e19d4025c04107c1011e4e98233035e13bc13281d28073003400183fc8003003400189d9157234444ea80011ac627643378c8316da08ac0068c4301622944053816b18b2274c29080371d8a368c3358bf501ea26641f2820b082a35e44d983cb05ae0b341d68d8100721a3201fcb6d012d00e664189d30a4231646218b6d007100f62b1823511fe3b5a01cc40f0cea010201bcc830929009e1d682cc800327544e9800d035e27646f080030fb626741198035050601341d0836b004e12a425084fd0746158c0348e6901461d6c16f8add0cd607641038135001205d4000805e804f2764006800313aa1f6c01a800d13a637841b583a1009a0a0c0d784650012004c230811d099e019c013836103f609442738ed3036a2be201acb9f0d62067a00bc0fb001b3a444ea8017006a00dc4e6867513a216f438e846102a600f412d84cd047e19f433f85cd0a4e1d5c0f38039009a073c00683fb070609241d081bf041a013a01ec9cd13aa005c01b867513a2054c01a80470b7a17044ec88670fae0ebc1d582830cfe173401f867d078200f2023c9cd0b7a0e6a01bc035002e275438e89d30cea2744634867f0cfa0a0c01f825b099a0c341c18753006e06c434e8a9b0a4e073c3ab820d064a3c2c0258274806f19d44e8828307061d4c12d871d18d219f433f8abb0cf627342e08233151e032c3bc88690ede0a6c43083ab009a002401b816d05f613a201fc9cd13b219d44e8871d0b82321c036403593aa005c4e688a5006a19d44d385bd0cfa00e43c6867f0b9a0f343ab88db11a600ec1a080d308320e8417a403593a6275433a89d1046619ec00b8a8f0e3a31a4026867d08c227342e086fb007e0a0c1d08009004e05b401a83c304a201641268ced018a0ba201fc46113aa005c4e68675114a194c38e85c10df619f433f828301d22744141867b08c21c744e68233018100e6084808c802f275403d8017007202dc1d24039939a00e44ea8017061a0e0c023867d0cfe0f0404489d5139a00e4445867f008e19f41e0867b0e1e27440848017061a0e0c66981e515ba034c141807d0742)) (q (ReplayFast.packedGroup 6 0x446f089d50cd6000c0028001001a275400f8009000e047a006c00513b2000404280028013000c000800900fe0032001c9d300250006000815d13aa19ac0008003002a00744ea8019002e0b0c5a789d10026274c14c8001001e110c001801713b20e0c14584df04b611545a789d100260092007cb4f0006005c4ec8001050a27544e88383002a007400c847902a20b0c5d981c91cfa006c0574007800e003a00fc00702b10076003843c8037001c0764019800e13fa00bc0071571005600380d8802717f4003c9d51daa001a007c00f00f200c4008cb4f13a20004226400d82a20032003c007000100160228004801f2ae4001400d800600ca003c505000d002603280048007001400140079bc2000405a400593aa19d402980018506000400b89d480030014009801113aa19d44e88009035e315c02680151a4e054c01f8b6d0456003462180b119060abc4e084951ce6000c4528001139a170433a8c091d222fd41d88027107e208c67f840f0b3219cc67c80bf0ba2269c0d8801f0046274448c8117003607840b884f50452089c11189651c0a00bc1c0867d0cfe001c0848b85026a2aec6b2819b00aa0f1c67a8add05e2061c1ac815b1a220b64185825d04fa0b5c2f188d1156100264ea867513a2054c0068001000a004400989d5139a170400188a50cea274400f80231232134c33e867f000e0e0c1868009004200340028823002600444ea8c83188619d46048b6d1d222fd41d88e7313a2013400c8c5719fe103c01f8027002a349c67c8673022e007c011891902e2001c6b28cf5045602c415789c1092a20fc2cc80bf0ba200a470284d3003a0d646bc8d810706088c113801b1a2234e400788c505ae178c13e825b054a066c15d8239145100861788329031a048c010402993a204da00ac00d0006229400089cd0b8219d44e8804d003e008c7488919022e134c30481550cfe005433e84610cf60e0c004816f09ea0174211812311920e04352877e803b273400085c10d4e2b440068003065a267c00f8023114a19d44e88e911232045c0b88c0d12ca062c1c0871315ba04d402b88f103aa09041a984048023004c0084015801a000c4e6895308c2173433d858102de0c143924013801a00140008003114a004c18680630742084405d80b906f2140408b8de1009a00f400a825b08c208bc620813b086a00741188a2905c60b7c3ad83ec803b004c1868063169e00040028de1009a021c124824f001a00f44d38117017202ec00188a508c208bc09d82690075006611984d8802b004c0068211000a00041868de1007a007c0118919022e14041d083790706000c4528c7b19a6108c09a88ff09260324087401393aa19ac4ea89cd13b2000432f866f1bc2013400680031d7e0e846b186731b4600147398b6d0456310c0588bf501ea320c4e082af092a35e40098a590a0200b46938ea71c722d3c604801507623814013834713660f2c16b85e3075a360467a81530039004e6bc800d1bc200146418b6d0456310c0588bf501ea270424a82af0012276433780030002275475f83a11ac619cc6d188231ce600640098e05005a349c75380391c7230241d88027013a103c09e8c57008100760068c4316da03d40028e7318120ec40138823003e000c4e48cf91a22103c69080410102315a00cc01906e20dfc4b08129011611940048117003e008c48c836f0026092418e80d109ca100420b841b0926091c10982ad053e07a2002c0050002003400189d5021a00ac0148de1009a0074006800113aa087c0028003114a00241d08383061a00d41fb82df05e23784006801d0002275410f802900120e0c186803507ee09540e28036806b020c0358e651a0d00ae0148de1003a003400089d5043e001400189cd02aa334c23080090706290c685805d038a06cc0354029800a275400340279e1e0d8a00ec005002327544ec8007939a003400180010cbe0ada002ce91003a276c00883a11bc2009c00289cd13aa000432f80291af2273400e89db00222754000865f16da08ac0068c4301622fd407a89c1190612540138d271bc206741088501007a2d3c60483b11e1e00ac6fe82af1d4e38141d280b9017619cc4d38da3000627240038d81023a118411782c102763324021867f1a420f0456e86450069010e230825b0706276c232800318862db416482bb1a16315c0f6805a800b0c341c18753091a3c2c0028e68804f003400e89db13aa000c669802d004d00f6186838312c20a02008cb6d0456003462180b117ea03d44e0801d13b637846418495055e27344ec800113aa197c0ce804d1af20e84339866f1ac6368c0168d271d4e38e45a78c0907623c3c015834713660f2c16b801114b2140400a8e050bc60eb46c08cf5139200a668880c2802319bc5b6822b001a310c05880f51382276c641849513aa00b4693834713660abc7538e391b460f2c16b819d00120e8433980010006273400980111c0a178c04e813d075a315c6c0805119ea2e144e48d110cfe00a201cc00d0002000c45283d10eb60ad441d817b02fe111c1b8831b040e0a8c1508724806b0ad41ce401593b611941ee8014802300644b08010805b2734000800d00de000a015cc8306c5007600089d50d4e143c00e89d9070627540068003114a00044cf86a70f9e0dc45a789d1043e119428084ad0952) (ReplayFast.packedGroup 0 0x18002005c006400193aa))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 5, ReplayFast.get4 done.1 0] = [0x4000880008000000000080000000000000000200840a0000420200040000000, 0x4000880008000000000080000000000000000200840a0000420200080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000880008000000000080000000000000000200840a0000420200040000000, 0x4000880008000000000080000000000000000200840a0000420200080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 5
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880008000000000080000000000000000200840a0000420200040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880008000000000080000000000000000200840a0000420200040000000 (by simp)
  refine peel_all [30, 45, 53, 58, 77, 79, 86, 91, 101, 171, 215, 231, 235, 250] 0x4000880008000000000080000000000000000200840a0000420200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880008000000000080000000000000000200840a0000420200080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880008000000000080000000000000000200840a0000420200080000000 (by simp)
  refine peel_all [31, 45, 53, 58, 77, 79, 86, 91, 101, 171, 215, 231, 235, 250] 0x4000880008000000000080000000000000000200840a0000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
