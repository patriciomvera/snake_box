import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744680d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e43b869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a899)) (.fork (leaf 0x102181) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc59833) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x116a2b)) (.fork (leaf 0x11218f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de37c6784f)) (.fork (leaf 0xde19c2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1a433847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181ef)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17e2dc4f897)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f891) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842f821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4c859)) (.fork (leaf 0x110a1f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44a835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1722dc5a8b3)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x10f18d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3446788f)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xce595242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2102202402803004)) (.fork (leaf 0x1161a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xee19c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61ec3585b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635469893)) (.fork (leaf 0xea1942a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x17e2ec4f89b)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1161b9)) (.fork (leaf 0xfa1742d81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63746d85b)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17a2844e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c631461883)) (.fork (leaf 0xda1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44680d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43b839) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10415f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39462865)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x6a054)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846c8d1)) (.fork (leaf 0x11718f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102139) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d432835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ee35c5b897)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6789f)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c48821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842e821) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1d1)) (.fork (leaf 0xfa1d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1111a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10e1d9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2944a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16228448889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133836))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f23dc6c8d7))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842f85d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434867) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f478881)) (.fork (leaf 0x1662ac51883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda19426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3ac568ab)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1c5)) (.fork (leaf 0xd219c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10e1b1) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12222408809)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc59897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12e25449883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422744a81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2cc51833) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1be35c678c7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e899) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10115f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39452865)) (.fork (leaf 0x1a625449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x6704e)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422744681d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x12622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846e8d9)) (.fork (leaf 0x11518f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1a433827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x19222424809)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1be35c4f897)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d84d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c456831) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239454869)) (.fork (leaf 0x16a25449815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xfa1d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1101a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x112a23) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc29833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021f43685d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62d459893) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x10a16d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10c15f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722d452895) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x10c15d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436851) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da394568a5)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc1a833)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13225c4a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3946a8c5)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0x1021e42c839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1941a825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10615f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea39452865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x6b056)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc52835) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12223c46889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae31c61847)) (.fork (leaf 0xce18c23827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c69897)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe619431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c4e89b)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12620c09803)) (.fork (leaf 0x1171a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be3746d85b)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x102159) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d452835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a631461883)) (.fork (leaf 0xea1b434865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1541a815)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba354668c5)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842f859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x640a813024043084)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x10ea1b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc3a873) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1181c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x104a07) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459833) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f63ac5d8ab)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1151c5)) (.fork (leaf 0xee1bc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1161ef)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3585b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1101b1) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc2a835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2844f89b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625449883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2844e88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11642a545978dae2ce22c9c5770a7d15ee2bd8af7167d16164de85848b2327ac4f18b528b1710541fd858787620ecc164452f8a5e26642c2c9c1059d160e36d8b388b0315dc2bc87fc8ae32e8c3ec456792b225741654553925a2d0a297cb45132a0a344cc452b874e0e8c16445279672107c292c09701dd145619283ec8a1b0eb41d582c88a170e041c382cc8a133f3c7ef43db87b638b226ec3db1c55134e1ed8e2889a30f6c71344cf87b63892187c30f1a89132e1878d4289930c3c6a044c5861e34fa24fc30f1a790d0e1a18d3688ff0d0c69a446b868634ca22ac3431a61114e1a18d2e86af0d5c68c445186ae345a227c3571a2911361ab8d1288930d5c6884447801634221aec35d196d10fe1ae8cb4887b0d74659443b86ba32c2195c32b192d0d261a48c8688730d24642435186a231e218ac35118ed0c466348311062a316a21ac31118ad10c659b88aa885f2ccc44d442b966e1d3a214cb330e890fde599866287eb2cdc30d43f3966e18621f8cb330c0d013e598804e80972cc402543ef95b219743ec43ed881a0fea1f4cb39009203ba1f3c7110e262d4a1efc06b16790f7616a865112ca191a1edce210002388a1ecc805100e202440582cf129625345a941bd837a2cf21e2c097011d0ede5198a35059506be0d78786873f1e145e98782873b323c64880a78cbe029c5a2437f8cee2d1a1abcd0d05ae343a1a1cd2b1a5a05b60b68b3c8677346c5c28d1c862f351c6a48313833a2cf2187cd3905de34ea186ccf919ee33345be8cce8017002c6798ce280170dfc1ce835d19720d64655835719360d246468343061e0c4c18b833b061a002c7ee8fdb1839002e0058c2a861b0c3461c433b8676310a18bc31718a10c4e1898c60861f0c3c6384343868631fa1ceccbb19950dfe1ae83590656337c6708ccd199e32ec6638cb71952325c6478b7519210c461888c4505a2311a188c31118910d7665682d9195d0d66195835719310cae1ac835d06560c541888c6b18da319462c8c5b18aa31240838c4686bb0d4463d4359869232221abc35706a20d0c63e43578692322a1a8cc73000631d21a4cc8105aa320a1a1c30f065631ba187c313061e317a189c3170626313a18bc33b062e310219dc33b06863f6c7ec8c1a8687002c614433b861a30da195c30f062a3172187c313061e3132189c317062630fa18bc31706563f647eb8c188657002c6134317861a30d218ac30f0622312a187c313061e30f2189c313062a3f5c7ea8c16862b002c6124313861a30ca188c30f18760c441898fd31fa2304a189c00b18410c461868c2e861f0c3c1888fd51fa63052188c00b18450c3e618830d966a30b2005cb31183d00260048bd100150c2e0048bcf00150c260048bcd00150c1e0048bcb00150c160048bc30015001e0048ba9001500160028b63000d0bbe0028b61000d0b660028b5f000d000e0028b5d000d00060008b5b00050b5e0008b5900050b560008b5700050b460008b5500050b3e59b8b33169d0b3659a8b3116990b2e5998b3716950b265988b3516910b16592800a85872aa400542bf954e002a15ecaa500150aee511800a856b230c00342b19182001a156c8bf000d0aa645e8006851b22ec00342799172001a139c8b7000d09c645a800684db22cc00342679162001a123c8830005091643f8002846b21f4001423390f6000a10ec8790005086643b8002842f21d4001421190e2002a0f4c86f0015075e3b5800683731da400341b58ece001a0d6c765000d06ae3b1800683531d8400341a78ebe001a0d2c75d000d06363ad800683031d64003417f8e5a000a0bec72b000505ee394800282f31c9400141778e46000a0bac68d000d05ce345800682e31a24003416f8d0e001a0aec685000d052e3418006828f19fc00341458cfa001a095c67b000d04a63228002824f190c00141258c82000a091c63f0005048631e8002823f18e4003411d8c6e001a08dc635000d04663198006822f18c400341158c5e001a089c62d000d04463158006821f18a4003410d8c4e001a085c5e9000504262f18002820f17840014105800e177c0024103800e17740024101800e176c00240ff800e176400240fd800e175c00240fb800e175400240eb8006173400040e98006172c00040e58006172400040e18006171c00040df8006171400040dd8006170c00040d78b76002206ac5b90011034e2db800881a316cc00440cf8b0e0022066c5850011032e2c080088193114400440c7862e0012062c313000902fe188800481730c3c00240b7861a0012058c30b000902be1848004815b0c1c00240a9860a0012049c2cd00110236165800881170b24004408983020012042c17d0009020e0bd8004810305e4002407f828e000203ec145000101ee06b800480f30354002407781a6001203ac0d1000901ce067800480df0334002406d81960012034c0c90009019e063800480cb03140024061810a001202fc08300090166040800480af01fc002405580fa0012017c07b000900b603b8004805700bc0004029805a0002013c02b000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19da2e9c84710b20a0443585d2840f009c0938b3b005600cc59c803700ae015401c800300521cb459f8207108e216413f82810f8221ac10c46178cd21ff22e9c6b90d5e1ac42bccbd90dfd086659f8027024e2cec02b800300560b445a386750c2e177a103cb391682185430c85e7168e1bbc33a8af1136628642ef417f936e2f8c4d84127805200cc01a85d3005600dc02b80550072000c01382d10e92049c5a08a89167218ac3458653167e2cf42f48b4704322d1c5a08a89167218ac0d4868b0ca62cfc2f48b3b0d0619d433b886b10021fe40bf81250af20b2c2eb8b4508b21564103854684332d0c34f868d16761a0c33a821915ee19dc290886b03860de40f88801094e14fc092854705962efc46985d51689187635b82ce8b9f26745a243f7824a05e416543af88b21b5a10ccb3f0ff21fec15c820704f9049e59c862b168217a459d868316822a242f38b39014e1bac59f8b3d168e19d40938b3f168e19d45a08a890bce1bac59c86770c6a21ac32c863f168a19840f8855f135e26d41da85790a89049e5a186770a4221ac0e183790c7e0c0c25384a907e626d430e81270b9e199410c82cb0ee21dfc39a83f70cb22d140f883af0a7d0fde1fb81f112be14fa3b1cb411672232434b88f30daa1c0c2d942199682086412288f08ec326dc5f289b48c632d1c4438219059e19b44d6415d967205c40ae86d08ba700dc5a08a890e92015401a8029004e00cc01c803700060b4431885d316751d7e383878b10e519de59e81c71716070231acb410b66232c47945d38dd62cf459f8b39168e2bc433a85d310b209fc14081f310d61ff432287f70c7e05b40d281c30c6a197c33085e5051a18e231ac5211685174e59f8b470cea2bc459e85d30ca61a2c31687fb05721f0413e45d38dd62cf431a85d305721b2a2e9cb3f168e19d43758b390ba62cfc57889730c5e18dc30d87f68ba719dc3aa85d30c420fcc31f4677967e2d1c57885c313660b3c0ba862d0ffa05b43dd842a8c6b2cfc5a386750cee21ac31a875f0c5e186e0bd861a8ebf2cfc5a38af10b8626cc4d682cf114a05d431b87fc8c631d2459f87b900662ce401a88470072000c1688b4715e22cec375869510c219d43ae87f70df61c0c16785c30c6218ba3aecb3f0ca61a2c3ff475b8e6e1cba3a1c9450e851d667c483071f151d3e5ce827e8e9300a401380550e5918ce15786328e8b117c2a447438e12289a396cb3d02d60abc0e3462b908e18aa395c2cf11222672394c3fd177a0fe21bfc37f16751bce75c8ecc8c2f1bcc30b471f9e4a0c1479346ed9f521bb2388cb4115122ce430a88cb11e624cc423869f0e220b3c5a2814b0e3e1a8436a46b38d662d02393c65f16820b3c2d9889111e62d14464871e8e4b2efc2a3472390022cfa390c45f0a811c7e1d283f88e23211c32f8b410bae224432c864f0e211c4e2bc85468e230b2c167876f03511bce59f8b470b822bc45078bfd0ffa0fe41fe81a512ee2ef44d8858516891bc65a1851d06ed185e5a386170ddf25b44bb83f88c7b18f47d946ed8c7a3ec233ec67d16891bae50f8b468dd3235447846db88b219fa36bc5590a911b362a48b9b0a7d0aa65a082a9056223ba365c281173209f235dcb39108e1a5436a46b79682099c13688ee8d3f211c34f46b39222242447946b18d5e1ae437d469f8eea06a63c081a90efd19863308b408d1b1dc4398877e8bcf05bc2f3468b836a06ac3be45e78bce0b3a31acb3f168e18d43dd85c08d071a0c59c46898d22191a343cb430a3a0de2342ca0b13e60fea341c5e9017a18ac30c45e79682179c15688ee8d03157c2a2467f8aee178a33ec3bf175e0f022f3c16f0bcd19ee16785b3118e221c47a467994e230445374677967a071c5c581c08cc73d6c2608f5c8cc3240c48788f28cbf2d044788bff11dd18f67d683091f5d185e5a38b3f15e2185c4d985c30c7917462e88b388c7f18fc59d4635967e2d1c3178af10c69194e0c0818d0ef919263e287c3059518be4ba862e8c8b2cec35a86c50df5190e5868b288c832d0449b8a8f11e518fe37a8be70ded18f631b85c10ffa069431cc175059d18de3df87bb0595186630c8b388c6b1fdc4d687bf0f76229416540bd9672211c34a86d28037006c05e463383fa09f22f4c9f30bd118c63b7861b82ee1dfa2e8c6150c36211c2e8462f92e60b2a0e3c1c7167918b659f880117ea1fe2315c8590c5307c413f4627926a24dc5a945d78bae2d0230dcb3905022cec42c86198da62f9c3684617968e26b445285de8c2b282c4f983fc82e705cc16745db8bb62cfa303cae915da2d4a2f6c495175e125a2f1c1eb0bc517a65008a0b168a0e941fd45e7851a0b3a2f2cb47136a302c4d7452f8a5e2d122f1c55b0a8d17864658a6e8bbf2d0c1bd8bb106ed177658e88d514dd0dee1bd8b428b130c242c445db8f7217022ecc8470eea17322e8c5d116722cec1fe869514161b4a2ebc8c70bab222c47845d1967227cc35086d28b9b17fc544877e8b970c8418d82c88b932d0c16785b3114624ba052c0a50cc22d122e3c4910932020c25e82cc8b8b2cf40b585190379170e4d682711365170659f8af10fed16fe0b584aa8b770b5c39a87710e5d16e60f282868383070459e45b79672028414980f28b6724e449982ce8b632d042fe893911e9166e5a389b30af6) (ReplayFast.packedGroup 6 0x2d2059c37f166a02ca4bec00105b525ee4cc8b448c77000c31d4979860a289a47cc8f9168123de47b8b40926324c45a1492f925e2d0a494c929168524ae4958b4292c30b5c0a443bd877a2d121dfc3bf16890f0e1e18b4487830f045a2476d85de1db207bc0f7167103be0778b3881e303c459c40f581ea2ce21b0c361168100c616880308387070c59e435f86be2d0218cc0050631060e17781828a5b0c1c29641bf837e2cf2043c003010d1d360b68b370e991cbe16b872e847f08fc59f424184822cfa11ec23d167d0b4e00382d28487090c59f437586ea2d0a1b4c36916810d9e1b38b4086c70d8c5a048ef91de2d02478c8f1168125561858b2291eb23d45a0437d86fa2d0a1b9c3731685254e4d98b46929726b45a346ff80122ca237dc6fb16751bf616a86468df31bfc59d46f58dea2cea37bc6fd1675181637b8b3a889f1be459d443d801216f2024c0490c0a2d021a8c44f087a3404681830d19c633a46698cbb06a110f621e894b12a610f465d835119aa32f421d871d073a10e418a8881086a314c5b48c5492a710f46678cd319760d424a5cccd19a632ec1a8493b9dca01547734937883627a41fe492d8f2e1612489cb390bfe1aea231c4630591017e02f82cc91032204633487590ea3e8a488c8751f4110f621e8cee873b0e74649471d8e3a3282479c8f31681212e0f7884a921f08ac5c3822e920b2d1420a841b1682225c4ce48ff82ae022411648fd9d2a0e2474b484b85aa0e9c425480d9b9620346e6442f968a0bcc10b8267085d23b677289c31dcd23ae5098b3a91c72d041b080b706c5236e00282cc91af381c1598e0491a337646ed8dcb1b9a36fc5d28db6918f3a5449d8e968fef1fdc59f436586ca2d02462c0ef1671230e0b584b291832d041b48b6706c922fe2c3854a917b2cfc121823b096601a427a46138c262cea45dca830fb922e65a1892f096222a45a3480f8b66203c16741c5838a2cf245bc3ff176a0fe245ac2ed0ad21242459c9bf13762d4a458c95b12be164a25ec2e9097a1252455cb3901ee2d9c0794403880e10b4201489f967e19d42e0489b8a3a062c272488991b217dc478486b8ee21ddc16542b385662cfc4358b3a910f081410182c8886f10dc59d88838cea1bd22f5c15b0a09111e5a08115023a23ba1bcc3cd13862d121acc37916850d5e3bc877b05950d0e22f84ef09210cee16885ea86572d044658a8111f10c3e74a83991d2d002e19d8883061e0d0c1a48d2906ae002c65d832b1986111c1868cd68017111c186835919b633c40058d0a91070c5c6a9433b9aca358c441833b1aa9220e1a48d2508fe132c228c3171aa10d262288883087a33c41a4835919b9220e683843d19da338a21ec34919b232ec1a8c311197d0d26188832b19890c4621e8883110e0d241a888810621221e1ce8c9491071c74651488191022cec631861318c922065a18b3d18ca01c4631487f9c26001c70a487d9c9a0014727487b9cb621ec72d83291cb921ee5a0887b1cb60ccc72e487b9686233c72e487996763c643758f1a90ef3dd415c8f7690eb3e7c2ae8f9c887f3efc1858fc086bb3f1c0048fc886b30cac664835d0e3a0d64653432b887e21d41ce832a90eb1c74652439d991e0e7459c80a3192121c65a388711c820c0c71f4871968638fc4548e40847708ec59f486f88ae171a433c16103960712426cdcb04c2373238ecc9d06fe327a38dccf719f21c7438d82ce90970264047481b968217fc4f9865e901f224447c480193fe27e45a947f59012201c2d947f385620b3a3f8ca9914fa29c23eeca73180629b23ebc6570fb11dae3b5879a8fab1a4c2f985ea8f8f25a432786468f8305b41bf87f504751ec6348869305951e7e4658a8114e11e7659f8b3b0cd21bdc0b887fc8f37237c47183fa898f3d6c2638f5c8f27047c16743a193262d121cdc3a107360b32048c2d50f260244047479380ca01a4114478b945628b4165476b919610545a0476996761be435c87678e0a0b3a3b2c4e909e62d4236cc6d916711d8e5bb822c8e93092c0a9822e8e5b237447082ca89eb12f425f82cc89d713ac27a8b508e4f2d0c1be87138dd62cea388c94912a20b3a36bcb4513322fec4cd46b996761be40a286f48d6309fc1448ba710751abe4ca8b448d1b156422f854a8cf7092c1214665849a0b3230ac0a101dd174e54088d314d914161148b7104590ae62828a8b1681081e0aa85ec82bb12fc0aa84968257193c36941278f2a1e445a941218f261e645a940298b4600a202bc69713c101564e889cb059d00e64698a3314d900de2b483ba806b2e240e140338cf62d02015cb3902ba18b409581450da100a60158029006600e401b8b41006a009c0938b3b040e1a0c59c862b1512185402b805500060b4459e85df0cee174c15c87110ca61a2c3468633167e048459f85d7168e2d1433a84590ab21fe40f88712824b26c45a341218596049409088008ba72ce45a086150ec61c9c394865916890dde1bb8b428ba336046cb42199b9609446e64207806e2d04544812700ae00ac01385df00aa00d4014802700662ce401c82070e5a2cfc59d82190ba619d45a34219807200dc015803316722d04093861500aa00a4013872d167e2cec2e88619017a21ac42c827f0f82086231aca1513c1174e59f8b3d0ba6194c345862d0572))) (q (q (ReplayFast.packedGroup 6 0x5340b3896086c70d8c5d68366828f051c0b886fa95631dbc33d4aaf967219643818596955b2104555c7751075203e4078b409553079414440a7814e2ce201acb3d006a0702231c775150629da230c46108c5185659c829f0c290aae15582c116a12a9e170897c8a2300ec0c48030893b2cf40e885110a5a12740e14aa5968a157c04c83ba954720ec0fe820190c22cfa0ffc20103fe0b2254fc55b03ea1502518cb39053e0254077416582ca2582517c46f08da0b22510c1cb039e0b324ebc0a1077526de5a082ed0a060d824dac77515121f724d9c5590a9526c61578297030e0a2245dc775117526be35186fc884b10945018b44935b0cdc19c82c8929328bc51882ca9133229444242f185e222645a0438992920e245a040f7967203dc5b980f09357027407949a79e7e3d42268cf351e2213424ceceeb1df9266e7608eda91af3b0476a48ad9d363ac221cc4391d0921fe7378e8490fb39bc745487b90fe21ea43bcdd11bc921d66e88dea90e3127c6dd486d9b4a36ea429cda51b81114e2298d96862f0c5c6b947b39ab235ca3afc3171ad91d5e6ac8d6c8eab1d544db8eec8eab1d4c4da8ed68ea71d4c4d98ec28ea7133c4d88eb2899f115446b8e9c88ab10e443e8e8688731d4c21c8455099e38da3a9c8711ce110e63a98439135e37f23a9c743135a379a3a1c50d1356374a286c49f134e36f224fc49f133a369a24fc45313363662229c449093e360a224c31708a635ba1e2c2d5002614341e2431788920c5c6ad430593fa0c143a14747909e001c3af44418dd61102344c9750c9a0b543d986710d110c2e429830b13fe2a5c5718b228c4b21b43ab462390da189230fca210c4516be57c87548b5b2c84456452996421d4a284cb210c3d0b1e58f874681870b1c06140538a52014a222c5af0889050e2d7814287af16b41eb42658b5a09920a0c5ad02810c4618889d6873b0c44674839d10ee33fa224c3110892142467547598eb221d24e4c9c910e9274e3ac89d2951f27244e94a8d9eae3d9a532cf591ec929667ab8f64947b3cec7a54a379e763d22513cf0909b928967708ef894473b8c77b4a1f9dc23bda50dceb91d9d28467488ea693f33a4c75349f79d263aa24fac4c91cf50f6e6f883da93e337cc1ed49ef9b9237724f3cdc71bb927966e48dde93c7367c6d8400b8016363a4edc00b1b19275e67484488623275c1888cc093af32f466a435d9f6e0d72265cfb506b911fe7db8fba88a33ed47dd4349869235da21ac3491ae9002e1a4800b1af10d4621a8d5c8693275c22884cb08fe0d441a48d2693af10d46b049d5886a357a1aecfb906b918f67d5863c90eb3e6c43a49d39f3221d2488cf97122127367ca89108eb33dcc3ac49c99ee21d62440cf6f110121e67b688808e3b3dac38e44dd9e2e1372269cf1509a51c7e789871f10f23c7a38fc71f1e5526de76989b59d7e26ce75789b19d32235e741887d90e239b2264ce3d0991131671d84c488d738e4235487b9c6a1152438c4cf10f621f471988711c8521f643e8e5090f721ec72f43db9c060f6a226ce01089910ee6ff843a90ff37ec21c44cf935e133c43f8df911ae382243fc87f1c2d26be6f189ad9b9e26ae6dc89a79b4626766ca899b9afe127e6b58453862e355a224ccfd07390c5e43b8317093e114c68f8cfb08910c5e18b8d4a90ef339c284ccbd19a10c5662a8314887f314c18a435d8a120d7421f8fc486bb0d747e645098a1221dc21f8fc290ef0d747e547598eb23e1c43b8f7c8eb31d647c8488191023e1443b8f7a91031d647c7471d8e3a3e0c43b8f788e3b1d647c644dd89ba21e479144dd8e3e3cba269c4d310f23c82269c71f1e59134626888791e39134638f8f288993132426888711c95134643e8e58899321ec73344c5898a13244388e48899321f472b44c590f63992235c46b098a21c472344c590fa3952235c87b1cc5115622a846b10e23912235c87d1ca5115643d8e6087b70f6c22a88d71c21115643f8e1e889b137422688d71c1d113643f8e1c8877134c21d88d71c1910ee43f8e1a8873134421c88d71c1510e643f8e18886b10d426483511a4611aa21ac3171a9d0e761ce84c508aa1134690439d862e353218ac43b0e3a0e7421c8315086a2202300c60100922ce24cccf0f082e3c32375c6eb16751f56435872d059618443ea4631842e18c20a4c2d7032e05940a4490585220564116464b88222412323c2d50c96191a32ac2d50caa191a047c2d5012a023a2f0ca890bc11c4e38989d707fd1f1e16b845d029e05223b1c2d50f8d1d2612581530ec61d223a2c5590e891d6e16887d48cf70b5c3ad4207897e081a0afcb3f02be19ea16dc00105c6116c16d464385ae06540b3814880130024321412b96721a6409545bd85aa1a222dccaf115e616fc59f4599852616e21eec6ab0f560f7228dc51b001210cc2cc85bc8dab2ce436a8bdd0b05265e13f8b930505150e2a38bc10a8526562a48ba10a85170e2e18b4681b30b6406c47ff8ffe2cfa3fdc7fb167d1ff63fe8b3e8ff31fe459f4873800e21ca1ddc3bb16892216000888493270c1c5564927924e2d0a2dac30b0b6903ce0798b388da71b4c59c46d18da22ce24c7c6d516711a3e16c868e931b266c5a24987936a2d1a4c2c9af168d26064db8b4692ff265c5a2442b82da10aa05ac37f166a) (ReplayFast.packedGroup 6 0x2c4f14a8f887e2a3a3acc43f0eb1274e21f89d2910310fc4404879887e21e251ecbc3147928de5e18a3689a7109426944dd884a3c2c26e4cab97863cda654cbc31e71329e34c869d05950bce504895485e30bc41798b44994b1a6434e83b699470b3427a82eb092532860ca81990591327e16684f505d2124a64ec16b048506860d081a3059129fe10c8dd894f329e453f8b5297ef138c7b44b6581ea2d94079497b92fe2fdc4bd4c9b8a32059c0de4c9981720b325f5c78717d61e0264bcdcb04be373264ac5ab162a265a649c323064e0b22648c66d0249323e14989968cfb2d14208867c991b33e43858cf69917169c28a4c8983360abc1424c878be63216428877e99070c545b58d6908a50e0e1c1838516a1320650789e098ff142c17e837c98fb028405186ae98f72ce40788b7101e9306660c8b468bdf182c2f7833a98ef056463b46159672011c20f861498f32cf4157816b038930a62b48c2898ef011c28181b298eb3a045a18ea31d4a31ce47e8e891cd239ca636c63d139a1bb46364c718ab607c42824bf18ff22fc43fb4b7995122de23dec7b50f7a31ae14985a3132d0f7e1ef803093b72a0453a400b96d6276c6388d67179631ac0054c71886a002a5e5cbbf1aa92f0e79884711e652dae68d815b1a3910fe5b58b3c862b0c54300843e93332f0c5e58b44884b3c3c7868c6f133210945a04c6f88422ce2636cfbd06b931ae1a88348964b2c945a246a58d4a19bc37e4c6980ce01940794279968217dc444827911e5319e0c9851709c931962d987110bbd318e13682ad130d017602e8029006129465298a51059d148e291851914dd31860cd819d14d9317e59d86a50cde1be255ccb3915722f3a091c12302120b2a62ec2ad04da26125a5cb4b167d316e5898a29159131665788af70a91315e165886b0e6a045a01dc03b0061254649c89510bbd046e088811b0c09315639a877e98a7042408386f498a31bec08786f4856b09cc15a4b4d967e19a45a64c4f8e0e1c245a94b27964e2ce2626cb4505e219743574bdd97ba173a625cb3b059e183c3b44c4996761c0c33486fa988f00a402d8030988b146427240d1892612440688b668b7b19bc2de4c43967221442ff861895172d0454588f2988317fc544886b035130fe1728a06987b23cc13c88f094172cf40358b3d0a4205ac0cc81bc940f0bfc4be4421940e282c2108b40940f281c5a24c3b9676183c61c403f807e00c261ccb3b0cea18fa61bc54d0a9530d614b8193050130ce3078b3a80fb06f403e89ac96f72d042d98b7b059d224e5a085b3059e224c47c4ba9975223e2618c38f059930be2bb854a9723139c5a84aed855e2e42004caed001130b65a38af10cea252a615c6631ec115962b285b4985302846064c279e9e3d7a612cd7b03c235f230bcdcb102237322b1cd690ead0e762b185b486232cfc2d987f50c2d0c36188830d0739308e02485ff01dd308674f8c1f9ce63a2260ecd7b0f1e35f260dc73b07df21441f7402f81e600bc0774bbf9af6074c6be4bb1968e2efc59f417f82fe2d1a257c4af176212ca60cc9c10cd6254a60bcf411e9d0bd65a282f116620bd260ac4510995304e6d08da8981b05641134c078ab6152a5dac86b17692f6e5198bda97ff372c4098dcc97f7056424b41a58ffa06943fb4009953600225faca8914d905be2e7816f0d5d2f6e445888497a3148c59e41fb86620cb416441f983f207ec1644bcf83da07bc164492b8c1e24aa5e6cf4d0cc629647a98f6116d12f2e71782f31c612dfe5bf8b46884b3c342128f0e978738bc1788e30977f19b44a981750ff92d9e25d8b66977b12ec147429b912e292a147c29b051e2d425dac7310e5d2ebe5788675113e06943fe4ba1900a2e825d4cbd711ed04de32882ca814b029432e80ee826333e467b8131026e0b325d3c72f05952e8e3c5879e9743202c5a94b9d9dba3bca5cdcef31e092e460cd827c971b01ac2884301860225f25c5c115021a18125bfcb7f171316144a94b85968616cc16788a312612dfe5a38be50cda2d225bec41107f52dee44988f4822f1dfc08b878496f321ac5364b759ea63d825b9c67516752db61bc82cc96d73dfc2918f8096d32a3c43c863d139a114437684ca96cf12e45a84b63822604743024b61914a2234515888496bf20241674b5d856e2d425adc3ff176e0fea5accb410bfa2d525abca8911e52d565448b4f91e62fdc47a42b5856a261a0b9cb47167619d44a985c302e61bea5a6c8090ff90cae5a085b3059e224c1954b4b901219b43fe4b49968e161416788a313012cde32686fc966b10441ff4b338bfa23cc08f8780965f17c419d43e7950a0f9a596c1d7034e1ffa595c6f917c6113a594cb411502225c08cc8f1023223e2395cb450a5e161432d872a964f17ec38286d8964b1614167889113192c8e59d87030cd61bea590c1f1163f157c2a04b1d89e2226a58bcb45112e2b943574b0b968217fc54a88f0960b19c437e450f8a1e1392580cb39140217fc57fcb390cba21443694afd90822b3441d4afb953229e453a4af982361df2120cb4109ee011c1b0423f847e2e241204af394660edc1ab833a94f707f44d8413b953229ec53a4139827604e45a8455d95aa15740f5854495df17d419d4ae7855e0a22566c7730ede0b2a55dc5f706752ae601d8614829b)) (q (ReplayFast.packedGroup 6 0x2abe59c86d917a62aba6c7cdf7054a37d21a4c3491ad235c25d3c69d15dd25264a48ba69b1b167c6c5c3a516f936263878715059d024e11380930451080615982890d9607941004d83914a184416543c18cea3142057c0a9015e0f0205fc0c7017e0f02292cb390a4a0b2217dc2fb12f9360642087208b7f15dc2df4d7f8d461a9c16541d183a207345a84d79945219245644d778c9e1bf26bacb47129630144c24d73859a199404f8d0780de33fc68380d897db29d45f68a6a9adf169c0cd82889adb221c23289608e9f1d3c1404417882e2d026b5c291179e09fa573c1e515cd359e43086950df5359615982af0ff92aae58a88610d2a2aaa6b1cb1506ae21846b0c6951075357e22b8f689abb284c6adc6eb07f90c0e1818b469ab30284113497792ee2d1a6abc89516d1352e0708d4a9aa7104c5a84d51852609fa36cc6d9167134660a58d188db3196438186d89a9f2cec50c8c389a9b08b45bb822e9a9721ac3ad4d499b96096c6e64d47968a0f045bb83c2974b2394473863693df020416649e593de27946e58dcd1b8636dc5d28db49a8b239c536414b931e052c3694d43852635060f88288995715ac56a8cde99531a8c35383b698ab05443214a3d823a044c37b4a3780760b4401882cb0092315226ec4dd147911ae26e8a36887710ec2354435886a36221a4c3491b1528f66548a3c8e3f32a47a344c98e3e3bac78144c5898a26642648e7c95ef131473c4859898a39da38fc71f1955134e78384d2835f18040d7457f968e2bdc2bf8b3e854b0a9442c8b388f5f1ebc3ba88411545348600a8d2096cb03a45b24d3f88ee11ec6764d3d85262f3c1414d3b8b4e0a4c0cd8ae6987f0cb41d18c3e9a1f256c68749d7968a15a44eb4c77853e31da64dc19719352ebe5d78b3e9a73116c61f4bdb91a62f6a5b0c8d316c129ee27782b90eea1f7250bc5a314f5230e3d58651135d05360c2814c911322245a045b78aee230a266cb39082216da1e2c00d07890b8623682e0898f3d6c7ae84c7099925ee4bd8b448013285c0044b4f969e2d021b1c36316811ece4ea87b2935726ac59c4bf197e22cfa69bc8e711ca0b2a69aca89187934ce44b8a8111e113fe3758a0f07fd13e627f84f916a134c65ad8b429a5f16842a04d2d8bf623da3b0c761168d34ae44b8b409a533c142694d278332349603580309a470a541458b509a4328bc5034d1f96822a242ff88f09a3b0acc13e4d1b968e256c57889529a27256c6894d19987a0b3a68bc5f30e4134561c1836895c72b8c4aa4d13876e343a688c1fd185d343e56c84678f4e3322232c46508ce0b224cacaf715e211644ca4d0d8c021dfa685c60111e12c2e44b8b0a884b109451b4d099cd639ca1e9c3d3168e23b45a2407180e22cf2683c06500d208aa455cb39013622aa682ceef1a0732ac780871e9a0335ec0f18d7c847f08fc59f4cff80ea01ec115406f80de01dc1154cfd9672165c5e986d885a707741694cfb90c220ea496cd7b1afa30744964cf58f6e1ed41654cf383720b3a672c37f0cea33921e9cee507a63b9a678c023004204c459c8c8d16752b7e56f8954977719d45a34b9b9dba2e6c2694b658f16223c4424b379686231c5a043979d2a2eec74b439387260e5c5a8499d933a13424b8c971168d233e50a869b93da27821d5c7a50ce62cda0c8c69b0c9a1e941d5418f831e0644164433396ca2ce2194c33306522d0c4678b40825f2d9c097813509e933be2ff88590efd33b627a8073844e01cc1164ceb967e36d44068dbf1ba932162ff8c8490cf219c59e4ce98082339e0e781b28ccb092c3324ce581b2093459f4ce1874a157c2a54cdf8aee07ac2a14cdd967e31440d2817299b72cfc33987bf0b8133664b5896f05950eae4b786730df90b861d582e10636281a437c56905d621ba5c8c4ed172123466ed88d11b6a36fa662c61717fe0b3a266c4cd16a118e60d287fd0c7204922c4ccc50b11335e2778b4099ab32a47a24a91908a2a444aa4bab97560efa669c659059d334628c84aa8d5b146425946ab8d5a1aac1654ccb8f7233265788ac8814f21843fb40a38146029a663c003059933164e18b46998705441134cc195ae2b2265fc29f044d32f65448a76914f229c25a4cb98c5e2b2265bce7f16863a7c75088c71cd621fa61ac41107522d6a08cc8f902320ab41674be181de01bc078450f8b4e30d2273c4e70a1d1d9e3818766889f2cec2278be10ded0206113808104551c863a08a830efd184e2ac872080e301c43098b42996b13bc45a48a980ee01bc112430391520c0c5a14cb3861a338a658c55b185d32be2958b7c97bb1a9c3b9861115752f362af83ba94132cf40b081cb038527f64fe8a0916a52f0e5a28ad918992da65a28bdd12fd10fe21f8bcc944f10fc5b449c9887e2722212c425144d13465e1842509a11c7621f871c8e3f109438f49d596d6275243dc99910f511ae4cc846a8e872dac18a87431bd513164cc84c493eb26644fa443596d610d21a8cb6b06a10c5e18a8b6b062d0d265b583488ea70c544cc8b6b0ea63b5222acb6b13320c5422a4439862a2dac4cc843890e32dac18a88708a1b2dac18a850c899f0c545b58999099e3ac23afc31516d61d7a656c31516d61d0c6f2445396d60c54229444996d60c54224430d96d60c54186449f96d60c5424f8dc093c7) (ReplayFast.packedGroup 6 0x21b26d9c6691b653a9e38e8e0d92221bb2456ce0d11593a7673a8e889d373a7c71f8ec4871f3a541c78e969c832b547204e2f9b3e00146624de99b5636d46758dbf1c5d345656a8ac890e337a421d4565999a2ce459d8ce3191a21c22abcb410aae354c2b2455796820c7468a42a18542155a610cc211c7d3a662328c0696eb156c0ac850308ca1242513ca5919aa2dd45134cbb8b6632ea749c5fb11e53a4644b8ad502dd3a2e5b5828e867735fc165861106753a1e3ba8cbc9ce3225c5408e70884f142430442d385a61e0a151c2a3084e155a742c9e911aa2782741c58707f139f616588c38ce2230a21cc43908aa22b473dc8fd1cd139e62b78e778aa2151a738c73f149539be43f88ac9cdb17dc3bf47a38f461e941654e67938225ea1b0cb41082a0d82045c27d011609fa732c6370b79398e59d8a190cea1bea4b0c15112c139862fc87050da9397e3ea82ca997b232c65e4e5d8c9e21aa555c7b915551f5616887d49cb717fc54481a899a72d1c50c8cd29cb31bac50983f89caf0a9c14582849cab1d9c36a4e53912e0e82648cb4713823242339c7b70ce539460f987b9052209fa610ce8116862d0473588fd1841393e21089ed07f53936443853e911f1cb444746738ce635da725c5850cb21b5a44cc42113da0ff2447c88f14562262724c88f11312c5e32e8b169c8f180c722ca01112e23c2644c1e5191126663ac891113311bfe50e86fe9c67255c7194c4b9892312a721c64f0b79390644b86ae9c3b355c2974e1b911e1aba6d9c10302021d9c37c8bd91891367e6e58d931b992f8e5f186f89b2334dc6c7ca1313c12c7e1d28b1e99772d3c2fd880e986f0b64167416382c6060a60acb13119f237c4674b6b8ade30da498c4391159154e5a1855317b224c24e6c61115dd24f63d285bc8a9b24f416745498a9a15b42a449998c7a1bb460a4755939a1bb2268c54d0ade151a18ace1b197636446c784d113320c545b587551df9320e6c88cbb190510fe70e843e944f387451348ad9c3622b23a1ccbb1b221d0a50dce1b14351bce70d86f2862f32ec18b47539c3632ec6c88d8f0ea510e665d8d91087121c665d8d9110e1143665d8d910a191d7e65d875e995b32ec6c88cac88a732ec6c88452889332ec224430d99760c322e8cd910ba1127e6c88cbb093d278e6c889e2801736440058d9f1b6518f670e863c8ddb38743764e3f9c363ad26cecd911b39366e6c88d9a9c7b386c75b4b1794022c5a719c8df1c6515e62bc86fa9c772d0c50c860f170938e65a18a190c22249a5cfc549173e150271bc6950ece1b7268acd531a292d7e4038b5e829f053c4b04e3582b2156c2484e3393da2c6c3508c8098db2c6c350883a899f2cec34a8a191646312a120cb41082a090222acd911c3632ec22a88ad1c3e133a4e9ce1d13a631b2718c2191b6938be6eb8da110d938b6541877514d938ae6c88cbb0ebe17445e584529c53095c5a84e278c162cba43ac87508750b765a082cd0a160b741b34e25950228a453640c7818e02241664e2390c21e84556435f9682140c1af4e2182b236f270fce7f072e3a0270ecfa50afe3e9a70dceab1c363aac5a3895f1d59386e5a283a91d5938666e288d09c2f05b42bf84ae8b2f165c5ea85829c2b1a5459d44479682111c08e8c0111ed364e12f825b059936466c881f31b2529fe59f8db71b8629fa709c559074a1502708c41507f52f1e2cf83a50c250e2674a83891d2d2e1e5e3853e892b12645c384949c1f1994487474999aa3d4a1a1c2ed068508be3a4822e9c1b21fc43bc87710f5382e46b899c845f1994166809f045d08b62ad822c977310045dc83fe98132d1c0928c09130938261da83f8829305440a44e079686147419783729c0b32ec59d8ce3191a1122659ccbb196536c66d58dbf1b61380e42c8e8c9c032d14500865d074137fe2ac845f0c262e7c2a44bfb89e22fea6fec8d311b20b2a5e3cbc70a8937ee3d487ab059509562858255070537e60ab822896e71bac2f28b73168d37de0cd8ae69beb18dc3248555167d35462d18d508c8728bc3214df38ef21cba6f8c197033e161a205c42d08160ff225ec2e9097a2e1c24c4d538812354a1cdce9507363a5a6f5c43b1baa37a26f3c085059937966818f409bc707941434075877601d41e14ddf968a19746ef416982d21f1a21dcd8f087521ee6c7887a889b363c22649f19b1e27c21edcd8f07b511566c784548873363c21c44cf9b1e133a5e2c56902b2123c5e284909bbf2d1456c86ae9bbb2b2c62748cf8d2e233a3cdc8cb16820e94206879a8aab0abc13e454f8a9e15540e845b58aaa16d207bcb39008203da664c96d199112de0b584b69bb701c40de4dd385222b9a6e8cb39140217fc3694dcf82b20a445e78099044d372634a88431075371e0ab84bf092d304e6ec88d1101a304a6e0ca2d117536f62b482269b7735ec3cb8d7c9b732d1c45189bd0ec1250e74a89431d2d36c610c8dd499e7045c67987848aaf155c2da4da79d2a3a5c1878c3097af1e1c5eb87849b4b03fc0818b2499a730645a4452f8a5e2d12455c005059d01be03788aa8a5f334c2974d57968a26f46ab424f849e09245a84da382da3342333c0170022161a323c6670c8d366674a87111d2d365e0b68b3d0a4212aa6cac52116852f4e29085be8b8b2cf4157819b0b89)))) (q (q (ReplayFast.packedGroup 6 0x37c42728f3b16750d4e1a98b391676273459f859f03d6156c6174f3b86a62ce44e68b3f0a3a11e42db4a5b968217fc5448dfd11e10d4e234835316820cbc2cf851d175a066c272453b8b3e117c5d684e5033e065c2c5435386a6091c5a38f0d16750d4e1a9853b065e167c28e8df114b62cfc3dc8b4715e2139429a8479095e05b40538b3a9e7328a46654a5b86a614ec6f8832f0b3e147427284790b6d0d4e2cf832f168e091c17883f90dd62cec49e8b3f15e21ee433a8861034a30642e182cf0bfa2d8c5ad8353140623dc52d88ee848f256c5a34245848e091453a4dd59baa11321adc8111156364a19fc33f06b60fea748c8591d21109e21383f48e671d2c39989489e6f03f439f8ef89e6b2a044658a749e672ce42fd8705131d3bae1ab8a2d0f1604a659d88611dd5042609481090f153cc6023841501e13cbe33a87fc9e5b2c546894f2b854a263a794cbcf1add38066028e009e4f3a8c50d4565999a2ce459d8ce30aca3234792c877101a373a791c8c71cd534ae69588f09e43225c47d4f1f968639fc4638e6e9e3b369c16c8d989e372d0450085f50cbd25f61028203110e324c4be4f198ab607c42a04f138cea254a297cf130a5d3c5e50c8db89e2b2d0c74088fd1d3d281e1968a069e2722445b4449b89e205642b4849a9bbf33140018d9e8cd328046ef447f8cd21c8a1aec47f06b93c4646a8b1b14dd3c3e4598bfd92a62ff40924c6d908631b2786cb1b0d523032785c8871add3c2616b89ac9e0f07ac6704e6795ca399a782c44d0989399e32d8e6682df05bc08c85ce8c6b1aa431a44d39dde134a6f1c2af1bc53c0e57b8e8c9e033bc42694ec19d82366277fc1b5059d2f965f287229d871964761499f8cb227044cf4efd82960b3a43ece81168639d443e8e891cd223f465d424196820c941204ef98f422d7c3ec44cb8ad62b542a0445188a2132a77bc6eb07f11abe32786ae9ddb33ac4384cf799f2362467b4eeb967619d450c8c53067532465fe8c909dd3196c336868e8d032c7c5e486809dc72f242a0444b88e2384a061c4410186112a765c5110b1534ee5158d3a9d930c343ab4e919d1a39de7518d9a9ccb0ec41d98eb49cc3161c2c94681874a1a0238ecf431e9e3d8c43c875908a21c742654e49808e10540774e418abe02841154e3f967636245af860f0c0938f62b68e769c1b28b43da87330e9637ca6e4c7a11b911c76706871d0cc63d7a714ce6910f936566d08da910a636526fac8a512cd21fe76f8ef28dff2bd437f487d90fa32ec71f88c71d0221fa6f7cf5f0dd9337e22c855b19bd373e6d0850d10ee38c443d4db397be263212ac56d0aa2150a129c25504a60e0a447c779111e0d5a34cc10101f614ba339c6990ce521366e58dcd109a38a262dcaf118b5149e1708527059135b65898ba51991281e1d88a069aa3005c0098d6c98ab36cc59d4aab81d2037473246438406004c32149f1802a00346e749cd908e2aaa466c8cd0d26273222ec1f11aa107b622e81ed18a913164f884c487b70f6c26249f593e227d231ec3db13e911fe31e847e88a318f42284a1b9c7a286a6cece3d1d95366e71e8ec8886b10d46ce434986923672226cdef0899361e6c38d9a9af32c546bc4b97972e2d026d2c1f31be92a8e0f98aa29acf39045a24c159cc22ce24b1c9631829352e7488b449a7725647244d21820a369264dcd67167530fe06e8d4a96cb03845b24b1780223482437c023003e21ba4b2c457031613c4622493d83ca34ea352c9650d490a8628382a08c9b193449e4597962e2d12223c5971671045608a8446835f056c0d7445b88b630fa5eec8cd17b92f6e64d8b3c92cf259c5ed442982b610a21f9c07107e510c61818430922324446f440c780f6031a6d8cdb11bd13b864f48c809d7307dc04a8226826333e467b8eb902613b6e1d2841116b5029e59f8675014d3b5e2ad854085f30be44be4dd38af635d256fc86118a128165028ade995b061c6e9418983120614164487b995a21ea109cb3f03d6084c1214ed58f4220ea769c23b00d2090a767cdd510e924464888db08e873b4476c43ed874a0fb221dc7430875300647b8c0111dd3b361968b429d0b156c23285409bc70a446f14c0d94263a125f1c66b0d1d1da659d876717c61da2542c55b181921565008a8510a93b0e4e0898c9d431744429485590aa2b8a02bcb1311aa284c02b499990f21c744cc4d9193da1a5c6c84e3f9d4238fa75fcb39008e0a5c078443f99aa10fa488cebf1ba90bce5818a8510aa0bca376c7590e3a18f4488847f0dda0d725c1c4991706124a760c2ef1b4d3afe4068db69d7300146c44eb78e3610e275ac18f04fd3ace0fe85a3170d3ac638f8f5287eb01c41fa49439cd62d045a18e8111fa39ba2a6ce951d2e250c2a64eaf8c1e113a65bc31d16850a1e15782a5050d0e5e71f8397196d3a7e7448cba94d729ac53782b91d3d3ab65e782888ac3158425d84929b2b37a410c8dd493b72c545e88a2913b6232c6ca4ded826604ba0c1c25b0305163651986371c860eda209cded08990a862c68413054108b60ac822c9b2b365459e4d859b0a366a535ca6f181e29aa74fc4591c691a9632886a499773a7c71f47a583ea07dc16446a58f4a1a925cbca01197529d65388bef14e908f65cb823c970308a45c0822a9d5717446d54ea98ba2) (q (ReplayFast.packedGroup 6 0x16dc59f40d58526118a066c51d08be066c27284ef1682121c0f88b1d0ab634bc2a383b5168e0a8c5e384cb03360a4c28280cd08160a2406a82a71721132e59c85ff1aae0f7a231c2471592156c22f851d168e332c2dc857b167e0bf479d814903d630bc0f38e6d0b0d0a8e4ab84e51e1a335a0eec55b08be15243668b5b0b0215cc15182571721067e2ad845f0a3a2b545238e8b0b3e0a942ad845f0a3a067c22f851d09de13940f88df10995067e0cf86a303e22d1c265895d0ce219546f88227090e13920cfcb41033e2d1c4ab8f0c833f211c59c845f163a20fc1528ad50ab602a4003851d032e19fc5038b3f0816067c62284871d720b2403582d1168e19d45a08a4715b600c4300878308c611f422f8ab102da12cc0e1856d0ae60772231c5671bfa34ac2318983143a2bd44a94e8b833616840f88d2f09ca2c742a383b509de121c3bf8b47168217fc7868b391a86141420580d5054e03345c841dd83ba2e420cfc45f033e37c45854e7d90c23b5273cc6a91c45374e5098172965b21843dc8d36960f2ce414f8e4895271bcc50f4a05952628120fac381070e07d2180cb470b0e0b2436683011ba505ce6288172872319941c8824e8393062c51081c883af075c5f28b2c909321245834e6d9be20172231cb41152a225c2318d2b11ea0af44004e55983a36ec1674b5d90821d043c24253854e2d720fac1f504a52cce32d8ef890fb0c0c393438f96662d02187ccbb10fa0e3c1878d9f10ed374642d88b2962f2c5c585494f968e2cec33a894e98cb2b6439540a9963602a217ac9bf05e92c2e3d28ed6930f2d045008b0b168102a659d8b150151253e6ba894f19b902a6234832f0b4a02a428e84ef033613922f5cb3f19ea029a1efcb390d2a211c0d48dd081530cbc2d28b4115121dd458e80a91672211c34a8a010bfe305455781a9059e299c61e43459116253c44240a9865e169458e8b41151202a43ba80070ab60d14533882319be0f7c37582d287bf0cbc2d28b11161237c42ad8b1d168e2d045448775167e19d40f885430af6254c4df82f5035218040cb83df0b0d0b4e6f8855b065e2c745a08a89032e161c035805d006224dc30088f1169e1dfc0d4889718ca056c24982ab85b213d208fcdf1168e0cbc28e81970b0e01ac02e80310c022d3c3c081a918c6047c167858505b22ec44c384f50af60c0c25a40db8a3a0cbc6f884e509da139c2ad8b1d029207ac2f18e790aea161c03580310816180412782ab172208ac2f580db05a537967778de5114d0d165a38b41065e16941fc86cd173e1504375857b167e07cc05388610cea06944c6834512a61a8c353881f111616141658177022d343616b87370b0e01ac2888d0d006102a61da80a8990f321c165408d811a070a6e8cb39108e3952151c0ed1ba1079e33282a3059905260f381488def1bdc5f486049ba3039c1124db3940217fc32f4d6196ce12c269bc8471ac11ab60b586ac984f066c6134d07860635d2613c5a709c92fce0ec82cc97bf018c1bb4b0793fe2c1a17ac9bb0b0a17f417a41d583aa2d42583cb0715a2255228dcb411402296a115cb51049e0a7411542c18afa0b0428d4ba990821d04736847893872d1c59f87b915e2029c0b6895b0dd630b418184b0931b1bac66e494f86062f4a453cf4d0cc6309a3fcc72b0b0a36ca3b2cb41168e0ed43b282d10c86161a3b2cb3f0f42230c6fe8479110a0c0c45384b10af605b4053453b876a230c23c82d70b0e01ac51b448583360abc0fe84e71d1635ba23cc5671cf90d4e5d48b40861705b40de41f584ba09641664007800e2cea0a6c1f502990bde2b18bcb1b090bd6093878082731fe43fd8bf3167d038e0fb808e800f167c1a980070152156c1da845f16721a544238c1505e214741978df1163a2d1c272877505722eb45a08dd1140217fc4898e5b11de23c42f3876704da299c0bf8aa30af6151a054c55b08be167c0f8854081272c6c69b89e0800f1474197859f08be1d946f884e508f2024c09c876506a6218400340938b6e2cfa003c32f0b3e2d1c33a851d08be37c4272848508f213b429d8b411512139c1da855b05e216dc0cb858700d600c42058601000e37c422f81970b0e01ac19783b10062017428e859f09ca11e42db8485076a0ecc1d2853b1682156c17881f30a661ab425a8f3b02da0c0c05482cd0e460bd404d825f05ee006c0498b4713861624185832f081604b40718d0717210c2e06c80b281271d8437583fd126e03b42e7898d17be0892003c2550a8615ec2b98b51000e3cfc0b684b1060635d409286eb143228741fe893706ee039c47788f1129e024c533830b11653cfe3fc8bf11b47095c2824d0788660ff23b2c55b08be167c1a981f10a811bc65c5811b0f0513a6444878a86ab2d1c6ba80a70606368a1a2c95316822d1c0d2858516b617f45b1841b11dd02de05480b706b10a8e04d8d06827311a45a389571e8e167c197841505461aa45a38a131e7e19d44308c9d06a607c412a819b05260a2462286fb054e0adc1a2835509d21d9409c842d18f638cc3784f479e1a2d027a2c1a703ae1fe279fc93d167d327603886f492c32cfc2bb816b047512de2bb84b689e72cfc2bb8c9c854713cc15145638f66158c6c3488390c2220a0cbc19703ea059c4b04f3b82c212fc257435388d2167c197851d06a6) (ReplayFast.packedGroup 6 0x2d1a2c1c6d50b06263c051841b077505960f2819502a2059243ac90111f521ce149855f03e23562040c1f10abe02020d6c1b9035a0e7a3f1c95310fa04923a9c9c7139e2d4a0cfc19f15e214fa18ac753133a0c544768ebc832f065c16645c7859a0ba42e3449f893e21c22b8cb47141e1d8211fc37f0ae21f643f1823e907f3bc4681438b8f5a3302127c38b049d1ba60a585b288470a9461143d99682225c5a08a810dd10d16211834483cf079c4a283d88b970b242e587c5994234923b2cb4517560ef217bc9d5167a35a46b882f680db36a453f8dc518250196032806d07791cb60ec8b3c8dcf0ca446a87288dbf1bac50983fe882f280c20b4163859a19940b146558e5a0cea31cc0df0e6515ee194831d1c4a2d0224fccb313aa35c46c28dab093e24441694549950629b229dc55b08b2150229bcb3f10c22eba29aca01133d146e501841102dd04de39c81368a0324e469644d19b6e21ea06dc09501b5132e59c8a01025512fe22b84f517f512ce7348f1e890b05b40e2447d967219640bc441b883631ba23dc46919a111de5a38a131e2510ee6bd8d7d167a30945f9427984f20b3a02bc9f312da015a1cec1f3191d0e260f0878086ab07e42aa43458a020e72180c5a116410b4e65989d51ae236143ab85d11b2a3684286843b1c6221d2160c4f118cd0a8e59d8b47033e15dc59f867502e50a763758b22851f37f45b282ca848f2d1c0d28b88800f0cbc003422b90b621ca0f3cba1128e0f620eec6a91cf9065e27a82fd096905e659c8a010bfe1b420a4c157097e124a08fc3b71d0d03b64648ee081b7056465f408d8bfe1e02003c08d1672211c003845f0a3a167c3ba8b1d0336139415c84ef168217fc5008e5b0bb204ac0bc851b1bfa222c448838f194e3bf2046c08d167503561cc8c30811b147406a808d0336001c0f9845f0a3a167c27280db0f421eb408f8b3e81b7147422f819b0b3e13942778b4109da0ae427380d507620ecc3ba83b5000e07cc2ad819702920b24168840b01da036c2f184d116e215d411541978a3a117c0cd859f09ca001c0f98b3f0f72350c20582a7056e38f45c8411f8b6e15dc23b854681db1f0c3e28ac71b4a37f41a240e7914a33d206ac55b000e07cc22f859f0a82152c3dc8577167d03364ab8d8e81531cec77c40079676001c2cf845f0a3a066c1518b46811b167c22f8df105462d1a003c45f015214742cf8775163a066c272808d000e2cea046cb3b09de2d0459c8a01108e17fc15c859f08be244c69b869507be1b8437288611546224459f88ef168e22c46314007800e117c2cf819b09ce14743ba80a9011a210471187af167e1ac420585b705822ef2046c45f000e2d1c28e859f033613940cb829303e2102c046858700ba34fc2db8b3f10c2350c15382b7172209542b6847a811b156c2cf845f07f215046038c2f0dd6091c0cf8b3f10c2253a003c59f0eea023442086a30d4e2d1c28e845f033613942778b41057203341da853b11a6001c0fe85b70aee0d1423b83b70a8d001e28e845f0b3e066c27284ef16822d1c3ba80070572023442086a7019a14ec4698be9163a2cfc33a83b50b3e117c08f86eb05a50336003845f140e02a42cf8775011a210420586a30d4e2d1c28e819b09ca13bc5a082b909ce0fe45ad84330836121459f8d130a922e4414782a71ade221c0358a370062234c4458d0a811b023406a40ad86ee02b41b9408d800e066c353859f0816023428e845f09ca13bc7348b1d1aaa0d441a4800b0d2a333c65985631b5e27946d08da91b8a23444fa855b1b1a3aec5f48b4711da3b445a08efb019a3cf40548f4d0cc6065c2c3806b00ba00c40ee86eb0dce286436f83fd19c63a041b98cf901da039c18182fd1906367c6ca844d10b23a344fb86f3143e109452c829d0a7a14d469f808103ce11ea14ece810cc63d342ad8ed11f2619fc6da886d10ea39cc63a8e891b363b747798d2919aa3d4c7b089d31102229c7a08d031dde3b647628cbb1d2e0e244a881f10c72067c2a341dd8ab6167c205851d08be066c27284ed09ce077429e8535053a0b0412783550b6d0a761808b4683bb117c0cb85870336017400386a70b3e102c046851d09ca07c45a3845f0cfe2cfc33a855b0a8e38f40cf85731722029c4a5829d02da0c0c0ee447b896605b444f435588f614120eecd3f096103562cf83f908661bac003819b0d4e102c046855b17d22d1c28e845f09ca1dd406a81dd168e07ac29b830083bb301c617856d167e270c5c8867508f6368c2c040d588be167c1fc86eb0ab6102c5a3851d09ca0ae458e86cd173e2c5c0cf8b3f00d600c433a81dd034a254c0ad80d486032cfc578867506a902362ad8b470a3a117c2cf84e5076a256c4ac8e09153e1b342a08b9f0dd610cc0cf81f7167e17ac33a816d060215240358b91011a06f206ac6f10b0903363ba859f019a1d0422f851d15062c7406a8b39190a2d04277819b09c9035659d851d08be03340cd84e509de2d045a38b1d150603545158a2d17510356066819b1082147422f8a8309ca13bc5a08897090e120c23e8b47015207c449e8b3f1a1e15046868764819b167c59d80d5147628e451480cc81ab2a0c06a44638606245c1b9430b85660c2a06ac0d51675067e2bd8b4681ab167c0cf845f015214740cd84e508fa033406a8b39165a))) (q (q (ReplayFast.packedGroup 6 0x3444e68b3a81a325b47b485a70196028c2ff895b168a25dc13682d7167602845bb8099135a1ca41fd868501ae101c1dc8619054a2cf415389970416115c068426d92e625d40a382b30bfe2a2403389a9134a37f40f0826d05822cea1cec5a71ed10c2617780d485831ec437d426d967607a61598767167a0abc5d741e184ce09b447a414796763da42d389cd167a066c36540cb92e625d44358067135226944ad8c0b12ee3da40a389730582256c5a281e105e225cc4ba886b00ce26a4181896d12ee2cec5448a350f7617fc7b489cd0b4e07a42e6872f167a1ad40b6819b0cbe23c422b85190d962d0c1948d97188a12c415b82a70806032c5c842c18f622cea0a3c2c10f7628d44e385a716762a243dd85ff1ed227340f483090b9a33bc1598b3d19121ff40a386f10c8a1872184c6cb03362cf2160c5ff151221ac1658b3b119a2d0c1608f690b4e0cbc34242c194b61adc217889d0b5a10c2140c25f121d0846624864518820b3a0f4c7bb02ee2cf40cd89ce83c317fc544897300ce26a44d2895b12ee3da459d87b1139a2cf40cd85a70f760c0c5a285690d960eec15982b7128a0a9c207841b080e18fc0b686611686115c28b8d6083571cd464240c7818e08920bdc69d15de17d4359417592ea25cc399862e823f01243bf40bf9ed213845fb8b7c815f2d14208809710320ccc1df80791931019e0338b3c8157115c2d3832f0581019e140862f05ae25d41db89730c6e3da42d3895b168a302c4bb819b04220ca419783370672135426d8325135a2d0c5a080671ed208441928b41065e2d0c140862f05ae26b426d8329033614644b986370b4e256c5a28c0b12ee0c240b6817b0e9605dc30f80ab0fea16cc6b2848505b206f40168071015e0b647b488510b9a1f5c2b58ad7097d02be59c8411012e13fc4938a55015e3da419c8337052e3c2a057c0af059a1cb43c284230f0502ae7b4851903360844194896d065e0c240b682810c5e187c0bb89730c6e169c4ad8b45181625dc05588091aca06f4038892f0dd62cd459c885115661f5a055cf6904220cbc5a1832901563da428c819b04220ca41978325061205b4140862f0e96187c5a182d7135a25cc31b8c0b00e206f46b28c3316762d7c50c855314aa26145a0895b168a302c4bb89cb051a254408c841b17aa156440b40ab925e286459d4067979e212c04c886b06fe019c05f816d02d61cbc4a285c10ff6056c1ce86cb035607a459c8b1510c6157c114867b023e20544098491153227f405540bf968a212c1bf8f6910d62d045a1819b0a3218dc05f8003003e00b44a2879d02ee01c40e18a2100b207842668a89073d02fe5a2884b06fe3da42d38bcf10d602645a0819b0a3218dc05f8b4501322f3c20882930abe02bc4f740bf967202fc7b485a710d6066c28c83b70c6e2d1443787330cf62d04540837f02ee02bc20d832b10ce359459d817514322612433c6cb05120a442ec40bf859a2a242ff80bf128a2cec0bb89cd1ad633bc13f40bf838a1b2c433872d108e1e02055c5b305e20d4a033c84b06fe2d0c7b485a705b202ac0338b3b099a28642f280bf0566218436540bf96862cec50c8b411ed206946a78c3b0b6638ec1678a55051a25445ea88f8815f02fc05784b090332d1420880970775205e1df80971671187e33a8b3a86130a043178975076e25cc31b85ba8423256c5a2897712da3da42d38b7d1672066c28c82810c5e25cc31b8c0b19161ca41fd8b410dd6103c20d840713a60acc15b82a7055e30e459d889f175e01c433a816d02f605dc6b281c304223da42d389648423173454485ff04222144378839f03c62d4418482610c3e1bac0ba89848c3f0b3c40b8c3d1032232c30f49d39ed2169c59c819b1676273436549cf928a1b2a4e3c74b1769270e04f8228890b31e424287fa86572d042d988cb1d260caa4cfc09f044912962528492929f2f5447a461f8c3e0fca1c4c1cf0711251e46c8357174d0e761498f2885030b4406f8f690b4e25d46058973167619d41408329065e0cdc1928b431c722d043088a1914c22cf449788cd025224e459c839d0f3a34f2140cf690b4e1bbc59d897301be256c5a2897712da3da42d38b7d16721ec433a8c0b0dd6251c5308a5514be2dcc4a78b410bea2bbc713895113863da459d895b168a25dc4b685a716fa2ce44b980df0f62251c5308a5f12ea253c5a08b3d03362bbc03885c50bea0a044cf8e51175d0a065a28f6914c2297c4a78b411ed22cec5a285a716fa037c59c87b10bea2bbc4e68281167a01c42e28baf188207cc152899693870b3c4cf8b228f3b2cec5a18a1905660abc3ce81a50b91267e430828092a3317414688f485032cf40cd8b390b4e0acc37182810d0a3caa4a7cc8b1ed1251e59d894f128e25cc4ba886a928f1bac59d895b168a25dc4b68f690b4e2df459c89471ed2169c4b28b3c928f27344a8895b12ee25b45a28f690b4e2df459d897301be2ce43d885f3139a19d416882b318721bec0858b3d0336322c4bb894692a33da42d38b3d03361b2a4a7cb4311c238e24a3cb41151234e45e7868504fe30f41528e5b0ecd251615982af0b811c4616787111d25245e5a2855f074a0eea488c9571e1900b60e2802d037923461858881971e06fa43eca291c590b6e17f82da84e309c4156892890f71dd45fa46d5853a) (ReplayFast.packedGroup 6 0x35545ca8d7c827b2cec59c870b027904fe59d8b390e1604fa025cb391682180c025404d96722d043018b3100990fc659c804907e102fe05f8b408a37105428d417b82f62d02057c0af16711c965158eea8a5f2d14500852e8e271fe45a2471192ae364237fc7b91ac51bde0f58cb0828f11a40a3465586ae1952377c0e5138d127e00887c488a7114c24f430f861e2d0a274cc0f09d11ba60828f368d7f2f0473246bb92ae303234fc96d18b51a665728e7085b303ac16c4211941e0842343c0dd128d15ee197857a8a0314045a041d7834e075a076c95701d91a167988b388cf7220c59d46739c922ce2334cec31689190e3348b448c47399c5a2461f90c2372230ec1030d3117d60078d508bdb2f4454e45c18e4a14fa16dc31b05b516b659f8be50ffd154e54b884888c71bac23145158dee2cea287c331171913fe42b8a0486b7204c1ad42f395a60bca270c8690dfd137e4ae867289b7257446144d5801e190a25fc41b0e2503de07b8ee4896b007c00c843a89370094010843a890b11642db412982520b2a222c2b310c208ea21fcf3d087d10c602480ee885f07e4576432d865a0cc40fc832d03f6063c0b444239c522d021dcc8ed1d7a235a1cec2ef12750df65678ddc86f72f445394345838a00b46f3433396860dec5b7837c86130a944238282860b27145068304858326b46c640c788be2c72027cf69009e2cfc0638b3d0b4e32b2097ca890bfe1a7a065c357059637f46bf8aba818f031c5a08a8905823da4097896d065e256c5a289770b4e032c59d8b390bfe1a7c5a08b390bfe211c34a8a8912ea25cc1ab8b15181625dc37786850dd61aec05e8f330bce02fc3b387c30d6e20ec370898485832cf402782c1167d0b664358a8903550b061578f690336169c365412f967a013c59f812f055e3da40cd85a70d950aae49c863a853b21045a0841b08222ce40d585ff194e1ba4479426d881e101c0e842118dd62ee2105c2eb170504be4ba8973009e2cfc59e816b018e256c7b4812f0a32082c7b48b3d1686031c5a0812f009e2cfc59d8bdd0c5e1cdc2ec893d1671082e1058b41167e2cf40b582af16762d0c7b48457168a15a459e851915120d5c4658a190422176442385ff1882066c0ad8781071206f4396879700e2328c16c85c884232cfc7b48b3d127a2ce2105c2af03360712097c291167a013c59f8f69031604ba0f4c24d133d05d622b82cd09ea0bac24d41478b3e15dc783412f8b4e2b9a07bcee707a62db206bcccf1672338c59d85d1190635ec6be8c1d0e5a04c2065c5a716f9031e4b68f6912b62d144bb8c8a80cf2d1417689d6809f3da42d3896d1ed2013c5a0895b168a25dc28a404f809e0a4403340bf96720b2c6fe87b10bea30f43b3898e80cf25d44b980cb06ae3da44bb895b168a25b4645804f0326169c06380bf1502019c4d489a51676218407b80df11b204a43538c5316861bec0f08c351672035c0f48aa90a6d03de59d886112ea25cc1ab8b151ed225dc4ad8b4512da322c2d38a29018e019c4d489a50c5e05d416b80d7167210445be8c35065226b45a18a77012e228c48c83331b12181206bcb3b1936358c36286bf0d6e1d9a065cb3d1ed2013c2d3819312ca0cdc19c8d6a818f169c0c98e50817f031c05f804f00ce26a44d28c0b01962cf47b481930b4e2b9a065cf690326169c59c84f101960acc1448b3d08ae311419b8339179d032e7b481930b4e17040d28b3d01ae064c2d384f10c7e115c0558c4516860ca448c80ca81af0a2459e8f690326169c2788457188a0cdc19c8bce819705b41598303167618fc22b80ab0a3238ec15584b0818f013c7b48193009e031c7b480cb09b2259459e40cb809e031c7b484f10196013c05f8b39018e39447b4806713522694197833706722d0c4518d6b003e006459e8a2118f22cec64d85370ecd032e22b84e4818f169c7b440bf9ed2013c03389a9134a25b44ad8b4512ea302c4bb8973082202fc5dc812f168a10447b484f106060cbc19b833909b2136c26f8b4311462cec0638b3b1ca20d142088f690196035c58a835710c2372406880f701a612ac0b6812d1005031e0ac8d6b014215a44e680c70bd904be2d383fa818f19f401780c6825b201c71f40f7825e37b409684f481a303dc06840d78822143c3a782b30ffa06945af8e3f000630ec068c9ab09e9032e25884b502da08dc5f880a70566143a027c95b168a25b40658b3912ee3da42d38c3516fa0ce419b80bf0a2a2cd420884cd052602845e780c9184603bc0178289009e035c02884450881032e06589cd1675032e0338a890bfe25d44b9897712da256c5a289a51352032c0688dfd1ed2322c0f0886b073a0b2c1818c0b04161cf459d87b1028e1d9c59e8b990df6066c68e420b90d60e746fe82cb151233bc59d814795123da43d888cd0eb62d0c59e8071065e066c4cb8c890d0e381c342820103e6069414e871081a317fc544886b1ed2037c39b8b3d0b9a33bc2d3819b1676322c100863f0de2191435b866108620fcc31188ae8197256c5a2896d12ee032c7b4839d0a29032e2ff8a8912e625d4435806713522694181895b168a032c0a382b301a2357c55e8ac30c6e1eec46c809f03c229dc5e88b3b11b217fc4358f690f6223343ad85ef16862cf4038832f0d0e309c37d821115160c243b340d1828e)) (q (ReplayFast.packedGroup 6 0x2f0a577c2ff17a52bb62d1828895b72ce404a8b0683ef07dc3d282e316e91efe3df8e4295a719d44c24037968a026401b4ac795ae212247bc3bf077a106c17888f686d301545a3431f864a167c27241f9863e066c1b4416983f205a41644ac381c2037454a85f70ffd204659e8b3f0a3202c2128c81104a22cfa55dc3b512b61502440cb4114022a2a0dec88103792ae67408b4313a6284473d885885d30ba4166438d871a093a3eaca330fa92ace6998b408fab0edc51a87d4811f2f3c0474aa995e23cba552ca290fb92a7e036841280772d0401d80311c8e2ce254ecb3f03ca0944121455585223ad2244cca10aa9120e241848906c127e620d8b5a8b6b07fc2c9458f967e16b44318dd08a0f00640118d7288df0b5c6fe43ad96822ce42ff8847130e132c6fe439d873a03da058cb3d0b6e16fc058802c85330a642c785070b69072e5a283ad15490536237814c8307072c0a9818293ef156c22c854693a727dc4fc8e1f1d1924e665987568e0319d450c8700924f05ac4e948939086197457286e8802f003c00b88868bf717ec5a046179682185c5ff85fa8f8707ec2878e8284e32d0c5a388a304e2249c3b083b50ed508de2bf82368bf716cc74988928a03140449c85fb0f851a6e4ab869a91c735c46c240f1992610541fd405f81e2238c02f4a9788b23442141c1e505260a0a545cb410bfe34d252acb4111aa2d045448a54941f283c452894a94ef370c6ec4a73949a293c5a9408d95120232530c78b0a91297e5a18e7f118e3a7a52acb39168227cc2ff8e5b071e346251cc3571bfa38921a2cdbb068921f658a887c946f1d5c06b499f8cba1b720c9c767133d01a630389b8805b2cfc0b5802d09e625840348192933f210c4cf423782da08dc05349d393a62cf2503cb3b10c219d46e94a05962a3ce2501c6751426170a4f7cb3f10c219d40d249d38a4206f24e7cb151c491e3e5418775038a1e3c3c248af9686142c2908bdf115d272e28582fd06b1251e32c8946905f37f4419882f14d9271e7228b408be72a0c2f987fe938b14241f942e787020b9a4e1cb3b0e12283437d49b780e22f440de49b38e821e224d5cb2b167502f62ff80bc9353056c6de49a58eea34da2eaca010ba9267e32b8446932b0e3c167498f89de31120edc1db16a123363bd88cc92a325d458248c19682107c02389b686d313bc28e84e486cb0da421083650c0223044c7494f967e1ee4053476f8ede06aa17cc5ff0efd0b7e16f82f8928f1c0c4e08be2928b15fc57885469257256c4af8ed6920b2d0459c88470bfe132c500849f0bae224456683de808b011467348bd8ce235da095c12b076d22e659f816b117920ae59d86eb1776326a3e1cbf911e51e4e3a087fe86cf28d438842e785ce0d9a15ec927057a24ba309c151002e1e942ad80728ae32cec50c867a855306e447782a90f2514961d289b2893f36cc5a0417996722c04428865d17ce05e2230cb5f0b0a3ba416741c7807a127a0e2cb3d038a2dbc0e343c5967619d450988610d521bea1a2cc1d186e10ea13ac1f118d508463dc8cfa84171dd418985551679017e5f0805f06c5081e5a388a31ae907265fe8b46836724ec00180f683270d140b082cc82eb2d1c2c288a312ae15c20a7c01f167903463178cca819315fc57885c081030284040409d96962e1200fc1930b4e25944828b45066e0ce400f888701e6004c0a786951675007e22b8905168a13c404e85a712ca0cbc5a1832516820ce419b883901922cfc4828b45168e007c2ac8b61074a26543fa8a2908c20f141c582cb13e23c2204ec55901a224145a283a5013a1a5459d414f96720a5c20880410a4903ce19c8337125626b2068c2070415030e54c8a9b1741007e00f8905168a169c4b28193066e0ce41d480f30b4e259419c8337004200645a38905168a064c0648831105609d43098b3b113e1a542ac816d015e053a04ecb4516720a5c208809d135601e433e401f968e24145a285a712ca0ca40c980c9167e20c44158b3b0d521a5433a8b39064a0cbc19b833907520a5c2088b41168605d40d98211102a007c13a82b70186053a00fcb43167e19d40d283110ffa205422b8519003e1f0c03888a3117204b406841758afe302c3a2401f8a3220540e4801f004a05d2482cb47120a032459f85a712ca20e40f6855b16761a9c3518d13066e0ce42c387f49257059c0a749058b4e259414881ed02b2156c59d869516723ae44d648f1864a309a3fac88710911f0e5a188090fea24bc038860f0cee0b3c0028a2088c31a9c59d43c58d462cea079c2911d5903262d38cac81870ecc1028b3908220f1404b8b3518d203cc05a80c90185053e1648461029d06ce59c8ab90f8505560e581550365230e5a18939125522be63f82cc913b3284319423d84fa155444e423b847a08ea44ec2b31a9e2cfa441c73b0f1e1e1a3b9c773157521be5a3866d13822bc44ad8c911a352066578881890cf237469d48499dc6151240cc95b1452345240bc8b30ea61d92105c2cd09ea082a40ac16d02d61fda401c89111f51ffe566877e8ff30a446a047d7962a0edc43d47c59682253c47c47c3853e30a23cecc4705911e5e2b489c28eb7371c5d681488e9f08645ff8b3e8e971a5432c8a010e061cce2ff88470db9180e2ad81f112090a76206829c886b10d46bd834906a2) (ReplayFast.packedGroup 6 0x2b845484175820a05d20e3c321038d0cf607586ee861f116437b42f7861e30820c2c1850a190b661948b708533257432342838af22cea11cc66d0d1d075e4b487be8397107414c41558cde1edc4d7400f801e184a098c0e10d0d039607282d881af075c59f40b181622c6c5a381551aaa0d441a48ce3061a0bdc6d78b8f1ad21d5c59d8ba71cd62cf405885a5107220b441b882305062d0c4658a891432112c0988b3f1736398c7828de901ae17fc59184cf0d8e16cc47d889100cd04c60aa8d5506a20d24671830d05ee36bc5c78d690eae2cec05885a51072208c59e841502622e9c735829315ce2e7c11c81991b6e29fc2c58f05067a0d046498db10396025406b80a5184603e4500870b0db9112e6aa835106922e3c0588833104620dc4168131174e39ac60e873b0ba22f5c5dd81b5031a3c142d68db1047236da141cd69174e39ac54484151aaa0d441a4831d16b6338c1d883b3061a32840e382f70b162e3c14185ff0b322eec6d5829315ce33ac78242838efe056c26a4155967a2cec5d38e6b151205540588823106e20e40238297030e2e3420a85ff00ce31dc32e8a0103a6073c39987890e161cec07c87670136236a0aac0b11636285c14b8673082a20cc41688390b4a116459f8b3b03e2185456d8223029a2d1c5a289451576324c33a8d5b19b902c659e844b030e0a5c0238283174e39ac4208b3b02aa2cec59e844b030e2e9c73586a90b6a07f41578e2315121dd446a89b10b42177443d8bd108e202c22dacb3b17322cfa0aac415142e19cc544877517c22cfc73e801f0d461a9c0aa85a3030e143c18e858b040614320aacb430fba11c43c5850302aa08841118ce9193d158e5098cd913c1112e1418cb313aa0d246aa85631b5e2e3c6b4844b050632cc6aa8d6913aa0d242b18b8f167a04c42cc8bbb1b563c1411c8cea889736dc53f8f051b62166221acb47137a22843b04283886a2cec34a828310861dd473e8811167d10d6234828287b72324640428396762e9c09882831cd60f6c5a388d513e6168c4218a130d7627845a2896b12de0d5c551844b10f50f6e2d18b3b174e2cf41418e6b168e0f6c1da83a5168a19745008d21086a285c7118b3e87b7384419481310b462e9c1418e6b1c220c9c19183db1c462cea1edcb3f07b6168c2da4435940204bc2ff8b1c87b711c443d42838d2a2cea108c8410f2504c60988b3d04221dd449e8de11ad210d459f8db516e60f6c2098b8305ee0c3467142119ad210d41088de10c8608441414643967e36d45b983db08262e0c17b830d19c50a0e5d58130842304c459e819b19660bdc1088d6910822c543d685a7050604c449e8b3c85072cfc14981f10d622cec00f89cd1aaa1662108c1311ad210d459e8b8f177636ac782893d19d504c63218b151ad210d465982f7171e21043ba89e70c862c545d38e6b15121dd401c88410f5a0a0c6678d69167a2cec67185991c5635540238297030e28dc1088ca91afe1bbc5c68130946f2cf450b8b3e93cf2eec262844d1b6236dc59d8bbd042123a658a8ca90421190e13a8b3c8b3332cc51b42839ad210d414187a70f5a279c6f083db08262ea417b830d19c50a0e6b48435167a0a0c18987751bc2338c18682f7171e36bc1ed841317360abc2cc42838c86338c18682f70b4637846b48435167a2e3c6d783db08262e6c15782828c872e9c7358b3b162a2a2401c8d370566190c43d8471167a148c4e68b3f02d61a5442885ff168e1a2457980711bb606fc13b83890aee22e2321c9cd167e232c47488d91686282c20a8bc312ee190c29582d717aa2d1a5e1cb3d11962d0c29088d5139a2cfc42885ff15122d6c5a3827b0d1231e46fe8bc305b12f5634482ca97871cd40e98788978325d41d54a9f93ca2a7a5d5cb3d055e066c2cc4a9f953e0f6a5d4cdaf14fd2e9e5d38d6908692e9e0058ba9174e2eac4fa8bc11b6a2f0c5c14ba793ce27d45d38daf05ee0c346714ba99b5a27944fa806d178523864708ba897a70c344ea4bc399c60c3417b4bbb9b5e2eea5e0cbab0c7a378459d8cdf1b421dd44208b1504222ef66548b1500ce343c5a3423996762e6414985a315ce2e7c0cc85870b16324c07182391d652eee6d58e18977332845734bb5962a28a445d4bab971e0bdc1868ce29753184461f4ba7967e36dc10c8a76973f06545734b9b967e36d44068a7697332c6c73c4b959012251a4f3cdb7167e002c10c89e6971f002c6d789e4971b140c0aa4b839b5e370c6094b7787fa10dc5a34b739b6a2cfc00589e713ca20346d08dac80cf2d141d280668f8f256c5a34629852218a2286c1670f8d134628684d0896712cc5a0443f9e7a288c2128b9b087d2dc65e884d90cf1052e5a08b39029604bc54582ce96df27040a281c88f231e443ca88b291a32cf4159816d11a12db643d8b4089a33c9426845398b463b6a200c4010a720ff20d9cd49036514166008b4081130224282457d800e2d1221ec57d08792b7e59d8d7f15bd204659e82af03fa066c4084b6595ca394a120c2f1112e09025b0c049008e1dfa5abc6751426252a59ac1f10a851a3e32d880913821a3a0a5cb390bfe052a598cbbf16790e5e78a839719752cae5a08dfd16ad2c76421865d1c6d2c5e2af859f08d2152a28fc51f08792c1e43b84b51b7638ba033cb45083e019a582cb4512b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe9403f80a90bfe2f0c5a382b3108601c446585d9025e03943ba8a8906862eec0908dff178e1d1459f857f028a01f459f88610d3a329c1fa80330c42202433685af08561fea03ec5d90686210c135819b0a1a080c03e82c10bd2052a0a2c8430eea2a245dd85d9068604bc46583a50bfe2d1c3508e3313e6091452a881b0cc216cc20882f10cda351c1b48c08824302a403f845f0eea03945e188cb043a2d1c5708ca70b6a2f04094407f978602a403f83a50ab22a5c59f882c80ff2d1c09788430eea2a245dd8b4514020f6c42a865d0bfe1e0407282b300e211640a283b5164a1cac389856b15ba222c65386e90532174438c82cb0afe0b1409082d10a8e161c03f8676828b2a243ba84d908b22d1c097884317762d1450083db0b0a17640ad80e5119617fc0a28b4514020f6c1d781ab10522c0420a83fb064e0c8c58541ab94022a243ba88cb0bfe1784484833f11f60bc42ad8490828b06ac5a7880f0cc21ba44838145130a15fc36643db968a256c59b43af95121dd42ff86a11c6627cc58d83db1e2221b45a2897119b21acc22c83af05a20bb42ac8e1312fa1284249486d96322dc214ec77515122c54537421d9786245448680a9043a0cbc0038b450bfe176454483430bd223ca122c5d915120d0c436421d9246245448e890d124a17fc5a38843025e03943ba8a890cf229c47888bbb053a091410e88f511f610845008b45074a0ebc1e1857f06d2260214ec915053a2ef459d429d968a0e9414e8b5a979b27cc46a856297932a043c58a6c97872f0c4308b3a9787210c05485ff0eea2a245a182b300e22cfc290816b037e0e2459f852108b215dc0fe88b8887f3a4421f41979e76065a553c323154d02a62d180a896ff2b5c34f45ed95061d0445d8dc114562eb215fc2bf0bd929fe176855900e920b64308b3a815302a44308b3a8f7f2d1420f809715c502a659f80a9168a15641d28a968e373c0c3df4213983a1c6a054c0a910c22cea054c45901522d0c59f821315de0c3c1d98ca08153084c05483b307623282054ca7f105a02a24c9c78d132529fe1098a7f07660ec46504a7f861e2cfa306ce7314fd07de0fb8ed68427084c4308b3a81532d1c71984df0cba2d044218b7f168e2b644ad8d1315e2183445b86eb01512dfe0f8853a81532dfc6dc80a884272cfc0fe82b305122cfc159857702d6084a5dec61108f12eee088810d0f011fbe76c8de483b73b94773839d07a20f240ed47ed8fda1fbc4a54bad959a321a5d5c86708f12ea60b58521037913663a085d880fb136403e4ba7865e286a5c7c96517b626b25c6cc8b17692156584885494ff1cec53f499f8ede0b2a374ca01133d175e5a0874115ae2a543748b7b02063be20d5cb410bae06ac6534b83953229f45374b7390c23b4a4e2c9c50c110f0e5a282ed0ab20f0a571cb4505da15641dd4845908a2b8a5b8c96d07b52dbe3e38ac88f7f39dc63987be96db36844d74b658ae615b45a84423872e108a5abc0a117992cde6328b4496631de4536499597363684036488191022652591c56b1091267e421899e8f4b1e943404af7935a25924c7c98f16892b865a18ae116822d1c234859f15ee2cfc2bb81fd0a4a37d45a24af796862d1c4b988a516762bb65a38a1918592b86192859f08d213bc59e819b1889064e0c98b3887b727cc1ed4adb821a23d2563c2b310c209f2557c4f11c6912b62568bc909610b9e1738b4095472cec50986a9078321841e04a9f8ad62b1a17dc2c90a560bea548ca011acd23463fe88d10ff513de27b831e8a9b36642a68b4111fa2d0a1cdcda707362cda3c9cf2714861e4a4ebc41513ad092e1258df894ff39dc3df8a439c3e3a2251bc359176e0dd24b4c1c705911abe5a289690d5d288659c8695155d1686197851d184d068e0d1805c89cb168422f84e486171ff418581388687056c3a085590685286e194831d16d9283e18981c28cdf19bc6c38d691271281e5a386751121088e10f822301dd280e650829315cd05760ae85c6837b06f459e470b967603bc07c86950e160a0a4f3c5a3064e161c18749e38eea36024ebc04306c5275643b843b1d51274e4278b52935f3a846f586f710e30864438498f8822275a4bfc3bf005e32624b7cb3b19c632343af496b9d522f2c34741d994420b340ec8bd691ef061c6f1429b952a0a6a475cb4515ca25fa2fbca950bed232641688330fed19964758c9c87231cf40da8782855b0a3415688f4849f093c1ca8664849f093c1c84891968e28646ba45f78bee0842438cdb51d5121b65a085ff13e623ca249c497175a124a42ccdbf1ba9214e5218a490cbd0c361868d871ad23b2241bc597168920463438eab166235522cbc89715ca38042cb47e393c62a7a01dc03f00750c5e5e983168f7f3a946cd47b39d4a36723c9cea514351dfe7518d9c8eaf2bdc4e9473b95ee3a3a399c85913a511366eb844c8def375c4384349869236b2377c3491b5d002e1a4800a8dbb320c429468f990621b2343cc831b5519be65987b28c8f32cc4ea430d861a1eca321c76511ed17ce06e85f28c73281c5a3402d805a2cf2079c18b01e505a60c781688c27115c4c745dd83921f8a2eac7bb0c7117465b78b468b6b204459f459996ca2d122bccb57168d14361028aec8a0f25ac507444b8042141a20ec5d516810d065018b468643) (q (ReplayFast.packedGroup 6 0x2d1428a811d16821e84188857f0b92188c4af86cc823b0474230431196822cfc59d8675168628645a683110b9211865c58b4e86bf2d145728b3b10c22d1c33a8a190ae208ac14180590d7a1b0c3638893163a16141af423988c2271c36182388a53040c59942c1967e1e8416045279ce6297c7624491838607040b682b317e109ee2fe8af8819303245a689ef0b9107fe5178aef059100b659d8a830e8221045a38a131bf62cfc2bb852105c200b4650827b03fe0b5405784910a5107fe1378199032a149a016cb3f124e00b403581fe8a532b3416587ff0e5e1b0c3e08514840b286434a86890f5a210c59f853715e219d443086ff169614344b98a33114a237416789b9051a22120e5c8630011071618e85a3030e072c20683a505c210142168433038a168c1d28b47081a1b7c34a85290f49071659f82af03fa05ac10281c48a53061c193803f00e219ea288c4db163602a4388450d8c1e1c14380420384060612284cb3f1b6a203442c44ef89de23c227bc78d0ed913c67348b41168639fc4638e90895f218434a889318aa2e5a23fce7314bd11864498b9686bf22541d0427996822a242f78278832730746dd835e82032ce434a81010325109e51585d2883f1dfc52187b287e3156c1f885c6875339fc5a18f0307510ebe2d183ae826304c43eb43f383f61e721cbce751d120e5a1f8c55b1b8d0fa6791893087bb37341288dca81fb0094011839a81f703ec07e854c820b040c082854c8783006400e839a875339dc791860c87172cfc3e38af1048d0d7e455843a80b307c402c4113841a08241f4410d82260434477432191420b3c16cc0d70d3107665848b1103cd06f658a8aa4813b27bc04e41a7901211fa088cd291f26289a02ccb3b037a01645a0811110821d0454187750e42045c3c2810707e207643048529034e2d1c26d850d0f161ea42dd818d0e99069e5ec877510821d0459c8a8316c2045c20a81a700f22d1a0d3cb470a1a38341118c7b10920ed46dc8d8908c104460388111034e01645a08b39029a2d0c18e8eca834f2ce402c8b41037a044459d8047082a01c45a3850d05ae3b2c5188c9282230b64088810d034d0b660de8ae500b201c458d82d906422cea16cc1d910821d043ba8721020e0b643548b99167e15dc11f878b0b8a22ea11fc84116361eac32883dd047e2ab2190cb3906421aa458d8e22864326c459f41d98eea07646c0422b87822cea0d3ca83034d076608389c507e106f6115810d13c62cec1158b4500b22d043078b43037a2ce44d881d8845708ac59d42d9820e109c1f8422b968a01645a08b3900e2116416c88410eea1c8408383f10c1214241f9832111be08aa190c3a5171a384a16ccb45168e2d04176855908b2107c02388c1030a0d7c5d98b4317b2279c59f87a110c219d44a28b4d13de0b3c45185c3130a0ea41b483c284231464108422b96362e6459f8577015e1714716421188d213da0eccb99167d069e42087751365043e0898ada80b3016459f857702d6043c57281a708b21d0414d84c10d5a16dc2578bd11e6a2d0a0d3c059167e15dc2388a290bc5043e02c8b3f0aee2d1422c8524815f11c451485c080b32d1c5408b3908b20164572889700f2384c05783b3076a188c0878459168e016403c8e1315ca2a0452081a7145a28ac0578b4700b206142c382d108f22cea0d3c8410eea2eec07a410f83b20ed4311845900e206142c3850f09e22d0c79a810f17a21a6452985b7034d076642087750e820a6c5dd8785158633cc0dc89bd04e61c4c1158761051e1bac16b893703f626b40878b4281eb2b0c3c580f38ca208ac4de8ef8815f2d1c02c853b00f32c545148d0e80b311643d08b4715022ce40388b45074a1564709841101922c545bf8a29071625d44b983571b160ca416c8a6d09c6016459c8b451b1610442ac83a501e6282404b80af052e00ba02cc5f7042221043a080a10092252433e80f507760d0c03c82eb00b207620d3c1a7149e2934403889715ca1e8406b885b10c620042e783210b1d08ae328895d12f5043e54088cb0b6629d454c8a9b1232247c3b089bb137e16140878111021a3c844ff8801174220f4115450d90ce2ef227bc18b09ed13c619c851089b311646f8831f8a3213bc18f449596361c42248c2af006601c4636819d124d0fd62c3830e875f1164090434380e205b40e1433b93e627e2190cb0906410b160f987ad1c25064e081819285832e842d6429982263a4a063c1fd018d09ae5a0831d070e275a122c0750a1508162a781d10ade15120dec31d0b460fb2063c2af051102a63d4877918d901f6197859f018d00ce41285a3104e00cc5a3807d01522d142cb824509e22804159807108be14645c781bd0766081422f8b05155d08161028b870a82128c24a856b168a28041788e01189909161228861167509165e1807d168e02a44658033056601c459f816b037a2f4466f8b4514022c1458a8a6a843b0cbc44d407d88b201f40f88e128357221c35841459196273a090c3a50ab2344203fc2f105da1f1203ec07d00e2171459f8861167501f605485ff17862d1c4658a89162a26d401c8a3500fa2cea019c7750152210c0198a89177500ce5a380330152048409780e500fd048601980a9168a17fc37486e3167501fe34e8b451402329c2b3888b0e2501f6344833a8067) (ReplayFast.packedGroup 6 0x201c5af851b0b0a0ac44ac83a10f921f2c5258a2d03b20af20a7cb3f0cea21843d085ad024a1ff20a2cb3b01922d045a380f3122200b4052850f0b462d6c0a68586824b116470b848118b103260168a170191044e1598b7281932cfc59d80c90d5221845a3867514261bd42d180588193168c052831d005a143c0a6858a814b00b450b80a501e62d1c0648b4310ce2cfc59d84db10c219d450c835702262cec0168b3f16860a5c20a80470ce61a1430a8223041a168c5a38a1901e601e4433805906be21240578d7f12be1c3c38a8e0d1b720b3a089cb4111962f2435386110de9029601680a5142e2cfa052cb4716862cec50c867510c203cc26d87a10b5601645f7886715ca04945a38b43167628642d587a100b22c24079886715ca00b420a80470cf602bc40f8d7f0e72383414f8c7b014a362438b81130fb104965a08a81119619ec0578129103e047439c8171029d044e061827081eb1bcc51140a98d422c6c0168b470f422dfc59d88610c3e0714054877b179a2d02079c02d01ea2cec07986a91636388a07aca17167d03ce0798b450b463b6a079c5a3005a285c0798b4116862d1c0648b45074a10440168b3f0f420ffc5be86eb06460c9c07a8b3b10c219d40898a0515e2072c102897512e61ff402c83571016201405781bd1d7e1c5c53c411396822d141d28b7d064e0c8c3d240f5968a0e942b58ad70fe903ce0168a1701e603245a18b47168a2cfc07a81f10d0103d60a28a050ef21dec31740f3968a0e940f88a9e815f2cec33a8514805b168c0578ae50eea36040248a830e8203cc2bb80f5005a11c45148a2b145a1aac0fe823f0a8e164c5d683e3044500b606480f516362d1c057895701e615dc0168ae5022614843ba8d8100922a0c4208741022e351450d8549024a277447281fd047e349c16582d708b2120c45f40f581e62d1c2bb80af02261dd46c0804901ea11c451481b916820c740fe84830a8d03d65a380c9150621043a08775022e044c29080af005a03cc07a81fd02ce1164458812482cf2d0420a8a1b1b0201240b383fc81eb2c5407a41b9945a28ac3a08841158611e459d41678a4211641b1836d0b7d04965728741090a188c528829a81eb03cc22c867e81e72cfc0798b99167503ce0648775015e2cfc01681131b0201245a380f312be0ecc1d880f502ce2c44584884115061d043ba811715ca2cfc29487a116ba116459d886104f62cfc43086751082045c26081b9058633cc15a858504e62834120812484f7292c44a82cf16be06342d641679676286c2a484db1a4e328416482d702ce17d46fe848d090e0d8207ac7751b0228ac51680f51682105418e8b3b07fa19d443084790dd6314a07acae5150621043a08775022e03d2120ce17058103ce4208a830e821dd408b8ae50a521e845ae8b5b13f210545a084591586225c079878b149613040dc8cf30b0a1c4c15882730ace0d4c6f983291c2e0fe459d86eb15a502be5a285a3005b032420881130eea36040248a8304822cfc2bb827b060207f40578a1b0a92351446a88e516820b9c157802c86033b6c089427b96363b6a120c1131db62e6459d411388b22d0c08985a301922ed42bb86cd07660ec45014113968603245a38b3f048209ec08984df0bd9044e2d1884101921dd459f8241168622ec13d8ae515061d0408b8b4702261dd46c080490822028414988c48227044c07a8b408227210454187410eea045c6c08b47082a2b94024822302262aec1808ef9112a26f4475430180920a4c05242bd9afe39f213dc5a301922d0c5a283a5176a2c82120cb3f0f422d0c54188410e821dd408b8b470b56090457288671676136c50c8675057a197468b8bad0fb23be43c5827b1be50af64308b470cea2d0c50c884115061d043ba811715ca14a44338059029e35fc37a427b8fca081a0a7cb43143228b470682cf112a228c52582b1029e300c49442418b5603245a283a516862ed45904211968239a423f40f1968a0e943df80f083bb230c5c241a797ae045c77f41719676196c33587d902e214520a7cb43143224ba064c93d0b3e053c00380c881af270432d86230b32257c4fc40c9968e2d0c59f8461029e2cec50c84db10c219d457287a1019209041088b411502232c25780590c0a04740d38b3f167621843d08b470e7e035c3928a4a834f1724188870d034e15fc57a8aeb02da11ec181892f057a189c400884481932d1c5a18b3f029e2cec50c88610cea2b9406488410e820d7c35486950d4e016430281dd082a0c9426c83fa83bb2d0454a827b0a52077459f8b471c1a2eaa0eec8cb0b91053e59f8b45029e2cec197846103b9053e5a18b4508d203241088b4111962a040a783a5168e2cec50c8b3f10c21e842b8822b1cc6016438186c316f614dc18040c988d22d1c5a18b3b14322cfc430867508c21e84420874103ba0ca419c8325066e2d0454a85450d2a0164302827b110e03222a2c841168e2cec50c88610ae208ac73180590d861af444385d70d010776420877503ba3632230c5a91636118476d80071689118658d85a9167e2d1c5a18b3b08c22c542d48b1b1b1a0ce419b87a488c32d141af869500b2118420a83250b5213641fd446180f22d045a188cb08d22d145a08b3f167621842d487a1168e2a0423080d714c61a62230cb431676286459f867510c2))) (q (q (ReplayFast.packedGroup 6 0x1164054816b022502a62bb80a885330a3c13c801716760a643d68cdf051d0a660b58b4712ae2c6c5a188df0c6a27ac3ba8b8314261aa4556885d10ca164445985770f5e11141bf8cdf15d2254a14bc1f30aee0abc76941138d522c6c55685770f5e044a147c01716762e6459f42059d8e235c4cd8b9d0472134c235820482bb140c0ae427b8a42282213cc279075e2d1213cc01716762e6459f4273884a3d0452c88a70dd9076e5e588e283ab076c00181d4808f0c345e58046840b3d041024111943e2e742128110849f071c7b0824f08a109c60b581be849f21e40e242059e7a08146158879038a11443ac86630411090673f8b4314223c8c39941d59dca3b9c07b83d10792075211fc8a5185908ee5a08e690a4d08e677784c884471c7c532420d8e3e3d52104ccd514c9081666a8f5483b33b7c77a41cb9dba2892005c00b13c9071e7c98a8e838b3e4c3aa41b981461bf20d5c41b0b5627641ff41a78eee09e201ac0350921004e0098cae834703842f9419785322d020c2c501168105d653f8b4482e32d5c5a2416797522cf20a7ca91168905161c6824e826f03ac2ea412d87462a9a092c3350345048e11d8b3e8243032436e41098a0e2d1a079c0ff02e903c600681c681df1c6c1d440c98cde1a1a04bcc9305f501e60c9845280b3115c016c51909dd005e2d1802d07620ecc5018016805b0c3c00bc5a3002e00b428780ef002e00b428780590a6606142c3405996762d1c59f87a10afe27bc0168edb00f22d0402c89f90192025a077c0ef0406161a077cedb00f22d0459d8059168e27e407784590d9903be59f87a10a6e032626d8b151e5a343c1ed86a70c1617c446c8af2812f07c429d402d80f22d045a38b3b00b22d0c016807916822d0c4658b471676286459f867510c21e8402c857f0b0227bc6ba8207012e202c5af8a9b15322464064402d805a232c50c8b3f0cea21843d084db1e5a0e2c3bd86a70c222cba064cb411686232c50c8b3f0cea0c441f3860480f301e400b850f063a168c101858a80f3005c5a38b3b00b22cfc06485a3082a2d0c0168a19167e19d443087a10afe16044f78207099e04b475f4017967601642d1801700f23b6c59f87a110c22d1c33a88410eea2d0454480c901de00b203ccb3b002e01645a08b4317ba2d1c50c8b3f0f42218433a8841151203242d184db00f200b2077cb3f08b215fc2c08b4b03e224ac3e887d30f9a25ec4de81a68163063439140a59682232c05282ce805b07c44fb4017882a2cec59f85a301622d6c1d883b3168e016401680c913ee005c4b440b1805a2d1c02c8b3b167e03242d1841501620ec44fb8b43168e2cfc33a8861110e00f410682090e1502c61fd8b87064e0c8c443402d9aaa0d44671830d0dde2e6c0588415168e016459d8b3f01923e4c42085a30eea19d443087a111da3bec016857f13de2d2c2a68ed101de2d0c74080071db62d6c18e8a111ed23aec4af83fd0de61bac4c685c3048e1a5467b8b8b0236333c3c0868715121424735843e81df2864420867510c2224410388a5059e2e2c56f811b0e6a1e1a06bc8610d2a1432064c77510822c544748d0e80f315fc2c08d75040e01e45af40a98a42065a052c5b316b102760f8853a80b301645a085a301e2054426a405980b214e45a240598b46016204bc8c30139016604b8b3f142e016204bc459168a0b1402c80a510821dd46c5809706720cdc2718297003e06aa04bc0a51686232c43d87751082025c4748b3a812f2d142ac83a503e2212202cc5a3014a1dd45a28059075e2cfc04b8b2d1675025e02c8b4508220e943ba80a51082116416283ff0dd6362c5448b43119615645a38c591676218473e8bdd0cea32a435181210bb620540d28cbd10f631845a58ae11afe315c16b861b0b9226b402489b7012e09a407740a5962a16ac02c4079914a315a02ccb4508b20e945904047862e3612016c02d142e168c02c8b3f01e6224c5a3807915ca00b40238329014a2d0420a80a900b22cfc0238b4316761e6c34a835e814b0ca441b88d51b15011e02c8b3f01e6224c5a3807915ca00b40528b41082a011c18e80a8808f00b459f80a51682011c20a8059168e2d0c59d88610cea1a5414b835f01421c2a054cb3b10c207142888b5b07fa257c4158d570ecd029602c80f3168e20dc0528837074a2a0403c8e3304722df419383230f4902965a180a91db501660168a170b46053c5a38b3f167619d40648b4101e6244426d81450f42225c54080a50a4200b42878ae500b2035c46c8dfd0f160b5c39c8df30b0e292c0b6812507f213043758d070959035e5a089110822035c20d8b3f0cea218426d87a1112e2a045728ab3165223e40b38c0512b238241d086eb086e314c0918109026e38343f98a4a82cf2cfc33a8861112e2a0428d89ef112e2a04325851b1342268c7068c53051d053e2d18b3b01922d045a380f31222136c0a2802d014a143c02c8d8b07f6053c59f867510c22d0448884db0f422a041fe83fb01ae2ddc375895f0b0e1a9c05782d708f21e2c08e8321051d053e2378586828b03cc5a38b3f0f4203245a08897150202940168ae5065205143bc877b0ace2cec26d891110c21e2c16c851b0b46143c5ad814d0b0d05165a380c9167603cc052814516820ca459f889715022b9420d841107ca0f8459488f9029e) (ReplayFast.packedGroup 6 0xdfc03884f50a4203dc37583710c7e0acc36581bb095903de5a08b45167a07b45a1806b0a562ce419d8b3b00ae3cf477d8ebd199a191c6d081451cd2378431e8349191a338c023806d08262ae43798e8107d203bc2b48ed10396109420e8f691ce63a2439486e706d6347c74a82f119763b1476c81d91a52116407b4149883a2d0459d8b3d1672015c77d8e811d7a378466686471b420d246468ce3008e01b420983e901de355409081451cd218f455c86f30cc63cf476881cb084a05241578db50d1e0ba47628ed903b234a41048e6919c633346d08b39191a35540908db50d1e0ba459f8ed10b5606da0a4cb3d168a2d0c22d85ab1d7a2cec5a08b3900ae3bec20e8f690a42052412c81ef132e0a9454486cb033a33bc046815b08b205862b48ca302c21cb40df42599e7a33343238da1028a39a46f0863d06922cf459c8c8d19c6011c036841315721bcc74083e901de3b440e584250b563554090866319421b2c1578b3f1b6a1a3c1748ec51db2076469482091ad209341dc41b79ed23bec6aa86631ad209341dc408596822d0c54485ff03da2d1422d85690a421ca437380d5066207ec177802502c2055c2958bcf0132212c114833b16b6265c125808504b2347c20382a5016a283c17880bb071e0ef41eb836907a905262d5841d1ed22d0459d8b3d16862ce402b8efb1d0239a46668c8d19c637841f48e731d123af43238da10692011c036841301de355427a81ed168a116c0a2863d15721bcc29086631e7a01c4035852b0592212c1bf84230dd60dbc1b8863f1da23a5415981cb19761b2c2128ec5036e3b646b48d7b03b213446948e6f0412235c41f8f41041a30ac4cc8f5f134e06cc22c814888472d042d5833b00ae3bec5a285691d7a3cf439486e706d6347c74a82f119763b147688ed9039607642128d2908b203da0a4c4b71b6903de02b8efb029203dc14b441d96822cec59e8b431672015c5a28457065e169c2d0819b0e521b2c27384ed085a0a9c0f883a506d903565a28b43059a0bf40568a3706520cc40fd80d5018a14ac04c8642807f061c18e806b007d0fa66d08d550cde36a4090844907350c567998b27054a0c521edc199188d0f464ba8aaa879b2ce434a83e914410e6e6f58c971b4226bc6f5874f03250cb633383b311390c660f8829119290c560518a84817b02f459c42f78d2a1dec1ab864907a1052e59c88470d2a2d04799814a81fb32ec21180fd020a0d146e741b39cd22d047408b431b4226747728ee707a60f344e8843b1d8206cc18a424d9cd22d047408b43049a12d424d8c1d1b7638bc78e88ac849b338c7408b430aca0e6a124cb4111a61072011cb39168228042ff86190c9e196443582488043008c01080190ad209346b9815b19dd0ba674086f7183e0bda127cc15059d09265a08a891cb622020b4c18705220564281804502d108be6d08ea107b505a614881590ab607c42328b7500e60ba40ab88ff092505161a4800a80bb0a440ac81e50ad2116c0c789f10896353419681690492051402e822f09ea0bf4175848f063213ec127418f8ad2116c4f8818e88ab07c4340444594b6085c616443f881a0d7a1dccf4d1e7a3b1c76c81d91a521d247b08999114e3d0468283b9107d10f617880a313220ef220dc42d07f90fe659f86950f7226341fc43e98daa22621cdcda1199a2ce4737839b020a0bbc6a48eb687cb0a541c1415d88b207c42ad8159052205721cdcda11cde03f41e0839b1b3e0f921f3c5690e5227c422d8331179e15521f2ccf108a90f8e666896f16710576039815c87c3392c16743db9baa21c422643d18c9e25421e5ceb106010f2642788b2878f0ea477d8f3d04222d1c76288ed144621fc2128d29052f3cf433182091e9a1d247b08ed1052d0e2e1c58b40874716cc40182ce873b1614297424d849a1e5a1c6cb41112e2a5424f438b9512127a1b6cb65162d0d8e73f8b4307d21152180cf4d06010d861d2830e86bf2d141d3803684473d3479e8da103963b6421281d914b234a43a48f611332229c7a08d05015206ce1ee81b282272d1c7688ebd09e208447628ed903b2198c7a68f3d168a36841118d2906be3b94773874900060f347b08d9f02250d7e75e84f104223b140ec86631e9a3cf46d082231a5224ec3a48ed107ba3d84089422390fe34a43a18222813b168c04e43538b4e25920eecb43143207721a8c4330b3a10f2147cf03051d0cd643587dc864321ac65e431f9242246c6168b3a862f25d44b98dfd16f10c460db852c861b3ac4180ca8d0e39088e3a48f6110f2288c68284251e82088c7a78dee85f71f3c6b242e79dda0ea20edc1db0cdd0b667b48878858b217c4348b5285872e442d042c18ca61fea15ec33d059d09e67a68ed101de2e7469484dd1d8a3b6413c42b585663372158cb0f053f2a6c2704299860615e214bc7ef13310a3e7938793118e342213ccd051d62198c07642739cd23b445a38e7f0d1e0c5443b84b509660e74705424f878e0f2c5a8411390f2198c7a681cb015209ca076ca59049d005e00b827481533af45a28d05107e3b9477383d311ae0f344ea84b2802f09e40548017000e2d0a00bc01701522cec13c86a908be2d1c58d819b01da0c7c5a040a984f2005c5a38b3b12220a641358b99051e11640b580a9052e005c59d828f04f20a645a3891104d6)) (q (ReplayFast.packedGroup 6 0x2d141d2809c805700ac59e801b16722d045a28b4308b614840f68037031e09dc1378ca10bb202644d440378bfe211c54487750712018c2b483f303de27c404c85d902b6089c13481c080572ce459e8b4500362cec0288efb191a3af41e08e81199a191c6d081451cd2378431e8a110de607b45a1845b1682000c79e834915123b44015819d031e066c0cc8b931aaa3da42958bcf0cde01b42098e031cee072c2128ce307d239cc7448cbb1d8a3b640ec8d290b4600dc7738296806f2d0459c85ff06760c2430c81a90bcd00ae59e801b03da2d0c02e8b451676116c2b483f3001a0b540f789f1074e212c01b837f0dd601341cc85a316722d1c0328b41151217fc365833b06aa265c1598b2b054a18fc30d802a809b168c59e8b43168a006c59d8b3900a207b45a085ff1512116c1f9800d03de0e9c2b489f1006e1bac2168bb7191a212c0298f6905aa2d1c02e86cb06760d544cb804d05660a9446c8dfd0c360962032cb41151217fc2d3842f0d960cec4cb8b3f05662cac15287bb0c36227a029c4570b4e1684273808b09da0db201bcb41167a2d0c5448b390bfe07b400d8b4500a60e640328329066207ec479807f0a5600da032cb4516722cec02885a30e51014e59c8b3d168a006c59d805103da2d0c0328f69191a018c290837706520cc40fd884b0b4601365a28b4308b62f3c59e81ed0a56006c0318f3d1df63af41e08e81199a191c6d081451cd2378431e8a110de62ce45a08ed106923554337806d0826380c73b81cb084a2d1c00c80030d960cec5ad83550116338c15b8a8b081e101c59f8db5016a0484662868f018202ec174887700a605047628e6f009a04fc76c88d7010e076478081df03aa0a5a01bc421006d019619785a70e5101765a08b3d16862a2459c85ff168a006c59d805103da116c03180030ad214842d5805d033a063c0cc8b93194214ac5e783090132212c19d8b5b192a186417c81a907120dfc203815b0bce08a403286e70dd610cc2f28303146e0e641ca85051a46033c21e406596822a242ff8b4300c6148468f88f305e20e6451b81bf094e129202ec5ab16822cf45a18a89167217fc59d81ed168a116c00d80190a421b2c15982af054e2cfc02e86eb085a2edc5a38c47187214ac1648bcf1ad60cec16a884b192a02d415280c10176014c0a0804d027e01941cc806116560d0c3dd889e80cb2d1c5a18063146e021c1818389185a25cc435405d80360f0475e8e811cd2378466686471b420d2459e8b39167632345a18ce3008e01b42098e031cee07b45a285ab0d960abc6da8da91b7e2cfc028805d1ed22d0477d81450c7a284437980030cc63cf437383e70e523554198868f168e14ac17481ab1d8a3b445458ed9039633140ec842510ee34a47378209077101762d58b41151207b422d8457065e168405584d7024a29a4533872909ce13b4365852b179e10b4129833b192a347c67782f102b61582028cb4100ae2d1a00dcb45167a006c1768459081a245c1af809f16860c7417685690a421d6c64f82cd00960544035809680972d0c4e582cc804b25b4578847680372d1400d845903e2168c709401b80362d0459d8b450ad22cf45a18521167207b422d8025013e012c0ac829113e238840f488a9044a0b240f98b3f04be01ec0358b4719ca2bc4468404b939a2a243ba80b7167d00965a28b4308b6006c59e81ed16822cec2b48521167213d4012818f13e20b242ff806b168e012c1578cad06a2165402e404b9686148459f87b90cea2bc44308537061620540c182cd01aa00143b3882a804b13d40f68b390d2a15a409785d9139a17fc54488470eea056c59f8781055e0094166800505d61d9c2c18a0b0a550096012872d02c5006e5a280c5168e2d14042809f1686116c59e81ed167615a4290801b02b223dc14889f11c422cfc11282c903e619d4578825f00d6234200dcb4116762ce402b85a31e7a3bec75e8ccd0c8e36840a28e691bc218f41a48b3d16722cec6468ce3008e01b42098ab90de602141e98e8107d203bc51184251aaa04845a181ed168a116c2b48ed1173a34a4032800d0662066469387290d96012c2168433055e0a9c0288db50036050c34780b3027a0ba4762808d0122115c16140919ed20a5a032cb4115122d1429582c9179e0cec16a884b0122265c032815b05e233bc3b88a5a818b07c42d18680816f0794010408d813e09741e780d8810b2cf45a280851686116c0f6856913e20b240fd8d2700d6063c29081b1178a02dc13d82cc810b2d1c2d180f7168a15a459e8b430a4206dc0f783a70132021412582cd05fa0bac51b80c50779021659e8b45168606dc0f78997054a212c1bf8b4116720e9c19d82d51676015c07b80850dd6052420e8a890bfe2cfc578808d056618fc01586530c3637f405f8a5b032e18c2046cb3d132e0a945a08b3915122d0c29086cb033a33bc046815b08b20582015cb4115122ce42ff8259005618b4349810b0d16069a0dbc6631e7a2d0459d8b3d16862ce402b8efb1d7a33343238da1028a39a46f0863d06923234671804700da104c55c86f31d020fa40778ed1039610946aa8121168a116c65086cb055e36d434782e91d8a3b640ec8d2904122cfc20e81b684b32cfc5a08cdb113e0edc3dd8637062e111207bc5a316722cf45a18b4503da116c03582c91096) (ReplayFast.packedGroup 6 0x378431e83491aaa19bc03684130e661bcc5a28b3d01ee2cf40cd8103167a066c02782af0d95013e75e8de1199a191c6d083491aaa19bc03684131cd22ce459d8c8d167a2d040028ce307d217fc0cd8a891196031405580c11df6051431e87330de6381457888e11b6a044c0278aed114a18dc06a4103967e0abc36540f79ed2232c5448d691272025c22d80d9167e0abc0f284890d960b543ea8c60812f368403684131b522d1404b839b1b7e0ebc6da40979da23af45a286631cd2183404b83af1b6903665a08a89119617fc22d80c518c2328416a87d4812f3af404b40d5833628642ff81f10c5608f4563875d12322ec40ee40c5817a25dc3658aed056624746a740c18d2e2dc205dc67514320e2c4c48d1a810b061c1a98337010902ae0558b3b000a16ac59e809103e2265a055cb471d7a33343238da1028a39a46f0863d06922cf459c8b3b191a338c023806d08261ccc3798da9000a02ec5df8d6907c626bc30681ed0b562d142b489f115ee37845df8da1135e23dc0558b3e81772d14060800501762cf459d8ebd199a191c6d081451cd2378431e834916723234671804700da104c39986f307d218346aa8e051b5202aa060c3af167d02ae7b48b131df62d0454488cb0bfe3af45a285ab1bc2198c1d783a5015636d476886790626025c05ecb410d960cec15988f3121a353a05dcb3d0b56066c05d800516822ce459e8b3b168a2bc452e8a690336232c50c85ab028e07c45608abf185a18ac11e8ac71cb624745d88e3a81772cfc15786ca81572d142d58de10cc60ebc6da8dbf073602aa05bcb391682280458a85ff108e1dd44da812b1682232c14e8a8902f502d61f48cf11b4235543378da9135e02d40818192816b36846668d550cde36a459c83e9042626ba059c9f9121623ca055ced11d7a37845898abf1df60c7c04bc23b044502465a088cb16720a94148802311160e2a046c1870c51019634a8064810f1c140254085867235aa03dc7051d5d01a62d38cac80cb218462a404b8c1e0aaa00ec9ef03b9006e3238da106923554337806d1b5208bc6ea819319e20482002cb3d0036001400e8b3b08b2156c5a1852103da07c466f831d166a02742d18255167e15fc2b983b30762161c2e58b470cea3284035802b0dd635d41818a37070a0d1c029834d069e0a24153855680570dcc1bb84a1068e0d3424c401d968e001400d8b3d00562ce200cc019003a22ba015c95b168607b418e85210ab611640f885a30eb600ac2d181f108b2156c4ad8b4303da1484038806b1676161c1fa88bf167e15fc2b9856d139a265c145829500a6012c375842d1872348c27c8b6706222b1a025cb43063a22dc14c833280572cec03286eb00560c0c6168b3f00ba0fd41ed804a80572d0c0f6895b03e211642ad875b16760194219842d0dd6168c29085b9146e0e14285805d0056273433a899712a60a2c14a8053041e2d945b3858880cb2d0c2d1831d0a4222bc1b985df06060bfc02e8af10af222dc20083b30696172a02ecb3f02d60abc2bb8ed280a70a2c1f2402b83e211642ad849300e612e425d8d22800b2d0c59e81ed000a00ac04e83b30b0e07ec0cc8c46805700ac5a34051968217fc5aa402b967a2d0c290800500c62cec01581cf0b46061c1488cad04022cfc57886751ca220540e1402b967a2d0c59d8b41167200140318521005606745c980370b462cf40158b930332067459d805100ba2cfa01bca890bfe27344238b3f071209c2015cb3d16862ce400d8b4103da001403185ff1512092459d800300562a242ff8521139a0bdc4238b3f071231e2015c5a312b62d0c29086cb05660abc59f802b15e219d4152827f03e607bc0d2824703f61614231817e800b2d1c00281f108b2156c59e81ed1672006c5a08a011686148466f8b35013a168c59f857f0766161c0fd82d100d606642ff80370c522a2459d8695049219d40298cf5061500de59f85a316822ce4544862b04922cec33a8ac70d06008c3278dfd10d6186c2e683f70fed00165a38b41167a00dc0c38a89167217fc0ce801b14022cec03289cd017a09bc13b83df167e028c0028e0e80cb2cf401b819900ca2cf401b8187033a06645c98b3b0b460142032cb3f0b4601760f683f480a32cf400d81ed16822ce457881d700ba256c2ff8a89049228040f883f5132e0c240158cef1cb6008c30c8869017e23641fb8051146a2b44564405d967a07b42d58b0d160601441fa8b3e80a32cf45a08b3900ae006c4ad81ed03ae19d459c8b410bfe2a24124855b03e2161c1848c4100460bd41948ef70b3500de5a38b3d006e006c02e8051167501764ad8b1516722d045008b430a4217642ff8a890aa6211c3ba82490f022cec0a589cd017a1a5448983df11b22cfc63c83f710761c2438389bd0d6e1e6437086e500d1014e0f88603062a0d6a028cb390d2a0a440ac801b12b62d045008b3d168614842ff8a89108e1dd44e680bd0492132c7998b3f18f2028c0f282af02ce074c710822700e21e242b580cb0e620e7201bc0370b4618a2026c2df059900de5a385a316722cf400d8b3b0d960acc157862b00572ce45a085ff1512092459f81d710d6280401186190b9a23646fe83f702ee227a00dcb3d1686148400d806300560e1c01b8b4505da10341af8ca103da0fca01bcb4305fe0c6c1ac402b8056)))) (q (q (q (ReplayFast.packedGroup 6 0x117c59c800500422d0c1c68b450a4a15fc5708b3f16762cf45a08a9503362d1c33a8a19004623844658637008a25d4317886b0e6e33bc17c828505661912022cb4716862cfc2cf80d515d9008e59d802116862d1c59e859f0336117c59c8005071a2d142928ae1167e2d0454a85ff0cbe214c5228a3f0c5615fc59c82f911c21dc45348637197100860028b41152a2ce42ff8a2900462cf459c8b3b167e167c4e6819b1cae117c292832f09ce16842768021074a100c5b24023968a00243e3889714022b5439b87711a960042010cb411672015c5a3401185360aa43c1400996822d144c3889714022b543578dfc800b07c4004800519be2cfa002cb471676002400885a3000a2864004855b08b2150c2bf8675040e281c4768b3911c2337c55d8c191caa008443080d700d1008659e8023001214ec26c8f6907620ecc3408ebb08b23b4466f8db5167232340028f3d199a191c6d081451bc202440228ca10826338c0ae823d098a0fa46b48d550c1e24743ab8565198a39fc1d483630de60e5c0e5820480232d141d2809c801302ec004800516722cec59e802303da00844e68b3f0022003403a40c5999a338c1f1896a80eb168c1fa4011967201643ba8b15168e03143ee8a7d150e29ec4e68b3f03ca0abc42388e112b6286434a81ed1926004400082e30c9225844d2837f10ca217445981c915d2181c62789fb00ea25e2008cb39139a2cfc1578ca10122116459f81e50ab601742d180c709e61d6c00840c591c2256c34a8a330faa192445e4011841e327a004c005167602ec59e802300b200440048b3f0183156c2d1832d152d00265a3895b14322ce447081d7006e2bc433a858d1b7218dc43582cb03922dbc3ee833d137e26ec5688983131629f42c28767058a17e4368800913a501163238da1069201b4060866f1aaa05642818291030e0112060c6471b420d240368a770cde325c6cf8d5509ea140c25e4011967a07b42d580c1167e031400883f4818b2cfc0f285ab03da122400683f4818302ec5a3895b1676001450c8b3918222c0c58688e103ae21bc01b8af10cea36e4165863703920cf44df89bb16921d9c093860f0bf218ec4a082c50c7d02ee59c8b3b01762d144e683af167d02ee5a283af08b2008c59e81ed16762ce400285a3167e00dc4708637005a2d1c50c8b4501762d1c59f867515e21a5c4b68579060604b465082b50d9502ee64983ec812307b46508c930f3901d649f836480b72ce434a88471829008659e80230042140c0ac8291030e01140ae40218b46008201bcb47143225cc11f402d968a0bb421f4021967217fc0168b3b0046001459e8b4711962a2403a8695108e04bc06289cd167e07944658a890eea148c15785d902b603042b48021017626d4238875b02ca22d4651833f006e016c2954075967a00140118b3b005a2a244658b47167217fc048807516722cec59e8023000a00b45a380c1168a0bb4206835f03da324c1f640c5968a28043a58c15074502ee22b8cb480eb01d4500895b1bea1a4432786710c3202d467e8857109e2e0c53787090c0e2a6c7874091864a066c3094075940217fc3ea8090805b2cf418c8459168e2cf42d5800516722cec0118a8918222c0c58688cb162a17fc50c802d00ea28046fa80b514e21fc45e880bb167e05ac15781e5018a039c5f3830908fa15dc06c40e7967a001459c8b3b004601d46fa85ff14022c5460888cb005a02d43f880c5161a2c0c05d8b3f03ca0abc0b58a8914e22f4450c86d90aee03666fa8a011512232c2ff8123117212ac1bf800306060e8c2f283c9188103164ad8b03161a2ce4348864f0ce21d8c30c8ab5109e3c3a05dcdf512b62a244708af10cea075c31b81c9059622cc19e884f05e902d659c8771062621ac3d881d70c9e19c43b18b3f0c3207cc1434075800a2cf40118b3916762c540f68b450ad20bb4206875b06be01d41d78b3e80eb2d14649840d14322c4c47085ab15e201d418188a3114a04b431b8ca10d960fec15982af12ee2ebc5d88c3b059d01d633a8af114323044576898512ee2af43178d4700ea0cf41bc8cc700a9024654488cb17da2de44b3888b10e9013e66680b48047001459e8b391676008c02780bb168e2d044668cdf08b207c404840bb80462d141d2809c81232cfc33a80d7143221842ad85a300d32cfc49589451296039c123404f83e2168c3408b450122265a011c0050046013c03480b68157168c6564069967a02ec03480aa81772d0400280231676013c54489048157008c59d8b3f139a2ce204bcaa9167d013e5a28b391676008c4e683af167d008e5a38b3d000a2cec59c802311ee013c59f80ab15e22d0446580bb00a1008e2d186471b4205147348de10c7a0d246aa866f00da104c3998b3d000a2cec055804f1b52025c75d86f3168e2d0459c85ff1402378406088cb012201445448df50c8224d40118857109e181c05d8b3f1b6e086464482af03ca36fc6f58f69050a0f1c189890b14dd02ee6fa88e112b6075c2c683211202281a04bcb47167202ec1d78b3e809f168c5a38ebd199a191c6d081451cd2378431e8349167a2ce459d8c8d000a013c671804700da104c39986f3010a23dc59f80ab1ad20f8c6f08b4101823bec7b48b4501b2025a027cb470b462ce40028b41167602ac0608efb1d7a191c6d081451cd2) (ReplayFast.packedGroup 6 0x2bf4465803315121dcc4cf40a7968e1a2459d4097968e1eb459c8843168202dc4da88cb0eea2d145628ca510760ebc0198b3f075604c200ecb3d015600240228085003a2d1c3d68537167500765a08009008a02145a3803b16762cfc5788b4311962ce417987ad0202218406b801d059e025c18280c2810b02140608b3c810b2ce45a0800900762d0c02280a7167a168c59d8b4715c21a2404280e51cbd02a60ad84d4814f02a40538b3a81532cec5a0803b1686002459c8045168e1a241db8b3f119600dc5bc40a780762d0c4708b38811728b459840458b4601145a0800902f22cea022cb450ab20e94424403b968200ec0048179167500ee0228b45074a167c01d85770d1900ee59d803b16822ce45a38057168a0e94022859f065e100c59f8b39007627341978b3d0a3a066c27284ed0b3e117c27383a50d1a022c5b2409f86ae187a01dc03b168901165a380451679013e16786570c31011602785a3168a0e94004809f014e01140c385a30c51029e59d8b411672214454480391cb60394344833b017d027e5a283af00122ce40278045033a2cec34485a3168a0e945a08b3f0f4e2bc433a809f008a06742d18628813f03943bb862f076e119c19d827d05f6310a027c5a3168a0e942ac8848808b00245a287751676156459c83a50c3e168c54b8b3e8077168c34040098b460022010c0ad1b250026010857716720014004803b13ee2d0405980a305222a1201dc361004300140548b39167e01140108b47008a2ce45a08b45000a02a40048b3f013e14ec1da83b107662a0459e814d0b0e06240fd806b009e00ea010cb43168e2d145a08a81112e3c6c4658a0109be219c1658e0d0bf619a401083b512b62c8a027cb41168a280444b86691676218434a84df150237f47068291009e2c940518a84813f2d1458a87b910322d1a022cb3f1682001454080a916721a045148b15008a027c5a188cb037a3cd409d8b310ef62a6c5a38b3b10c21a54068837d1cc5027e5a38681167200140548045167a2cfc3dc8009167621840c38695029a2d044ed8b150abe2a045788675012e2054034809f065207ec2bd82d501320d5c5c0888d014e0d6a04fcb39000a02a43408045167e2cec4308b4115e219d402b8b1514520e9454080b5001200140548681008a2cf45a089db01762cfc3dc8b4116762ce402b8861113e061c34a83a50ae615b404f40bb88b2338205ace2516621dec31783f8814f043c38286f8813f1b9c5ad843704da0d0a022cb3f01521a043dc83a516820014540800916722c5c2bf8b47008a2d0c4658b3b00ca1a5433a8a1901ae21844f78b7b0df61b04195404588d22d1c1d28b170ada15cc340855f0a2e2cf40c58e150afe2cfc3dc8b3b014e015c11b886113de025c148804500d2073412b83431a9a2e043b48153013e236a010cb4513820082034c069167902ce5a287c7029d02a600480a9030e2cf2054c629001101a60e780630385013e07f810d0ed10116197840309d60872011c025168d00262d180091682001459c80230bb21cdc34083ad1689008e59c8023000a2d0454a85ff008a2d141248b3b0d221ec4435873719de265c59e404580121a02011c009000a2ce40228847004602a2022c0091cd233343238da1028a0d246aa866f00da27d40028b41167217fc6f084130e6601a45a28ebb071a28041ec86f31d023bec5a38ed111da287c0228009167200140348b45004602741d983b1034218aa022cf691676338c7028c8d009e39cc744804504f102a63408b4480d3002434040459aaa35a407e402396722d042ff8a95049228043698e5d16722d045008897152a17fc36982f90c9e1cdc52d40218cb20e82008cda11aaa36d43478b3f160e373a004c5a300222ce40028b410042176439b83610011008659e80c10023168c6d08ccd1aaa19bc6d48db51b7e2cfc59c8005004228a47b48d6912722cf42ad8e690c8e05141a4806d13ea2d0454a8b3b19c632344e6896b1bc2113437b87331ce61cec3c98023167e2cec0028b3d168e00445a28b41167e2cec0108b39168e015c4e6800514522a542ff83a5008a232c05e831301661e7a022ce69199a191c6d0814506923554337806d13ea36a46da8dbf167a2cfc6718d6912722ce459d8c8d12d6113439989cd1bc21bdc739873b0f263b440028b4700223af430681cb05d20934762899b11ae076478084dd167200845a08b4700ae3bec7688de1191a3da46b48d55199a06cc41f8f43041a0c02011cb4304220e3447088cb083e2d1475e83a51d8a11642a58b471da200dc2bf80570cea28640e58ed90c6e3d3477d81d91a5213740118421008a292403486c90c8a1b1435a83d1089e2de44358ba31292246455f87ec80d32a541788a4900d20eec17c8abf014616f4435406994522a545248a4505f22b244ba886a808b3b4475e8b411686231c6da8b3f199a24e459c85b10f8a24cc66280a904e60c32011cf4d1da22ce40028b43071a3af45a088c71b6a2cfc6aa8ccd12722a546d081850c2e09cc05483ca80232ce44e68a2916822a542ff87c7112e280456a824903ae14d405a8a5b0e6e0042010c00516720084011802116722d0459e8b3b168e167c22f851d065e03040038b45074a14945b5857500ae100c6138df705162e42011cb43071a051c5a2402196762ce459f89cd0b3e)) (q (ReplayFast.packedGroup 6 0x71433180fa81fb00dc59e80590011004e006801281f73d8416c40f79e863d3a079ce750e7503b67b48ea681cb3da40e340d79ed2272206ac6f3039503260648e18818b10c459c407f88720d8a032c06500fd02360628b3c810f28dc5a14065808e204201bcb3d168601940468b4701a2002420683a50b4607c42af803701aa021c59d89cd1671035622c8ae302ea1494016875b0442327c2498091094204b201bc0371671034659c8b4300ca2d1c0468b45006f1f1c59d868914322bc43d3803711c21f5405e82cb19a61cd42dd8c3b0fc20fba046c065167a2d0c0028b47010e2ed400240879672029c043808d004a2cec01b88e10c6e157c1d281f10b4619d450c8af100121e6c4cb83ed054a0c8c0688abf12a6035416a86911942227405640d5950621ac165813705ae1cdc6498117013203b2068cb3b006e238431b8a830cea28645788a290a9202cc630820b12ea1a44056cac719b9009659d803711c218dc50c8af114521a5c58988df12da0ac4012857919922fb40598afb13c2039415d8acf06fa24641628c5e811b168c0c38628810f2ce459d867514322bc451487c703ae219c04388e1016a2a0c059886b0c6e0cf439b8b03161a02341cf40a796722cec33a8a1915e228a45a287c703ae219c04388e1016a2a0c059886b0c6e0cf439b8b03161a0e7c046cd1b10de1e445a440878b460232032c087168e2ce459d80650b4633346718c8d008e35a43af881101a2378436d8eec812f011c6b4875f1022029c59e4087968e021c59c8b3b00ca168c77d8ccd0c8e338c64680470dde35a43af88111c323da400581f10d022d1475d88ed01a2378420980f7015a3b4406a808700ca2ce459d8b4701a233343238ce3191a011c3778d690ebe204470c8de10826002c07b80ad0b4607c43408b4511da3aec1d48a230cba3bec7b48e7f168620dc4338ae51cd6025c07d810516be238442887410f461f6206acf3d01a9034659d85a303e21a045a286751686286434a88610f4211642ad867f128a24ac66e406580ca168c0f8868080cb2d1c032800516722cec6468b43168a3aec2d186f301a202dc6f081f101f9034659c8b43168e2d1400285a303e2034407e8de081a307c459c8b3b1686021c5a38b45000a168c4768ebb1df633343238ce3191a011c3778d690ebe204470c8f691cfe002420983a9144609e41cb80fd08b219fc29d801105221afa032cda1199a191c6718b391676323402386ef1ad21d7c4088e19167a2d0c00580f301ee378406b806501a103f64338b3b14321a54430857109be18441658e0d099e11644958db881ef131412040f388261f8c12040d1845e12d45df8e2f0035021e0f885a308b2384c0438b470b462d0c59e8b45000a2ce459d8697142a00cc22c80f316be19d42ad89f70a7625141d883b311c2042465087a3158e1602043c1f10b461a0404340b391c21e2c05940a79d422f2c090408783e2029c59c8b4513da2d0c46f8b3b167a2d1c04380fd0155029e59d8b390d2e2d0c50a8b450b463aec0198ccd0c8e338c64680470dde35a43af88111c322cf47b48e7f0012368407b8b1b1bc202dc20987e304820ea40568b4711da288c07e8d5501fe0ec41d98ed101a212245ce83dd183a36d40088363072e3b1c4cd88d709a6137405340ff8b4614ea07ec5a3030e18a207bcb3b16721a5c5a18a1511be2d1434d8b4681db0da43b240e595962ba456440ab83222d144ab89ed10a2197457280ab150603946ab878b0c3a1e8c1658c570579039e59c8ad90f8e2c5426f8843199628cc37f8b3a81cb2d145728e1a81c3337c6da40a789a63d3411c80a681b31dd426f849510c21ed469b40d58cc63d3436d82e7022103465a38b4513da03cc4ab83e1168902a616881a30152161a063c7c714522b5458a8cca8187334c59d40bf968a32ac4588e1c817b1e9c4038c1a81770c74204841a816f368459e8ccd0c8e35a40ed8da919c60f8c03f40b590ce397a055c851015502ce5418334808f011c59e40ad968639fc147401d967a191c6b481db1022378400e8eec81571ddc68b400983e20022053ceb10cc603b2028cb411196014204bce731d1232ec13c408783222c6c04f80eb03222c6c350809f01c2158a03fcb6d177e0fa203dca73132500ee01d82ce808b03246df403380f62cea00ecde108a623dc6aa400988b200240198b39003a16945a08b151c262d1432e8a0116762ce442185ff0c3100ce5a0800900662cec0bc83af168900ce5a38b41012e2a2459c85ff0012214459f801d008a2adc5608b3b0cea00cc34582c080672ce45a08009008a007404b8abf167e2cec3268179168a156458983a501ca37f45a38675151217fc4288b0d05e62adc56085a5010e217c019842100761d9c05384470b06195c03f82cf097e28f2053c7b116b600dc5a1403b855a07840bf4033968205e45a28dfd15122ce42ff88511a3e23cc019803b017e25343a9821702fd021e5a08b3f0cea2ce42ff87fd1696202c40281e70f8a23cc042842113fa0b3c3ca80871a61025e04b81871679025e00e85a50c510216146826702fd013e72a8564808b2cec5a0800902f22d1400e85a50d0100ee5a08b390bfe2144545804e80672d0459c8d1f087a310a00ec045001202143d68b39167a029c00e803b1686025c5a08ae10066329c544876e8067) (ReplayFast.packedGroup 6 0x3d344cb80bb052a0a2c768802b098e2e7469484dd14b2009c6e583dd109a377c0fa876705fa130c1ac8727096201c40dd8ac70c0900665898697003100ae1a2892d07021772013c647008e1bbc6d0806d1bc2104c0778b9d1a5235a459e8dcf1d3a3a6c76c8d051d6203ec06b845101da3d7c07b899d0182235c6da807e80372d140058b3d168e031c2d181870c5100664f68d6d0199002e2d180fd001611a400481f91679002e00585a308a9004615b85730866147a005cebb168a168c00480fd11fa33343238b391676323467180470dde002c7a68b3d1ad20f8c00c80111e7a00143318b4711da2e540bc8e6b0036277c34a8efb1bc23b4431e809d07660ec41da889d132a104c3998a93084a29640728451038a03ec3a48d29173a39dc3068e03003a3a0478b8e54803707c45a28011013a006459d8b39000a2cf45a383b1076632841da8675004e214400480fd063a116429085a30ab6337c00d81ed13ee25142c385cb158e01ac300802b17e200d437582a31106295c3294027801203f422c85a3040600fc2c381f6802335a459e8ebb168a168c00480fd11fa33343238b391676323467180470dde002c7a680331aaa03245a388ed1da201ec6f081f1082613140298efb132e0a2c0088b4500362cf2008ce8115722a4c04683b307620ed42448db5002201144068ae5172a37ac6ab804f004d023677d8ccd0c8e2ce459d8c8d19c6011c37780c9082635a459e800911fa3d3442488b716b6154410f84331aa602dc6808dcf004d0046666864716722cec6468ce3008e1bbc6aa80c90826002c2628ab915263a046b48f4d016e0044013405388b22ce459d807b168e1a5c0f88b3d0b46002407e825500a62d145a3801b1679014e76b81f1063a19d41d983b107d632844cb827d158e0adc33280530bbd01ee22c8b47003220cc5a28b3916761a5443081f101fa2c4403d8b1b00120c7433a8b3d0b4602742ad8cdf03da24ac1d983b1128a26342c385cb07fa01ac1a585de80672cf42d1808d00122cec59c8b47167a006401986750b4603f434a809e811b061c314402781e639dc5ce8d2909ba3a7474d8ed91a0a009a03dcb3b0d2a19d443089c309be0a0c05585710e0e2bac48a892514f21c9453a40339636061c2d18628804f3ac454680e501fe114200ccb3b1672006400280271bc21a547114027801203f40498b39167602b400c8ed1168a00140bc8e6b0cc63cf46668647191a338c02386ef1aaa03245a388ed1df635a459e8ebb0b4623f47a6841300f2109452c80e508a2071407d87491a522e7473b8e031d02006e22c85a301fa2cec59c81f1013a156c1d983b1128a328456380aa8033116400c8de10b462ce459d80ad01fa024c0048b4503e23b445418b470cea3bec59e852111fa006c34880bb132e0a9414a828b00f63a040198741043e086c2a08547128a13541d983b116ca172c2c38ca10c02009c3be81e30069006e666864716722cec6468ce3008e1bbc0568d550192002c00c8de1082613142d180fd012600245a281f11da22d1c4768efb1d7623f47a6801b1d0200cc55c880d106e2a4c7358e031cee2e7469484dd0202341476c8e9b183e37ac070804480f7219c0594033999a191c59c8b3b191a338c02386ef1aaa03240058413098a2d144768d691d763d346d080b70eae2a4c0778b9d1a5213740808d051db23a6c60f8e9d1cd613440088a01183a36ec05f401b89fe2a0c59d8675053e219c50c8033016625746bb8db900361fa457587df1386353c7318c4b189e1d1c492890d00f5006e59d8a190cea02ac4a980c310be1f6c3f389bb11661cf453984f68033116459c8b4716762d1405684df10c226943da800901fa0c742d183cd00b6211c3ba84ff150619d459e809d076a02a41658a6104660064375882b086a35d43b08707059e2bd43f587df11661cf40d684f680332d140498b4711da168c59c8b3b015a03f4004831d03e23b4475d84df10c226943da80b51d0223f46668647191a338c02386ef1aaa03240058775108e2cf434a83cd1c46368404e80a90596109c73589f514222a4c04b805b1df635a41f18f4d11320064717801b1c0639dc5ce8d2909ba04046828ed91d36307c1698ecf183a023405f8db4815b024c5a38b3d030e2cec33a85a30c52168c07e8b3b00122ce434a809e81572cec33a8d4f123a224204fcb3d007e05342c381f11092154415081870a42218445b80bb0ff21bac21982a704a632740e8838309fa14b40e1849d094614fa049cb3d168a168c07e8b3b00122ce434b89ed168e0c7404f8b39168a2cec5a38957119e3a0400480fd11fa33343238c8d19c6011c37780931aaa032400586970d7639ac4fa8a1111da3aec06c8de10826380c73b80f51ad23d3405580b7183e3a6c43f8ed11db2134c26e81010472235c4a18cdf0021027e00286a515fe1c4430082d70ab6349c2c382db0fe9024e59c8b4513da2cec34b8b3d0b4603f40048b470cea284c4ab80cd030e00fc47388e5013e002407e8b39007e168c5a2818712ae05340f88587109215ac6ab80930c51027e002845904061a943d1809f0b0e18cc16d8e4d110e15fc056409392ae2cec50989ed0d2e0f1426f80931c1a1d9a03cc647008e1bbc00580c913ea104c3998a9301aa3b9477383d30c1a274403c41019d622a34072835d01ff))) (q (q (ReplayFast.packedGroup 6 0x4c04e83b10766161c16882cb007e25a40fd8b411a4e2a2408f403f96862294503403b80022cec5a382af167e19d45c982b3002e1dd40098005001607c414985a301be03ac3de85eb0ffa27bc0b6817700362d04544801f0dd628645a18521006e00d404d8280806f2d0c5a3800300c616140e1817f00c20c0c1ba403588b2002c27a84b105fa364c166815718e1006e22c8b47167627bc59f86750ab610540138cdd048e007c34a8003057201bc1f8400196762d1c1578b3f0cea0acc002800b0ab6005c00981f10526168c0ac8a8500e6028c00082d10a1e2d0c50c8459125625140aa8db9129630644528cf50bd60b2c4f78cdd048e05f405288390006006a000c1ed000a002c0f88293150a028c2ad815900e608b406d8b3b168e0abc59f867517260acc00380170eea004c2d1816908ca161c1648b411256251474280011512055458a894f00661ee40b687fd04b6204c01780df02fa1f5c3ee837b06522d0c034804c805f2d0454480cb059637f43058107007500a608e811b1716012a013ca19196e357200fcb470de22e2200ecb470cea11dc6ad8952802f001413a8b3c8027001400581f10526168c5a283a50abe21cc20880a10102005c0ad83bf05e233fc05c82cd005e004c00f8b46802703e4021804100522d042ec845d062617343678d1f003a005419488d50025007e002800b168a0e9400b887308e600140058293168a02040f8855f074a104405083bf19fe005c05c82cd026604d40018e41019e168c670801f168a001400581f10b462c7c1d28b3b08220a4c040855f01420efc67f801701720b34017805700ce2d0200fcedb07fe034c220844304ca0f5c1ea805504a215dc1314007800a002c0f88293004e001c5a283a50abe104472080a10102133400b807712fd001e002801f1686001c59e4033967e1ee45d7402b8ab63b5c6038c2f0afe2cfc3dc89ee800f001c13a401f967a001449e8b3f167611a45a38a190cea09d400f802b03e2168c2ad892b128a091c50388310f6e1ed46c18570803f00140058b3d127a2cfc13a8003005607c41498b3b0b462d1c33a8aa30066001459e8275127a2cfc59d801f0456286403e8b42806700cc76d857c80672d0c3078a190ae2046c5c58835104200b43c3878102b60ae42ad845f19da125a016cc51171620845f5402b800a07c414982b31ade2cf2013cb3d000a117c59d85a304ea24f459f8027000a2cec2d182930336080449e8b3f04ea117c2ad81f1074a2d145a380070cea25145a1889100b2353c4818050804f273478c402593d227e2011c57f15e227da00cc01902ae124a00acbcf19860b22006cb3b002a2184006401d968a0b944c7400d85260034047809506fe1c2a00dca7b07e100660418088802f2d14208817080232cec35486388017005c59e400988ea122c2a04005800a002c23485b4800b168c59e801108b200140058b3f02d615dc00481eb061e156c1d986670eb60abc1218ed3042a024464f4011968e002400880190b46002c59f81fd167a0abc59c8b3b02d615dc54e801b168a251c02d86db168a168c59e8cad108e0abc0b58bb50f8e2b545a18d5714160b3c39e878f032a01d200dc3ed0d020ca443e401980162cf40608b3e8023168c00580110db62cfa008cb470b46002c59f8b3d0022157c1d284591a2100460058b3f0aee07ac157815f00ba2c4c59c8b3b0d2e00245a2896313da033419488af07d60c3a005cb3d003a1164004801b006e168c1d2840d16b6004401b801900360e94004840d00160f0c0ba8559167a2d1c59d82e100460de43ad802d01220b32008c009006e2cf42d1801b074a10345ad801b074a168c2af81f10a9615b40058a29001200dc5a38af116760044170801916721a5c4b6857900460c0c54189cd004a00ac159802716262e94630827c804f1a7c567802680572d1c59d8a1312da19d429083a5081a0a8c33282ef010e0bb4122402790be21a418e840d080a265c563842d1942348c04c8307102d006600d83a5001210340058b3b1672009c56c85a3006e2d1c5ad81d716260d9c00c402780162ce459d801b0012001456a8a290b4600dc18e8b4700320fb200dc01b167a007602c800880372cec59c801b000a168c5a2865d00162b643e38009167a034418e8b4715e22e5405e8851003a009c5a28b3b167226f40428b68804f0b3c2fc86191c9e0ecc29e83b119422b1a00ecccd0c8e2ce459d8c8d19c6011c3778b3d01a2009c6aa80c9001627346f08413168a006c00281791cd600245a38b9511da2bc447e8d6907c6168c56c86631e7a1f1c75d8f4d1da202ac03c8e811c0639dc5ce846b14b2007459c8697068200aa00ecefb1a521d2407d80d708a203b47af8c171a0a3b6474d8c1f003a3954496808516d1009e005801b168e00142d18b4501ce061c314401b8012006c02c8b3c8037116459c8b3b168a002c59e8b47018e1f1c00d8a291a1e2c0c5868b9515aa355c2d1802680572ce442880bd049d009e59c865d00161e9c59d81f1132e0a941488a830e8202f41f782cf101617e43be861913f6049a00dc01b1aaa33343238b391676323467180470dde36840368b450016002401b8b3d168e031c6f084130fc6029c55c88ed1d7635a41f180651d0203bc07a81f115aa28a400c8efb0f8e355c57886750b46004418e852111fa) (ReplayFast.packedGroup 6 0x2d1c33a85a3000a005420b8911167a2d6c0f6858703f6143c6ae801d0eea007c2c24021967a00140f882930b462b9c5cf8bb9033211b4730401f823600b200ccb41168e2cec50c88cb0052334a00ac01700262d1c00080c703e2168c01080150a6227da00ac0150ad6168c0028293167a00841d983b117722cec5a38675002e21840018b410002001c0f88945147600ac00b801f002a000451d8005001607c42d18b470ad625141498b3d00420ecc1d88bb9074a2cec33a801710c2006c00980031682225c0038a8112222a1405181550dae270401385850232006446581ed0dd61f0c5a1401f8eea000400a8a47000a07c42d18b470ad6251459e802107660ec46508d43054e0adc00980c7167619d4430801b00062d0444b8a81003e1bac50c8e3d03da2d0c2c381fb00d6349c6ae85df009210641c98504805706943db80279502383441781a4802b001401080130002006c0018b41112e31f401385a3000a002c1498b3d07660ec45dc8b3b168e19d400b8861002600040018b41112e2a040f8855b004600541138f45034a0b440ad87b70f16292a013c0130002000c5a08897003600841d285cf0766005c59d886115022d1c4888b3d000a168c0b785851196234c08a810d00322d0c4d586eb143a20e441088351afe255416b87c305e9008600b8013168e000406381f10b46156c424401b80261f1c1da81f10b46156c4244019822a0434057400d967621845a08a8115662d3c0128b63168619543928e0d01163cd45bd883912121ae2001c001168e005c0098007000a168c20a801b005600841da895712ba25642b3800300320fec3c58357168600341948a8300661522010cb3b168e000400b8013000e00bc5a18867004220e46e08d7e804300ac00b801b168e0004009802f1686219c67a8021018e2cec33a88610b4600140138b3d03e208ac33d80710062161c01a8b47000e0004009802f1686219c01580210036168c0028415002e161c517876b05aa003444782cb150600cc04540359cc2067c1234031864e00f40cc803080671cdc4118b60805f008400b8013168e000400d80c70b46001459e800b03e20a4c0788587001100ae010801700262d1c000801b018e168c002800b03e20a4c1688587001100860f68b3c8037001414985a3167a2cfc5cf8ae70332161c18740098ab63a140048eb880332d1c00980050b460ed44ab85671c220b5c649401196762d1c33a8adf19ea091a007cad50e6e2ac414d84590982385a000c0011679000e1da895716b500065a38017000a07c459d85a30002350c0ca81990b0e000c00782d501ba03a433886a319423a1474c86490afe00442d180050002350c0ca819907e9004659f89ef10c205cc50c8ecd1cb1003e2d180050002350c0ca819907ea000c2d180050002350c0ca81990b0e061c5a380170026001c0f88b3b167e2184011800f0b46001400581f1168e2cfc01180171676218400180011a8606540cc8587030e1dd42ad801305263ae40ad8019000a07c42d18b47167e008c59d801710c2000c0008d43032a06642c3855b003610545ad80110066212200dc0050016156c1498eb902b607c404a890f0b462d1c59f8023167619d400b8861000600046a181950332161c0c380070eea004c5a08a8908b202740158b150f7200e400f87fd1cb2204c5d38a35005d00665a18a19140e36e4452876b183204a422c87bd0056006c052400f9d0a00cc008800f19263842007cb3b167e21845a38033129e19d43ba8b411512003c5a38a191b7221bc052400f968607ec72c804302ee007a001c5a3000a00046a181950332161c2ad801303e21f1c42440018ab6004c0f885a300020ed43e388488003168c002800b03e22d1c1578b3f00462cec33a8b930566156c00b829300020b543db86a30ffa27bc0dc8cdd0022243c11386eb143209840a88b4303f639646ae840b0762161c20c825307e601ac289802080032cec5a382af167e19d45c98007002e1dd4002855b002607c42d1803b0002253c464813900062a246fe8a6d14de11c45e88ed7166a07b400783b10766161c16882cb046a281c6ba8b430dd60fcc0fd803500d612a41b94003802e2cec5a382af167e19d415980010fee20c440e813900761dd4002800b03e20a4c2d18b41082a009c4a581730cf60bbc12881b51b0631c44878b4302a206bc04d809504d60c7416e85ca800300ec0008b3b168e0abc59f86750566001c00b8775000a002c2ad81f10526168c007845903da000c00282b3055e000401d81ed001e05b459d8b47167e19d45c98007002e1dd42d186eb143228740138b43168214845448dfd008200645a1816d0076000459d8b47055e2cfc33a8b93002e1dd40098005001610ac01b87510c4a00d41638aa11aca10a415f803e80330a74537809d10660ec41d987fd07e600d2001c0431682105400c8003005627bc0c681810766161c40e88310f0e1e14649803d0df61b0c15c805e8007001400581f10ab6116400c8b3b168e2cfc33a8953002e1dd400982930b4605cc2c288310006006c0ad8c9e80872cec5a38b3f0cea252c3ba8a891bfa01040b988391afe08d4536404193de06340c0803f903a2f5a013c415004d003e00b8b3b168e0abc59f8675000a002c14981f10136243c12f8d65103a1ee42ad807302b6003c01d80010eea)) (q (ReplayFast.packedGroup 3 0x225c54082d5012a038c0078bb50011003e5a189f9111213a448782310aba337c58a8039147235e4324800e801b004c5a38017000e2cec0018b411222000400282930b4619d400a84171402004416a80950766031401284bf07f62d0c19488670019004600c801300062d0400b8b470002031c00d800500162cf40f882930b46008400881ed1679004600e8e0d16762d1c33a886115020b4400881fb0a1e349c02487750e7a0e440d48783103a02c2008cb431432219c0118010803b161c0044019968e07c42d1802316762d1c33a801710c2006c000800316822a0400980191686004c00180011682006c00b8b3b10c2) (ReplayFast.packedGroup 2 0xb462cec002800b052607c40038013002e2d1c0008b3d0006006c0068b3f15ce2e7c0cc819d0b0e002400785a3000a002c1498b3d001a2cfc59d81f1000e004c00b8b470002000c00d8ae7033206745cf8587001207fa007cb43176a0082004cb411222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000000600000000000000800a0084000000820000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000000600000000000000800a0084000000820000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000000600000000000000800a0084000000820000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 59, 86, 91, 101, 103, 115, 173, 174, 230, 235] 0x840000000000000600000000000000800a0084000000820000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
