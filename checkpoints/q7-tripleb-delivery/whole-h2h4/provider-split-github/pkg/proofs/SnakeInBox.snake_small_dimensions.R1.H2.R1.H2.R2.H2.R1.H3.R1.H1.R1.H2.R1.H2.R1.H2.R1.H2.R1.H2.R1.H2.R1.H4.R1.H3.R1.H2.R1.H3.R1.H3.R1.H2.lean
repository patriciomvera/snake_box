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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16361d883b305a114c629889990b17270416b45878db62ce22c2cb3f0aee02bc11d45798aee15e43fe45838232046c16a458197461f622b3c95912ba0b4a225c65d0896158620a8b388aaf02bc59f8af1168d14c65a2899505422662297c3a707460b42295c09701dd14a619284448a270eb41d582d08a0f0e041c382d48a033f3c7ef4437886e38b227ec4371c5513de21b8e2889eb10dc71344eb886e3892189c3131a8913861898d4289bf0c4c6a044dd862634fa26dc3131a790d661ac8d3689a70d6469a44d186b234ca267c3591a6113361ac8d2e86e30dc468c44c786e2345a25bc3711a2912b61b88d12893b0dc4688449b801634221dcc3b9196d12361dc8cb489170ee46594487877232c21a2c345192d0dae1b58c8689030dac642436f86de31e218fc36f18ed0c566348315063e316a23ec31518ad11d6599889a88e72cdc3a7445596661d12229cb370c35114659b8618889f2cdc30b444d9666181a05bcb35016d012e598804a8897198432e8442888f2b6432e87d8888b10341fd444396720124077444185ce19444b28646886f38840008e2287d32014403880910160b5c4a5894d16a50f960de8b3c87c3025c04743d7946628d416943d5962629aa0d7c1af0f0d00e65a0836100720da21e8c78517a61e0a1e7cc8f1922029e32f80a716890dc668682f91a1d0d666958d2d02db05b459e43559a362e1468e43359a8e352418bc19d16790c4e69c83071a750c4667c8cf7199a2df4667400b9976002c1d783b919e60c446538cb7198e002c1dc834519e60c4467a8cdb19ba33346678cc3196a0f3c652431199ca32745bd8c9e80170f441ea83b919720ebc655837119360dac646835906260c5c19a83550622002c7ee8fdb1839002e0058c2a86230c4461c435586aa310a19ac33518a10c5e18b8c6086270c4c638435986b231fa1eaccbb19950f461dc83af068a337c6708ccd199e32ec6638cb719520f3e64b8c8f16ea324218ac315188a0b646234315862a31221dcccad060a32ba1d7c34506e232621a2c3af07720d1418f831518d631b46328c5918b63154624813f188d0ee61b78c7a875f0dac644437186e20dbc1ac8c7c86e30dac645436f98e6000c63a436b99020b9c641435986260d146374313862e0c4c62f4317866a0c5c627433586aa0cd4620435586aa0d647ed8fd918350d660058c2886ab0c4461b434586260c7c62e4313862e0c4c6264317866a0c5c61f4335866a0d147ec8fd718310d160058c26866b0c4461a431f86260c546254313862e0c4c61e4317862e0c7c7eb8fd5182d0c7e0058c24862f0c446194315862630ec18a83171fa63f4460943178016308218ac311185d0c4e18983151faa3f4c60a43158016308a189cc3106232cd4616400b9662307a004c00917a2002a187c009179e002a186c009179a002a185c0091796002a184c0091786002a003c0091752002a002c00516c6001a183c00516c2001a182c00516be001a001c00516ba001a000c00116b6000a17cc00116b2000a173c00116ae000a16cc00116aa000a16bcb3716662d3a16acb3516622d32169cb33166e2d2a168cb31166a2d22167cb2700150b36592800a85972bfc00542c9954e002a15dcaa300150ae646180068567230400342a3917e001a150c8bb000d0a6645c800684eb22dc0034273916a001a133c8b3000d0996458800684c7220c00142619102000a12bc87f0005095643c800284a71dac00342398ed2001a11bc767000d08ce3b1800684631d8400342158ebe001a105c75d000d081e3ad800683771d6400341b98e56000a0dbc729000506d6393800283631c9400141ad8e46000a0d5c68d000d06a63458006834b1a24003418d8d0e001a0c0c685000d05fe341800682fb1a04003417b8cfa001a0bcc67b000d05de320800282eb18e400341738c6a001a0b8c633000d05be318800682bf18ac00341478c52001a0a2c627000d050e2f3800282831794001413f8bc2000a09ec0070bbe001209dc0070bba001209cc0070bb2001209bc0070bae001209ac0030b9a0002099c0030b960002098c0030b920002097c0030b8e0002096c0030b8a0002086c0030b860002085c5b30011041e2c38008820b160c00440ed8a560022075c455001103a618b800481cf0c5400240e18626001206fc30f00090376186800481b70c2c00240d7860e001206ac3050009034e16c800081a30b5c00040cf85aa0002066c2d10011032e167800881930b3400440c785960022062c2c90011030e0bf8004818305f400240bf82f6001205dc179000902e60bb8004816b05d400240b382e60012055c171000902360b780048117051c0004089828a0002042c0d70009020e06a80048103034c002407f81a2001203ec0cf000901ee066800480f3032c00240778192001203ac0c7000901ce062800480e30234000406981160002029c0890001013e0428004809b020c00240418102001201cc07f000900de03e8004806b01ec002403380f20012017c077000900b603a8004805701cc0024029805a0002013c02b000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb4a24dc20504060b421d7c3cd13862d121bcc37916850dc63bc877b05a50d6622f84ef09210d5616c85ea868b25944b082d286273a541cc8e9680170d543eb831306b20dac6948371001632ec1a28cc309360c4466b400b89360c441d78cdb19e2002c68547d7866a354a1aacd651ac61f5c1aa8d548faf0dac69284d309c2131e19a8d5086d7131c3eb848b19e20dac1d78cdc8faf341c2458ced19ca341467c8b7f19ed122e1b58cd919760dbe18a8cbe86d70c541a28cc4862b122c3eb87db06d60dbc3ea83148fb70f3c64a47d78f3e328a3eacc6300de31923e7ce13000e38523e5ce4d000a393a3e4ce5b0f92396c1948e5c8f932d043e48e5b066639723e4cb43119e39723e3cf1908763c6a3e2cf750a0a3dda2aecf9f0aba3e72246cfbf061e3f021dccfc700123f221d7c34519920ee43cf83af194d0d1624687c5079e0d123e2c79f19490f3e64783cf1672028c64847c3968e1f0c72083031c7d1f0e5a18e3f1152390211dc23b167d1f0622b85cc8f7b2cf40e7805f0b7d1e7e64e80b1193d070667b8cf90e3a1c6c16b41bd8132023a055cb3d037a02ac0e0479d968217fc4f9863e8f37224447c479393fe27e45a9476d80020c8c3b6477d953229f4538476d85c60b6a3b5ca73180629b23b1c6570fb11d763ae87628ed31a4c2f985ea8ecf25a432786468ecb1a4434982d2873f0e7c49d8b408ec7237c47183fa8743264c5a2439b87420e6c16a4245848a2cfa3b0cb430a0e0b54030837a8ebf28ac51682d28ebb232c20a8b408eb71c1416b4757886a0ff20f4c1e703d20b42073cb4106d200e424c849101ce1d5a3acc583008603c23abc0bf05a913ce27484f316a11b6636c8b388ea32ddc116474f8496054c1174747908e03ca3a2c58305aa010c07c472d83d2023a395c8dd11c20b4a037c06f16791ca625e84bf05a91c9e4a4895105ad1c9613f8289174e20ea391c99516891c862ac845f0a950ae65a389b7057226b2059c23b048202cc38fc24d05a91c5e5448a8d05da0d82389c22916e208b2282c50515162d020aac1550be11c4625f8155092d170615a81870b811c3625a8b8b095d1bfe32786d28dfb1e543c88b528df71e4c3cc8b528df32cf45a1868b0a3a19241b981bd01ae02ac16a46f791a20b4a37ac69713c11bce4e889cb05ad1bc64698a3314d91bb62b483ba8ca7194c5a046e793622d1a36fc5b711e50dde1bb8b428db736046cb46d79b9609446e646cf942a2782364c89105ad1b1e4db8be3136118ae3158b3e8d0726745a2417782ee06c4169461d88b21a0a305c9b717ca26d20d2cb39031a182c3684181967206940c086d0838f2cf40e38b8b0b7d06de0db861c84670ad408b41bb967e06ec11987fe8d8b3e241858f8a857305f415c46c3855e189235fc45f0a911af615f81168c33211c30c46bb85ae22444ce46b996f2044235bc3fd177a0fe235aceb91d991ace79283091e4d1a267d486888d630ad408846798cf22d02357cbbf0a8d1a964008b3e8d1b117c2a0468b968614741bb463d8c7a3eca344c63d1f61195632a8b448d0f2354478468588b2197a341c5590a911a062a48b9b0a7d19fe4af8b4485030a045cc827c8cfb2ce442386950da919ee5a0826504ce23ba33bc8470ced19e6488890911e519de3ba86418f0208c43bf45e78c822d020c6c18d0bcd08ce11b82330ef9179e2f382d68cc7198c59c466b8d22191a332ca0b13e60fea331c5e90c52186430945e79682179c15188ee8cc3157c2a2465f8aee178a32ac3bf175e0f022f3c18d0bcd194e16b85b7118e221c47a4649967a14742df464594e23044537450d86161432321cf5b09823d72286c4e70972143429646419206243c479463f968223c45ff88ee8c7b3eb41868fae837706ec103877c8c732a24465877514dd18de3e287c305a5186e4ba861a8c6b2c345944633968224dc54788f28c632cfc5a3896d0b922bc413987fd04160b5a317c1ab05ad18b63df87bb05a5184e3098b38846b05b411a85d88c532ce442386950da502f63ba8a7280531a6c3694027806e00a40138b3d056a18a200dc01b017918ae0d881ad100118a659e85bf1716071a313cb47141e26d2312c1fd04f917a64f985e88c3b06b43bf461b92e60b4a0e3c1c71679186642c861783e209fa2eac5d51681184e3698be70da117662ec8b3e8c172d040d485b705ae0a84477460795d22bb45a945f1892a2ebc24b45e383d6178a2f4ca0114162d141d283fa8bcf0a8416b45e5968e26d460589ae85730ae416b45318a622d122f1c55b0a8d17864bc87bf0d36191a2efc8cb14dd0dee5a1837b17620dda1bdc37b1685162618685888bbb10d45a140b181622cfc33c8b468bb70ad414345d98f7217222ebc8470eea17422eac8c70ba7222c47840b7967e2d1c33c80b68ba317fc544877e86430c8418d82d08b9f2d0c16b85b7114624ba052c0a50cc22d122e6c491093202fc25e82d48b972cf40b5851907c909ce4d682731365172659f8af10fed171e0b584aa8b8b1e2c3c8858a8b870be439a87710e5d17061438ba1050116fe0e08b3c8b772c145698a97164516e659c80a1052603ca2dbc93912660b5a2d9cb410bfa24e447a45b1968e26cc2bd84590a9516be36b8b388b5b15dc29f457b8af62bdc59f458b937a162a2d4c9eb13c62d4a2c8c41507f6) (ReplayFast.packedGroup 6 0x3be24a9cee11df125467718ef6929f3b8477b494d9d723b3a4a5ce911d4d24de7498ea692673a4475449319d263aa2497c4df1cf510de6f88436925b37cc21b492b9b923772494cdc71bb9249e6e48dde9227367c6d8400b8016363a488c00b1b19243e674849c862b243c18a8cc0921f32f466a43b99f6e0ee2270cfb50771134e7db8fba898f3ed47dd436b86d635da23ec36b1ae9002e1b5800b1af10dbe23e8d5c86d7243c26384e109a60dbc1b58d26921f11f46b048f988fa357a1dccfb9077118f67d5863c8abb3e6c2ae48f79f321572436cf9710d923d67ca886c8d8b3dcc36247d59ee21b123e3cf6d0fa91e7e7b5879e89fb3c5c27e44f79e2a13da359cf130d661f1c78f46b38d663caa479cee911e33b4c477cebf11d33abc471ce99106f3a0c3e5c7c31cd9137e71e84de89bb38ec26e44d19c7213423e4ce35099d1f0e27587c90f9638cc3e18e428f971f2c72847c98f92397a21bce03086d12b670084ac890f37fc24347cf9bf61202275c8db09d61f3c6fc88371c111f3e3e78e1691b7378c462cdcf118736e4460cda3117f365445ecd7f09b735ac266c3351aad127667e83ce866b1f1419a84db099a347c67d849c866b0cd46a547c599ce140665e8cd0863f315418f448d98a60c7a1dcc501077212347e243b987723f32280c5010f8a12347e147c587723f2a362c6c51f0e1f147be46c58d8a3e423eac7d51f0a1f147bd47d58d8a3e3a3cfc79f1f061f147bc479f8d8a3e3227ec4fd0f8e3c8a27ec6b31e5d13de27b87c71e4113de3598f2c89eb13d43e38f1c89eb1acc79444df89be13d43e18e4a89eb1f2c72c44df8f92399a26ec4dd09be1f0c72444df8f96395a26ec7c91cc9134626884dd0f86391a26ec7cb1ca913463e48e62899f133c26887c31c8913463e58e52899f1f247304437886e133c41b8e10899f1f3c70f44ad89fa12b441b8e0e895b1f3c70e448789ee121c41b8e0c890f1f3c70d448189ea120441b8e0a89031f3c70c447d88fa137c1b78d2309a111f619a8d4e879f0f3c26e84cf095a34821e7c3351a990c7e243879f079e120418f847d0fa91806300804916711ec651887390f621cba3b4cf0f082e3c3221fc43f1686286c5a3472d8bd61cac16986110ed1177646a88db119617741fc40b381662cfa325c2e7015e1cb20a4c2f9032e05940a4464785ce192c32348bb861e2c0c591408f85ce025404745df9512177a21dc43b13ae0ffa3b3c2f908ba053c0a4474395061d0c3c2475185ce1d9a3a7c24b02a61d443a746bf8ab21afa45cc2d90ed1055625f81548c6b0be40ca81670291002600486348dff2ce434c86fe8bc30b9c33545bd85ce1782220c6ab0f56110228dc51b001210cc2cc85bc916f010401781168dab2ce436a8bdd0b0d22d613f8b93050522ce2a38bc10a8522c62a48ba10a851ae635c811484e709cc5a340d9860a03623ffc7ff167d1fee3fd8b3e8ffb1ff459f47f98ff22cfa439c00710e50eee1dd8b44910b0004442430d861a2c02457c005118916d618785b481e703cc59c46d38da62ce2368c6d1167122b636a8b388d1f0c1434748ab93362d12453c9b5168d22864d78b46913b26dc5a3489b932e2d12239c16d08e50b6e00082da912726645a2463b800618ea184c309144d222647c8b40910f23dc5a04883925e2d0a440c2f902910ef61de8b44877f0efc5a243c387862d121e0c3c1168914b6173808e81ef03dc59c40ef81de2ce2078c0f1167103d607a8b3886c30d845a0403185b200c20e1c1c316790d7e1af8b408633001418c4183860e060a185c30b0a5906fe0df8b3c810f000c043474d82da2cdc3a6472f85f21cba11fc23f167d09061208b3e847b08f459f424384862cfa1bac37516850da61b48b4086cf0d9c5a0436386c62d0243fc8ef168121f64788b4090f70c3c591487991ea2d021bec37d16850dce1b98b4290ef26cc5a34605935a2d1a264c0091651130e1738646896f00242de448b898613245a84049809218145a0436f896e122c6808cf919ee21dc2458d01062233dc67c8d030e1633946748cd319760dba43bcb390241122e245887710f2122c65d836f19aa32f4243879f079e120418f87d508fa314c5b48c5490f3122c6678cd319760dba43bcccd19a632ec1b748759dca1bcc7734871883627a41fe467d967217fc33e446388c60b422cdc0090b3616f2437ca73180229aa3eac7d518cd15762ae8fa290db15747d0448b891633ba1e7c3cf19251e7e3cf8ca090d723cc5a041bd83de06f2433c22b170e08ba1c4ce9507123a5a0dec2e7074e06f2406cdcb101a373241fcee513863b9a407cdcb101e373241bce07057a381241acdd91bb6372c6e68dbf174a36da419ce9512763a5a3fbc7f7167d0d961b28b40906303bc59c482f82d612ca411cb4106d22d9c1b245618ac2110a410c58d0a95207e59f8243047612cc03b8728903b2a0c3b54819968624bc25888a9168d1e6e2db879b05ad205e2d18288838b071459e4803857a2cf4290806d07c920060b38b3c8feb2b4c5668b528fdf0ffc5da83f88fdb2d0c18e84350ec11fae176856909211fa64df89bb16a51f9e4ad895f0b591f9617484bd09291f7e59c80f716ce03ca3eec2ed0ab212423edcb3f0492090a201c407085a100a2e4cb3f0cea17223ebc51d031613922f5c7710eee))) (q (ReplayFast.packedGroup 6 0x123257ccaf915fa2d123b4cf0f1e1a2ebc3b48afb16812ebe2108b3897530dbc1b54a1f943e2d125d3c5b70e4e0dea5d1c2670546229a02ec05d004e00c2528ca5314a20b5a291c5230a3229ba032c1e100ca071a5d0c19b033a29b25cec5230a3229d25cdccf9024233da5ccc41108092b0e5a28ac3168105c65a089e902e128ee51d8b3e97232c4c5148ac897172bc457b854897130b4c2f5873502dd00ee01d8030970b1cd43bf4a4597b622b2334cb3f0cd229125c0c7070e122d4a5bfcbdd0d052df6013805b006119be28c84e48217124c248810b14c9178633785e096f7066c5bac2b505012dbe2ff8a890bd619025b4c2e514150a66435829910f92d9e59e806b167a14840b5819907c9282e17f82da940f0a8c13386e68843281c50584211681281e5038b4496c715342a5408987ca02244c34abd968216dc55e4ab9957222225b0c38f05a92d7e2bb854a96bb139c5a84aed885e2b9a004caed00112d6e5a38af10cea18125acc6431ec115962b285b496af3d3c7af4b559af607846be43cf9b9620446e6431589fe158c2da4311862a0c441e74b4f809217fc0774b4d864e0c8c5854b4b9d3e2d267398e888f1f35ec3c78d7c888f1cec4288446967703cc01a80ee966b35ec0e98d7c9667299424c41ab968e06ac59f46c78d8e2d1a257c4af176212ca511c5fd14462972598c73b0f1e1e12597cf411e9d204e40982d685eb2d141788b3105e92abe5588aaf14d92cb626384e0965736846d44b2982b2089a593c55b0a952c9649c8a5c95b717ac56d4b1d94662c72591cdcb10263732590c159092d082e3fe820b0fed002654d8008963f2a245364b1d9116221258bc523167905c61788170961f0cc419682d083f707e40fd82d0961707b40f782d0960b02b406c4b0180be06fa57fcf4d0c8625ec7a98f6111e92bf671782f31c612a3e5478b4695f73c342128f0e95f338bc1788e30835719b443b81ab0ff9299625d8a6482fb22740be860495e712ec5734aef912e292a573c29b051e2d4256fc877114619b416b4adb8e621cba566caf10cea172410587fc955720145554ac3912222241518682957b0b5c0f4889115732f5c44340a5814a19740774ab38e5e0b4a0efc1df06152ab615a810e9557202c5a94aa99dba3bca553cef31e092a9615a819b04f92a8e03589b086030c0416d4a8f951e2a862c5887695270ac43124a8f968e2f943368a38951b10441fd416f8efe05bc3c24a8b94fa2a1c5a94a7b8bd629b253cc43507f129a61d782d491ef3dfc2918f8091eb23dc3e3863d11ea131c34484e094cb12e45a84a6390120b5a530c3ff176e0fea52fcda91b7d29765a085fd14b72a2452bc86b17ee21e252ac6510985291e3368577167d291640487fc947f12e428884b29477202433687fc94732d1c2c582d711462272518c64d098528be20883fe944f09f45c88282944b17f44358a2382ea1e02510c253042a1ffa0b8c87d02e2222235dcb450a62162c32d86ba943f162c16b8891115528760f88a1b8abe15023ebc4f10fad28565a085ff152a21f2506c6710985143e28784e4940b2ce450085ff1672197442886d293f30ad408949f59082275441d42ef85e20bbc5a24241847e2e2412041ff840207fc4c344c9953613224f8ca3307ae0dc41aa49ef83ee07d44c349df8bea0d524ebc2af051127563b9876f05a5274e2fb835493a3117422d82d0829b05344e5c167110127160a6818511010d8e1b18bad06cd26de420879b8eea20ea0f4c79b1681052616881e90291029e0538b3888c71dd45418a7688c3118423149b582b2140c17687eb178a123a4d9c2e105b526c601d8189006126be5a2855f01320eea4d6c83b03fa26ae4308b3e9353156c0fa8540853f2ce414f809501dd269e17282da934b059444049a388de11b416849a18396073c16a499f81420eea4cecb4105da140c1b0499b8eea2a243b549998ab2152a4cbc2af052e061c144481d8eea20724cac03d033e00c24c9c6a3098510962128a031689261e19b833905a126165178a3105a5243e5178899914a22122ddc5bb13de10845a245bb93ea2d02178c2f111322d02187c9f1061e214c2dd48f3967203dc5b980f091e3027407948ef9e7e3d4227acf351e2213d2474ceeb1df9238e7608eda91b73b0476a48c59d363ac2461ce6f1d091f3e7378e8a8f931f3c3e448c19ba2379245fcdd11bd51d4e3a98dba917b36946dd489f9b4a370226dc4db1b2d0cd619a8d72906f35646b947cb9ab235b23e2c7c311e63bfa3e1c4eb11e23bb2275c4eb11de3b5a275c4eb11d23b0a275c4cf11c63aca267c481106e3a72240c4810f963a1a240c7c30902133c2758e368f871f0c73844818f66120446d8dfc8f671d644628de68eb31d544618dd28eab1d4c4608dbc8ea71d4c45f8da68ea7136c45e8d9889b7133426d8d82899b0cd42668d6e87c30b9c009851307c10cd624e83351ab51b1600f801d0eb22ce2335c9750c9a0b9c3d986710cd508d605882bd0469188e510889e8c3f2884311450195f21d52224cb210ea50b1e590861e80af0b1c02b40558892015218ac315121d0f3e18a8ce9079e1f1467f449d862a12742808cea8abb1b142ae47d58faa157247bc7d511ed25fe7ab8f6692fb3d647b2497b9eae3d924bccf3b1e95259679d8f4892c33c2427e49559dc6) (q (ReplayFast.packedGroup 6 0x2da619683a316d12f8e4ad8466933f2d142b4899e966b2bc459f857f17e12c760cb8be2959b2b3459f4a5791a62c724cac4ef0a0a1dd43b5490f92e6243a4c9c7ab0ca2264a0a6c18502990cae1958994905f15dc41745b9967210442dc43e1801a0f821cfc067073d0b8623682e0939724f41cd8943166911ae23589ca9127224c5a24009942e002220eca5716810c5620e831486c70d8c5a0447585e211d241bc8f9106d32be32785bd8ce616f2656cb39023216e2478c8f1167132ae0568112992f141464b480f8f4a203a654c8e711ca0b4a653ca890531329621f8a0f07fd328e27f84f916a132865308b428c17182c5a34c9f9e0a13da64ec199193701ac0184c99852a0a2c5a84c978972126264acb41151217fc43e4c93979e2d02648cb4712b62bc443b4c8392b6320a647c29905ad32362f98c1899171ce43974c89977a0da2643cae310f52cce2da8b32990b0c545a88a6509f21262641c3d708cd3206249849902b614143bf4c3183fa2d7a115c1f10455119e56c846684570a4c11544678f4e30c2232c46508ce0b4263fcaf715e2116445845ed8bda0d52407c651101d31f621a84048a4f2cf403685270b7e078c0ee8b5098f7180443e4c79912e28525b5c11316d604523b4c76912c931de7358e7298eb23545a0439f831200ea1c9c393073e2d4262ecc5d168e20fc5a24c7393da2d125b6c11316da045a638c07300ee08aa637cb3901361f7a636ceef18d7300c78086b298d335ec0f18d7c98cf01b4358424184822cfa632c07f010a08aa040c07b010208aa059c02300322cfc15880b297a72ce42d78bd30db1318e430883a98c31edc3da82d298bf08e416b4b058046008400c871f1609311e0588675188d317677283d31dcd316e67c8cf702452a9e76e8aa709ed0e7e74a839f1d2d31663af888f11090e7632085b687273a5c74a8393073a2eee5a18833168125c674a8bbb1d2d0e5e1c9839716a10e7e1cf8397168523a647484f491af25c45a346f791ae1bda62bc9ed13c131565fb8b7498a7048438d8b3896cb12fc0b184ae919f1e943398a3083231a6c32687a5101d063e0c7819105a10cce5b28b3886530ccc1948b43119e2d02628c5ff10b21dfa627c0e105a93136394807d844e01f41164c4b967e36d44068dbf1ba92efe2ff8bbe982b2ce46678c148367073c0d94c49941e2d1a582c58316091c7e125871e988f03641268b3e81b712ac06d84b292df15dc0f588b2902b25ac4b782d2901f25bc33984c28757372c6e6880f102a2d4a170c3ab05c20c6c50547c18ad20bac3e0448b823a047c245858296bb13b45ae48359bb620d46da8dbe988b17cc1aa4c43879e2c8c16b4c41967227cc2ff88ac8c5f082c3fe862f0dcd2a462cc8f44908b2114548887a97572eac1df4c3f8cb20b5a61ec519095530ee28c84b298731ab435582d296e72d141758b72986f02c430249cb832e272a61ac5bb13d20efa619c7b918632bc45644b73968a0f0c5b983bc985f21843fb468b80da1a2a612cb3d184a19265a18b3d00c614741bb804f0c9130b603086b8814f210c32e86d28147028c0534c2b8f5a2b645644c1f983e2cf2614c05f05a92de656b8ac8847f2cfc1218b79047d309e59e81c316d60712612c06d0df1308e5448a76984316ec4f483ba983f017c60ec2bf07c901d60888075021d306e73f8b431d3e3a844198e6b1185143e273850e8eb71c0c3ad40bb844e02ec115415d823a047c5a8414b8296057444040e981d20b5260cc74115061dfa346c5590d19305e27787ea9153020403d8224860722a41818b42982b12745cd4c138ab62d7a606c6a70ee618444e94c0b8abe0eea5bfcb3d02c2072c0e14b35860e0b5a57fc9fd14122d4a177c2ef16812bee1788b35110925865a28b7f113512362468afe91eb123447a47d5891a1f523b4c76912c113d657d876909e91e7e246879e8d671da435948f991ee23e23e4caf90f91134657c84d08eb323dc18f87591bd5137657c84dc925f2be4497447d91ee11f21b7c8f706dd0cd618f88f706690dae47b836a890323dc57c831f09011d4e47b831f0ea51d5647b831f0ea913ae18f8af911ee13aa267c31f11ee2be42678eb08f6723dc18f87b2980f0c7c47b87591bc9133647b831f0999127647b831f09390c4647b831f0621244e00589128abb12342ae47c7891a1f1a4bccafb12f1259657d896489ef1da427b44fd8ed23c2c27e4c0395f63cda2cccafb1e71145634c869d05a50bce504887a85e30bc41798b44858715f428a84390586166425b4bff8d321a741eb4bfb82d222025fcc2d50e520bac2494bf7832a06641684bf585aa1ca4174849297e305ac12141a18342068c1684beb8dae37625b2c0f516ca03ca449c89b17ee224a5f1c51902ce0f925f0c0df05a92f763c38beb0f012f6e6e5825f1b992f462d58b1511692f3e191832705a12f3633686e697972d1420886548e1733e43858cf68a53169c2944bc583360abc1424bc38be62efe428877e89b70c7c47b8d6909b52ef61c1838516a12ec650789e086fb141c17e837c96e32ce40788b7101e92ea659e82af02d6071259ac8c7119a0b4a53dca8914f5244614985a31169002e47b8911166a359c57e8ba900152cd623e800a95fb2cd46aa4afb9e6211c479948f79a36056c68e448d91ee2cf218fc31f0c02) (ReplayFast.packedGroup 6 0x358e217840907f92d2e7408b43168239ac1c48b4a9ac310844f683fa9abf27b43694d5d8ce632e26adc2b5102d351e3508d46913310844f683fc911f223c44c4d598ed225ea5e2c1e5178934962ae886d1a49350e4ab8d428bc3193c2f04d57980630fa694cdcb1a523732654cca9142627825b1c60d0bdb0dc42f682d294370e9450d456f860a0b5a0b1c163030501662b78b62804f009c02c4d538d3e17d436940d9941e03626a8c61113bd34c63d285e09a5f24f416b454d8a9a15b42a44d258c7a1a245964cbb8a9a154c5a84c358ea20f5a18fcd2f1a4a32ec18f44df9a5e32ec69284de89b7349465d84da891b34c424648f59a6223d2462cd2f11891d6665d8d250eb12536697894c8d6b34bc35a433599760cd23a9ccbb1a4a1d4a3aaccbb1a4a1d52275cd2f1a4a32ec61a84ea8f6732ec69287b2980f32ec6928c06899b32ec266431199760c4236dcd250db5244e6928912801734940058d9f1b6518f6698863c8d1334c43444d4f9a5e3ad26a6cd251b39352e6928d9a9a9334bc75b4d4391be350a02cc05900612e7e2a48b9f0a81351e21a83f89a8b10d41fc4c8988263222531c80714c5053e0a78880807f00fc67d4d4393da2c6c3508bb09a832c6c350883a899f16342a044819a4a34bc65d8481118a34cc267499783f6265a69fc6d71b6934f66eb8da1117934ee541877514d90f5658b851907a922fe45f84869a732a045148a6c9a6f21843d089b6805b00b402081c6989f020c0268c4e86bf2d04281835e9a6b05646714d339cfe25c47404d319f4a15fc7d34d2f9d5634bc7558b4712be3ab2697cb4507523ab241acdc5106934b63948075085e10e4532468b8d162d0a2d7c5af17aa161a695c4350d6d34a612f825b05a9349e0a789a49a4b36440f98d9297d72cfc6db8dc317d5348e2ac83a50a812f1e20a83fa8d1b167c1d2868c970f2f1c29f449589322e1c24a4d218e3e219a68fc4251681347602082d49a271054689474f95223d4a1acc2ed06b108be3a7822e918323043e44d1b85da156424c422f8e3e0b5404f822e9a3310045dc83fe9a2f06540cc858c9a2b10d41fe4d13886a1002688ccbb19ca2e6c2664c09968e1b9c60488a0982b0ed41fc42458e3e091224eccbb093a3052687c7af1d1934362ac845f0d1a2e7c2a44b2189e22c82685c41107fd342646988d905a52f1e5e385448e171ea43d582d2893b1274188870b19c9341e5a289e90d051de605180a1113518d64d186348e5f1de43974d05832e067c2c6442d885a102c1fe4035806a01341b24033806600ac1b247e585d21f945c38498882710242094d0385aa0bac2e6439b9d2a0e6c74b4af9890e37546f449cb9d2a272c74b48f781820b523eecc6b1e811f0e22c87dc8d670794143407f877601fc1e1416982d21d9a18fcc350d6623dc57c831f0f863c0a243cc35090d137e61a84de8f9330d43e444ad986a12b2496cc35125910de61a8436890330d424044cf986a133a680c55908b2126267fc46109de139267ec2af04f933ee033803099eb07c4149827e99e70a444eb4cf1967228042ff86d299df01b45564ced82b20a445858099044d33ae34a88431075322e5168c8a99d3055c25f84969657376441a880d1655339e516881c99c715a41134ce19af61e5c6be4cdf968e228c4de860a92873a544a18e9698bf05bc62f878499bb3a5474b831316c1336e3c38bd70f0930fe61f8b4499b3001416b40bf817e126261fcc3f0a612c1604d8b0498072d144de8c02816702b40594cd7849e09245a84c3d82da30f266ac01700221632669cb170b8d199e0568b6c8c8f199c323424b967e092c0b1823e99a33a543938e9699972d0c290806d06e5332634f83d6998f2ce41498c6f967204646374cc58a42171a2e5cb3d055e066c2e54c359bee0a946fa436b86d635a46b84ab38d3a277a4c2c98515652a362cf89ab874a2a3238ac17305ad1c3e387871505ad032611380c9045116ee15e8289050207944d540df93d216ec61a80df077514ae59c852b05a10bee17d82da9987210460c45c78aee171a660c513143532fe35186a705a532f65a1806d086a0dca0e8c1d1039a2d4265cc64f098530165a38605180a228206cc43f07f1020616a871f013e02046328c7101b12fb653a8bed14d532de2d3819b0511105e20b8b40996b10d458786b6868b222c1a2888493af07944eb479b962a218434a879a99671a5441d4ba58bf22e92658c73d0f0908b6116807d0182141a647c60100610c0e1818b4698b30284113497792ee2d1a601c89512c12e960af8bdc917304bc45c441388262d425bbcb7716712e160bf8c8e96ef196438186d895ef08b45bb822e917317ac45c492b9b96096c6e643c1968a0f045bb83c2924f24ac4938dcb1b9a370c6db8ba51b69239e4738a6c82ff22b40bf86d292f30a4c4b2c1f105111f1635186a707ad16660a88634807700ec16c803105a601245c244fd89fa1662268c4fd12c9121e24384d088fb11f46c4436b86d6362a2ccc59912f113d62cc8f4689bf13d457c831f11ee1f1226ec4dd15f2137c73e485989ba39e23d7c4dd1ced1ace3598c0289ef3c1c27b41af8c0206ba2bfcb4715ee15fc59f42a5854a216459c46f98f5e1dd442089ac8c93192437c4c4d8266316257dc47708f63132177c13514661cac57d82ef1109)))) (q (q (ReplayFast.packedGroup 6 0x323a11ac9430a760cbc2cf851d1a0a25bc59f87b9168e2bc427285350a7a11e424284af0e1a0584235816d01aa1634617805d00d60b5421a858300ea08d45b5496f928614ec682832f0b3e14742728479105d250e2cf832f07f210d20eac1d503b60b5249ec95b168d0d16465895b12de04bc4528a330689098e08c8caa84af098c12b8a74926739fc5a1894b12663a5474b89431d1a24f43d78c430fc33754256473995ca1ce43f08c8a86b70cfc1ad83fa9b471ebc6d14d839b06114a399c74b0e66261239fc1370e7e138270cca81119629d270bcb390bf61c144564deb96721a746f54e15962a320a688cb39199e3442709cea312993846460880d1415383650587531c19383e4198e6a9c1b20344604e0b912e23ea704cb431cfe20cc4624e07882a0fea702ca1b03ea07dc65a4e03800a298a700c40b085e0ffa16dc2050406126c5e782da9b4f369c61f4dff96863a041c48d3c9ab714bc6ad48cd865a23326d3c89112c12d665ac8da689a7310c0018d288773134c1dc4dfd91aa2c6c5374dfb8fd237e643b8bfd0dcd2ca658d86a9165137de24d8dde86570cac2c84d7595ca196c6ba46cf8d521b3a27bceef09ed1ace15786b2879f0f3c0e04df590b23a326f9cef109ed2f9611b82d68d4b2f943524db98cb236e26f8c17f05ad230e7408b431cea230c7448e6907123662270c7a114c61f62263c4c709c137be21f83f89bdb193c3914c4b989632226f5cb39140217d40534de997fa2f325e4c65b0cda1a3a330ca1b179219826f3cbc90a81379618e8c7c9bc726c42c8488f9456223a6efc297030e36926eec3110f95368e7468d879d46352a6bcced111b535ae1d28d5b881a0fea6a9c3b10766368a6a8c58d0b5919861d2866097bf3d0c7a78f630f8e15742638bdf09c1353e5728d569a93126c40b4d078ada35e2397ca2d0f6a1ccc3a5872e99d71e846754ced830e356a5efcd910f3e190c7af4b919cd2230a12dcda11b52227c12d4b63914a259a57acedf1de525be61c8dda91871f3c6cc8d4f10663a0446146899ebe1a2211fc4590ab625ba10bcb3f0aee07ac4b78217047d282e6d08755118234fc1214585967e00fc168820184021612264caf50991270e4f48d0711572f7c455492f8ada15444594585967e0afc2c247e18fc21f623dbc6990f6d0f164e183c491a32bc45c848cd8762282a31ac69d021a2d8a009c203002618d23cdc015001a33b21a2c8d1026a0d122ccc8470f35137646686931aa107b622e81ed0b3110de21b84dc925b24b4497463d886e24ba269c63d09a5131e31e84c6929b35244a64d4d9a923b2a6a5cd491d9111f623e8d4c86d70dac6a644ad9bde12b2698cd871a9532065c18c80935b07cc4d64747854a1d1a695cd6b1671223e4ac888e989b354c59c4c0d8d4234aa45cc10d11710bbe0978c4c826704cc17747c18046007c3e04b6988ae062c278866e966f193469845af8b5e2ce20d7c15b035d116e22d8b68963b23346064a57963a2cf24b3c96714ad11560ad845488a301bc228461580de2cdc30a444f80de113a685c3a51a15376e4f48bb09b1305746c48b509ba70dc46848a6e9ba305740894c2d823630b26e7c1f7012a089a6e4c3a508222982030c06102520442617cb3f0cea30ba689c55b0a8133ce2c181108bdb14540a385ec980f15ec602403f864e00fa325c0990c9529563398a54812302a404847c9830e33ca121cc070f91062618e84151a262f0468a403f831200fa109cb3f03d6084c1214dc78f4220ea6e0c23b00ee090a6decdd5117d00ce01980350d711d667688ed8888b0e9422244878eb2121a053c0a7167136ee4438c0110fd1ace14886b29653284c6c04a858ab62ca242aca01150a21526dcc9c1115536ce36d889e9b630c743ab485590aa321a37acb1311aa284c37a4da79ebe34963e3879f1a4932a64f686971951353e7508d4e891b2a4424642f396062a1442a82f2965b18f4596486d99f204a467b46898aba1e7c31e886d09a61a241dc4b8389322e0c2494da5856a0a22693c1851a4d368e0c7827e9b3f0c0c3b64d9d857e043a6cdc1fd0b462e1a697c4f51ea5114e0378452851b0a34144446588ca1db260dce951d2e250c6974287855e0a9414349719a9e25c460d4d3d9d12366212dcd3d0dae37520c1c25b03051f6e519862d0bc20f5a155cb3f05561f6a6c2cded0959303e6c28d4a94d729bc6078a6a9b333a7c6a74bef83ea07dc1684b9783ee2c3a53aca7117de29d211ecb970479365e36d8daa9b2b1b6c45e4b2d965a364e3cf8d9190da1a221c7ce95071e3a5a6c7cd29000a310a69ecdab1a79363600281c09a7b36d46258dbf1a7932266f4848681230244296456596823224209856499132d0418e8c8896972d2c6a74d8b8ab60564281846509211ece3d987c89ab70a440f88d5a88c72c54514846280b30164573432b80ce0caa6bbc897150235da6c4c2ad0221360e163860887bf0f7c0894d8193d223544f04ae395c62b745a94d7f85a6264e33889929af315442a34d778e7e292a462c8c3118935d64e0889286c32d0420a8360818b09f4062827e9ae7056c0b74d6f815a0b526b6c151110135ae2fc87050da9308e4658c228f371ee43cd472d85b21cb26b3c5ff151219026aec75b0da92f365a389c117991ede3db8d5c9acb07cc3dc829104fd) (q (ReplayFast.packedGroup 6 0x1a9c01d825d11a62fa43eb8b3f0cea0ed42cf845f035610fc5ab403b80ee117c46686c90b3e1dd40638841085a1a8c3538b470a3a066c27284ef1682141428783f914c210cc20d8059167e320c2a68b5d15ce0a9c65b849b00d600ec01888d3111631ea063c0c71285035e1bb80d706e5031e375855b0b3e10b428e845f03361394276850f018e14f429a829d0582335c23d882e853b0c045a340c788be065c2c6819b00ba01dc353859f085a031c28e84e503e22d1c22f865f167e19d42ad85471a0e15ec2b98b5d185e181414e816d06062562389c4b302da172223dc47b0e25256657d84b09287167c4b74301967e2bc433a8942818f156c5a3851d08be167c27283b512b6256460a89a90d0215045cf843f086615ec0fb8b3f178619d40b683010a9a01ac5ae80c707c9245e181891706e5052615e81488af715ec5a34c3b8b1a11aa603c8611b8d30063548d369443160c5b8484997de33021c0c2c5096d0c065a3858d05a21a041808c0686ff0bf41c0837e87231c7c1c88cd684a7094c3528a20881721242054bd78f1e338416b4a2590821d043c248c38cb613821c7ca2516810c4e6cc88c3071e0c4c69488c0979b216c3f44a6795b21aea364cb1b0d911c5659c8b4119e217fc62086590c821e0414c87148a3726fc28d4a5997de344a364cb1508d22f3429d8bd71672211c19785a514ce147468284e514b21dd421a806d105222643eb84ef168217fc6b385d110fa1b2444581810cb21454368868502f618aa5ebcb39108e0cbc2d28a670a3a34142728a590eea10d403688990fae13bc5a08cf11ace19643644ba79682280463c8b408d932d045d3888914ba1b225e6c32f0b4a10d41fc4bc3967e31846174ab996721a5442386411571221617e82d486a7222c1a9888496af34142ad832f0fae2d0454481970b1a01ac02e803110e2180443e841d0efe190444b8ba702b6124c1828728835734145a3832f0a3a065c2c6806b00ba00c4300841d0f0219045d1817505ae162c18281ab114e1ca42bd830309691f7677787dd06892c1e5e182d2818f031c0e14ab99672211c6ae4a79940217fc31f4963908e32ca4a4c16b187522ae0cd85a709c9203e0ec82d48b13018c1bb440b93fe102a28dc9bb0b1617f45e644798fd221da205cb0715a221ea0b8cb41140205c2160c57d0582146a1dbc6ab101d0d4e1818cc4868b3d343218b5685ef0c345a942f58d76162c455425d876a264c11a82f90b1a01ac01d405983360abc0fe850f00b232da11ac5671afd067e0cf823480ef0cbc03b4259816a030c613414b95722d0203bc59f00ed05260b683e481ab097412c82d481a31e343f440778ab6117c0a4851d00ee2eb4272819f068a07dc682854080ef2d1c03b895701a203541db884708be147421a8d0509ca1dd41a940d588be156c0a481f10a8103465a0807713d203445a0806d05e2147421a80d51512052a068c45f168201dc4f4855b029215044d481f7168201b4178851d086a03440678a7917ae2522068cb4105a21774544819f18f633ea03bcb4708be258c0a4851d086a300428e806d086a035422f896f1a1634540688d0505ea143c27282f708f2006c20584191a0a0ecc2ad845f047e065c2c68cfb01c604445b582c5016e01dc03c8d890ada1622600cb39108e38143ba846b076a34141a984e4929310d45a0806d0a3a0dcc4a4863f1802221a647c4691a0d322e59f82bf1279052e2348b39168234141f188d510fa180467d8b710b1a160c0fa814a829b07d40a64a7994f22d0261ec16f151d2fce0b08c3a97e305840e441738bf21b540b98bdc979b1bf43c047f98ff21fec5f98b3e94f30dcc1bf88c912762222047c1f7011d25be1978a7892c7167c0a4853b12c6156c1da845f16721a544238d2b05e214741978d050fae2d1c27287750a0a2eb45a08cf1140217fc33e8d6710fe21f40c6875b04ce299c36389ad0af6151a4b1c55b08be167c0f8854092872d1c6028c2f060630f249ecb3f0aee05ac11d4727967e15dc5f8468b815633ca29dc5a10a75065e0cb81f502ce35b206ec3030c09035606a80dd06fd199e08c86668c93035406e837486af058425f84ae82931474197859f02922ce4423835712c611a432483a51a0a0fac5a384e50eea0d4a324c35702922ce434582b500da10d42cf832f05e214740cd84e500ea14145d6879d0c911a2e0a48b390b322cfc3ba884706ae2c6435089ad0b3e156c5af435788d20d5a235c43507f10d5e0a48b39108e167c197851d0eea0d5c1d283b51a0a2d1c272843506a50d5e2cf832f086a0fe21a9c50505e21f5c5d68b41140217fc6b38db90c7e21fc393868a868b0b8c67f8235832e0b420b8cb410bfe2a24684887c829311a40a48b41065e167c28e8bad033613920a4c23513d20cbc2cf82f10a3a117c0a4853d1a0a13945448357090a235443e806d0c0200c42354149968e052459f87b9046a2c643ba88d5151227a4197859f127a0bc428e8b2915e210d463e806d06a605c4444894312160d1451a8a7688d711ac2c6494980da10d465e893b06fd250e59f8cbd0d160c0c06a8949179a0b5c183858316d6044405882bd041514ee0cd82b512f1052611a89e90b3e0cbc178851d08be250c1d983b11a0a13945448357090a23540a4853b10f9250e2ad845f03d6167c5af453b80d6) (ReplayFast.packedGroup 6 0x7220eecb4103ba22226aecb7d05a1354e0c5866e981b15a46064be199d22eb40ab4b958dae2c8c59f47038d2a196450087030bfe211c36e49598b3e1c82301c40d12b111f623e8d7b06d60dbc6aa8b951af91426282850880972ce45a086030095113659c804908990a6614c8b408207040c5a047a397c22ce239cc7a30e7133ae5a28a011b4d0bd617a8b449953255c6544c1383d6304a3a5c1310e951b260cf86c886270c4c5a1473f827a1cfa660cbc11aa523464b688d099372b946bb4635825e18d2569c13519812ace5078c9a953b04345594253842a094a0d8c9570361065e237819694ab257452a4a979aea2d123ffc86119d51abe58b8a9c8a7f1abc29f46a5967e1a943ff40b9857a02e2205ca970815245e21f891695470cc455142f395a60bca3dbc95d0f6d264e4ae89928027003c009443b883610ea534ca691dc935262cf83251ad534fe00f801908f534de22c882e99ff0af4430823a891b3cf424649c393862d12679c32d066207ec1968b0f031e05a25c8cb91168123de41f8ebd11b507160e2802f11ed33c61528847050512d625a8b8d09612a364c38a8c99df2a242ff867699af0dc41698d09197e274a660c5eb15123162659c9390c751e5e3cb878092b321045a0841b08222ce462c85ff0a2a2564435440f881e101c5324c9b887e346263dc2eb17052f561268bd494d33b9c62e8a688beb2d14176899e85332ce41698d090eca17d414c875b115931e659e82b50f7931d659c8b45082216e414980a10ad22cec5e58ce90106340a630c8511831099e132826710f1316639a8bbe985f169c61749df886a01b403a41038d3a277c2fa867881ff115c53285f081fb046407f8103020203f45aa4be1968a104404b8adb06660efc0418be0988304644784c2f865e351256dcb450822025c1dd474b8e962b6a606c09f04512f5604f8224894b129424941dd97aa21e20e6c1cd03ba0f42216c1cf08592ace46c837115652fce172849297d72d142af83a507752ca64ab8b2885572cfc0f582aa880310d42004247810a01e4123402f838a00bc1f24bc382922e3e5c781be975f19b4602468796861484036868719952eae5148d3a848b091459f4ba385fa331258fc775163d2e7e7b08f531522327c5bcc7591de92d8636a8587115a028c20d83ba934b07940ca815113492d5e48088fa90a70a4c2af81f118b121367738ee5109a214c4e34b55815616fc45b82d4938f271c4e78b528af715ec578853e879f38341e788c084bb160c245825c965720fc75e426184c20b5216ec2dd05f52bee16a82e90b9903c659c8043023603c23f1cb47141e182a120c0b10b021f643f1824095e70b543948bf2959b30dc08b4aa19de231aa501c04901e925be3d68b7887170e2c66b495982fe16da4a3cb3d13420b540b08c26928b05f42db49438aae14b2073c07f01cd23363fa8ac88d0f2ecc1ba43e99682225c5a08a810d0d0b06160894507d10c86168832117ee326a08acb4517560ef203dcda917d63714595407380e60454041807b077901ce0398079077922fe0ec8b3c90e70ca446a86b68fdb066c53d44179406105a0b1c2d50e3e058a399c12d0e651f5e2088c7c8e2b2a0c53647138ab611642a046f5886a33ba377c0b110ed1b6e59f88611599090e6db8242815f02bc6ce46c985a2261c67d46a79672280437f45439cd23822243cb390cb206d220dc41b175d11ee6bd8d7d167a2d5440740b981621bbc087408d811a02e4613447793e625b437a446b80da0ad421a8110885b07843c042f78fea0bda156c72914ca017c1568125022110ae1978c0c84b7127447c8d71181e1f2c36d825b1b421d542438d3f117d10a600c801d003e1fb2177cd0905de0b4a1a9cb4704162a8201dc32f00750c0642d887285832aac4a383e8856f039417e8374853b15dc2a142618e52097617e84b4836b2ce450085ff0da1055e0ab84bf092506c64648dda816b055c05a848e835717fc3c04171968228042ff81ab111605c20d5c699108e275428a81b50efd05c6130887c81d710841fd403b8a762ce4423803b08be14742cf87750fae066c272850509de2d042ff8a011ace175c37f81b102e234244458891071e14546f840e587322d82071c8a518c100ee01d853b1672211c350819b0eea2ce44f6845f0a3a16843eb84e50a0a13bc63a8714817f02fc24840b5818602d40e440c783d62cfa03bcb310b7d015e39d84e08077117c364851d0b3e1dd43eb819b09ca13bc5a080570b3e066c01d806d12de345421a83b118ce038c072803100b1015e59c85ff00ae13bc5a08b391402211c2ff85050b3e117c33e89630d2a2ae437086e510c226b44488b3f10fe2d1c3f38ba280af167c59c851d08be13942778b41140210d428e845f0b3e139427684ef0fae065c2358c3b074a319c1fe805d19f603ac214804b00ae10aa02cc2b51a9100ee01d845f0b3e066c287851d0eea1b2402c88411a6e1be459f8725085a20bc1608af280b3117c5a3851d0b3e066c2728197052607c421680590b1a017457d882f167e21844bc82a7056e2d74497856d0e2501662cf896e8077167c3ba80c710821a8c3538b470a3a117c0cd84e509de2d04282803b076a0974469805903fa20bc2bb835308ee0f5c2a340598a3a117c2cf819b09ca13bc5a08b470eea01dc28280c71082))) (q (ReplayFast.packedGroup 6 0x191a32dc66d0cb517864b485e08db31b6459c47bf80221efa0b2c1e702c9003e0078bee94ab04bc54e413182622b4a129c253167d1e963d28a54976323245d8432b864a167c1954de9908237a2631cb150f8a318a6afc975119d10de4938d5f086d39765448b1311aa29b245cc8e1117100f601e81991cb70c9c67d4e59862223e272bc75f1039395658a8a29103922e630888b89ca711a46a94e51967e36d44068dc298032c6c6004aa78046009400f857f04c11d9e4ad8b468c2f0a4430b475582ce1d9a121c7550485150e2a18b40891b3cf44a88769154e1232727cb1709b21912726c0b10afe36e268fcb41167237fc6778ca705ad192e1d3864a8fbf2ce43ef8d1f01e5392e21a80ae938327040bd8db882f32d0443589390b6e0694373817b02f21b423dec09305a9096659e818b09b20ce44f789870f7a09642c6809105a907fe0ff8b5e97872cf415e816d17852b365a08b4505da0e940734525822210fc566443d858a10f42924e11963e2d02121ce11048539262d18dc8815f01b4057492b925629a26ddcdbb168130865a0887910d60bc461046bd8f1e338455e457d80be1af225bc57d096d219e011801905261c7c04d81e510cd334e2898a1c9603334c59e41e1967a078459e82bf1601391e02480470efd391633a8a130c09390e2fe87809c3b07c4459468f8f4220f470e465b8cb620244e0868e85bf115c19b82df05f537fe59c85ff02fd25c66ff89711b3131ce46f88d7074a31cc4f04e418d4209f271fc55f1c7b167c234854a9b17105463e451f887a147c25b45f5968a107c2fa4c1d967a01b42908c1c986f30dc37a4cc585fe33126bbc5a305111efe00a82e31b1517863df85e0948b2cf415a8280910f30dc29646ed968a026437643bf877e0ef420d82f1110d1bce3798b4683f70c942cf84e4814f2ce435080a682d307ec0b482d08db3291436c4811825e043454a85f71aed166e67c8cf718b6314c4e542519022094459f45178562145c21e857d0b3538ee1da895b0a8138e65a08a01194d2e3e2d187c887cb2e3c1f2438d871a0e2a71bc18716e91cb651983d7146a1cb268ac415063a34522edc1870bb538d62d38b7a9c372d0c21a8e1a9abf01ec6c24cfd96721a846af448997ee33f2241c48309120d82719c41b14c138c605886269c5f2cfc352886317990aa655588f509910a36154828c9c5b006401180809bef2d0459c85ff108e2e9c3538d08935f37dc77243ad85fa12f425a4183968a0eb44d7414d88de05320a9c1cb02a6060a49bc55b08b2151a498c931126e34cc74647cb893a1f2a380c67514321c0239fc8430cba2b9439f4e2b874a187260ecb3d02d6307262bc95718ad38a66b88c0e985f2f3c20a83fa92ef25dc4b68c2e91eb218c5554417968a1a0c20b88f49c4f008c012801f0ab23622712c4591861357e6af8b38994f2d042ff8ca6970b2d0446a8b4115122e126ecca0f114a18126e1cdc31bb106ae54481aa9c4721b46c74d3d968639fc4198d3c8b1307f42c44b8596722d044f985ff1ace0e3c5c24e219532216c5a94e1f98f2251a70ec85b107515be670856e97572c545d546dd8cba1b7205eca83017926e630389b8816702cc59f4e1b96860bfc6654cb199622cf26a0c8470eea3502706cb3f10c219d41054e09967a059c658c52107c927165418775108e32c22c4c5770a7d08b62b5822c82cb05944e245079686141c290858906f92b3e28382fd06f129fe6848a6c8a4b149425b41d1950617cc6bb41cd839a07445a881e307a121ee163845090972c6453f884b13ee2b3c43d4e0580de2c5c1f24df98e821e226fbc9c71dcd18a62ff862899c7056c6714d8d8eea258a2e9ca010ba52efe54a8741177d23b61c782d691d723b4475877e941b316c3c78d8d08f52676277866e86cf00dc1b344dd8ef61372411c97514190da65a0841f008e26721b2c36908420d94300882311591dbe3b78c589be317fc3bf4cb98afe2bc42a34bfb92b6257c68940d18b8a03420d9cb411672211c2ff86a7140229e42ea889113aa2ae2022c04503651bfe3388cb889971bfc1eb44c5967e05ac40f448b82a22fea11bc48b098a132c0ae4231846208dc3ec4de98e8235da14dc29b05112fbe0a8801717de156c03e4de788b2299424b4ddb874a26626eac411169d29e653c8b409a3b2ce450288510cba2f9c0da4bc994c6162c5e482d6984b30945a140c3818634722b7c78f0ade11ea488c1f11221318e3dc8c629b8f126c2a545b5853616d26e2cb47114630126dccdf9168d29a643a800314d1369e5a3858b1146255c3f14d9d8c3630ca054c57f15e214fa013c339004d024e04980a90a59053e19c8337029e261a0aac15518f5346654c8a9b1555053e0b3814e8327169c0c9896505692e7e6fb839f86720e7a455c32511552d9624d854488c310bc2038d18829f0b44230814e853b156422c829c91eb226c4b080a301dd1b0e2bb845916c90df61be82d48bdf2fdc36143558bde18341aa423d9d8a3b7c4aa876912f62e7c47a423b847a08ea6bccc6b1af23bc24e9c77313a523765a3866d13822bc44ad8de91921223e46e888e8a8b379c2a24d8988b231ee16a872918f535fe0b6816b0fed35f650085ff152a382a6bdc89111f535de4ea877e92cb0a444b24d75962a0f5c58f4d6d874a1f5a444c2bf00da) (q (ReplayFast.packedGroup 6 0x1e3c0e040eb8c1a084c0758dd507662fda075c60d16861b4c5a387b7168203ac09f8e151a951b4e22c860d16862cfc1098cc50c6a0ecc5fb46119b0e24c475d8d991ad63a2418e8e7e8c1b084c30683b307622fda306c611105a1832308c2130c220ecc1d88bf68c2318d459f453d9ce62fba075c65d10860c745708d4719fa03ac369421388b2084c401882d168e350c30883b30762084c3db82bd00de341c641853d05b22002683c1c716820af42ad81f103da341c70e8817179e15cc06582950436358c6518de6941b365c506883690072d0c4308b41057a01bc21a807502222d0c15e88030a423344343802d09520982308c213105a18365a38d430f6e19745a088431a962d1c56c895b19062bc430687ef087e18426a5c1f10e2518465478cdf00ad084e59f81fd057a0a2459f82bd0aee05ac10942358c2208d2360c59f0d8133d60af81450f011f7676c87dc8d83066c5a083250f75031e3a08b451102197457286c10b0208c46018bc9018e1c9a583c9d5160d22065a288810cba2b9411848819a9e2d123c6c78d135d072e2ac81c7005a072c6c442ad8e52049c156480193a20b444008151110131ce0b5852107c913663a085d6811313640444c59865e34c2294c5291ca92156584885497df21645f74c538e76336a624c76f05a50a6e500829a8bab2d042ea8c590a2908f675e823c984b2a6453e8a6e9817051c0a2829a973321846e0487b90f618225cbcb4505da15641e14b91968a0bb42ac83ba95c7218c42d8ae2970702b408c81168afb007c00e85830af92d564b68dd8956731246394a678ece2b224d4c3a5081a37924b5c5730ada2d42463c971172122366748d028dbb028460546cb94ce2d122dccc5b08f5103e5a1832f18490f8671c88ec8537210c36e428d87f226a45cb8d1283ff028c36587de8377163c14d41a38b46088a0d0cb3918a6195c36841339a962d12080cb4312d62d045a384690b3e07fc5a18b4712d62d04146813316862d1c4b988a515e200041d284111566181405881010672126c1f081a10b3e06ec4bc4101968604cc1d2859f12d62e644d581a302022d0c5a389731682167c67a86a116323762080c5b9020225e2146cb63168907fe59f857703fa376c5b18b4483770ad459e413392d62d042cf8b39167a066c15a855b051a0ce459e819b16722d1c5788b4312d62d0446384690b3e000415a8ded00b21ee415281330bfe2a245aa848b0c822d1441383a503fe06ea146cb690c322d546778b748267000419c849b167a066c28c88c7111a22944b984690b3e13c463c814f051a06140998b63076620845c185cd168a15cc207807e96ab2cf40cd851916722d1c5788b43114a25cc4b58b41118e167c2ff8a89091605e45a2841b074a32945ad860b0c0a05f405885b703ba220c178806f00fe0f0c1d78b5492d70c942cf846909de37fc59e41a38ab211a400081a1034638446e383e10afe2d1c058896a9c2308140d044818f9636544608e7f168623142cd84809bff066c3374acd96822d142ac840d15991b7e5a08dff0dbd37b624d8aa49bb327cc5d84d6f857a218413e4cdd8ab2371a668c5211a99243e0f7809086ff1484036843506fd0bee168852f05f52236446890e848b2cfc6b7824497871ff45e187fa98370c947034bbb97360cd464487e103e236fc6ef8d55106d0e266688c1b16820e245a1439b99ba0e6c5dd4dd79c262edc4a64dad882a36b2699cddd1b292fbe6c38bef176f34cc744496986f22edc1ba4037886a30b2015c037005606fa3fccb4512d237b237bcb410dee122c16944e58b42117c27241498ffa05243fc435982b61d042ac83589bab2d0c00b8015161e386a698c329063a384224ec49d1a6235a43e54c41968e19d46204223856a09f210fc21f044603ba4ebcbf70526275a388c71115f50f961f28b3c9b67168c193858d0c692b6e5a282ed0ab22b6a6d7c775198536b602183629b5702846ea47978bfa1e5a6d3c43516862cf44ef8c249b17230423d8d949aef213c5a94a439b662be44ce86d71485353659e806d056a02aa6a5c411133d32266078afd0621304e6ca8afd11792bbe4d082d503b2336a359c1870d6529ce58b851d14e5226e54a8aee8e3f2d14572889a89d32a54609439189d23262151c2a1054621e21c5c38b072a1c7a1c5c38b072127365a3858b1811272618689cd13920b5a620cb4714323012609c5f71bd1290e6da8d94892f2d042ff89f310d503a624b8bad092502fe68d80bf01d1244e6df87e08c7f290c524863e86230c446988d691bb910de4898436866b396419a4bef9d4a352a5dccea51a992536752894c92633a8c6a6485990b23a3a3d7c7af126112b66eb84ac933b375c644447d88fa36b2005c47d00150dae1b58dac91f30dac6d7489f86d6002a26dc4db113d22f626d88bc906f136c6d5449d893a20da1dfc49d11f10c46188883683ff2ee40ff41d1822a0efa0c5c10d03a1053e0c5814e86fb0df45a14169831e05a23ddc45713391cce3dd873282e705cc59c49c193822d1a069ce45168d033e06980cf094212625a5c2051aed2b8618e8d8a92d725ac6ec45d3804238b2245c5d31681079e0f3848a95a7310459c484595c221123aac13d1b4d1d2e09a874a8c6b1164609431386262d2a096c12d0c6906160c28754953b0ca4727464792ba) (ReplayFast.packedGroup 6 0x2f45a2808b08be28042ff810514ae07a46a1832a83d32d1c2f38c05114e15fc4af8680824b1a745a28a010a2a159c44582f4821f2d14500865d0bfe210c56c895b0e46222c08786cb02be302c66d87350a29043e39d82310f0d02fe6cc8bb8815727f449a886a80d301a408740898d420d5a032c3a5011602f42ff8105168e0af4421806f1196175c67781310eea2a241ac8cf500ca343434686bf167e15fc0558089167e218434e851508a6194c31088090cda140423987fa8113175c1ac884304d6066c5a5820301122a342f48d1e8157210c3ba8a8919ea175c1ac8cef11960e942ff8b470d42350c4f9829d170a1e742f385b708220bc433683c10de63022032c0bd09b21564045845f0eea210c2ff8a890f02175c0ad813119de041446583a504ae2d1c15e806f02021454301851914ae066c1ab83fb0156261c032820501262fe2045c105017a022c5a380bd020a04c426c85d702b60b6c544877511960e9405f88290a2a177c4cd825512120e040ee40bf874a02f426c8559020a2a243ba845910862d1c09885d702b60b6c67a8cef119617fc15e806f017e2804502829b0b161b8c6858121087e045c05881e91196049415d41e98a9215fc7268c051302240c47d40bf874a02f426c8559020a2a243ba845910862d1c09885d702b60b6c6778cf503d2041405e8a8908b2232c2ff8b4705762c5448f8919133638945628abb167e05f444e80bf05460b5a0f4c1f11a45022e5a38cef10861dd45448cf5168a28041e888550cba17fc3c08131057a01bc22c81e9076a287c35d82f50ad62b7444585150536191c4e0871905a615fc16686fb05b2151c2c6808b038d07a6544877509b211645a38cef108633d45a28a0107a2162c2eb815b0262232c2ff81e9168a28041e882db081e20a4502841507f60c9c1918a58881f28045448775119617fc2ef890906b623ec178855b092107a62ea841d03d2179c14d890702f622842bf868087a32d144ad86ca87030d6c3e142db95121dd42ff86a11a8627cc58d8dd91bfa0d5c5a288d7102a19e422c861d05b20bb42ac8d2305b61284074435796322d5215dc77515122c545374257820a245448680bd04ae0cbc01d8b450bfe175c54483590bd221aa14ec5d715120d6424b42579246245448e890d124a17fc4218cef0eea2a24537864514e237f467a8829053a095c12a887911f610845008b45074a18745cb857f0de6227214ec915053a24544868a051a2a107214ecb45074a180c5304105905a209c2d1810483972d0c1978da6820b210c05e81cb020a2fa43718861135a2cfc2ff829b168a0e9414e4105820a0af40c3896484c32a043af8a6c820b2d0c05e8435108601bc2eb85ff151233d43c0844f0c3e2a7c0828131065223544698d0907f2145432683b50172130a082c105065e00ec5a2842b074a35b41ac8b8507f1041653782cf0209072e2d1882706ae2cfc4308b4710c62c545a180bd03961a7434c8bff0c2a385421a861f168a2a7c439842b10de29b415d86ae83970d5c59f886100de0af458a8b43017a10d45a38075017209840c38c6715e214845e18e1f000a035c5318329065e051c2fd8d390536072c5a2435784c22d0c15e806f18e5098658a8b43017a2d1c15e884300de04c42ff8775151233d43c0835710c2218c227861f153e20ac6af843504c201d451981051ba6066c2074357908602f42ff877515122d0c15e806f167e14840b581bf085a2cfc29084590aee07f4262426195121dd458a8b431abe10d4684807514da2e84207412592321792075c35704c1031e19189b2817b168c0758125017a33b45a2865d168e0af4421877515061d0439c8ba5183232341e88567018d02f636080eb017a0e945a08d6b06460c9c18e8b431caa157c5b24125905a0af45a386c101d62cfc0928b8f10861dd45418741103a39545d28c1907a211c40fe8589018e19fc2d6412581d604945a28ae50cba2cfc15e88430e8216040f5872682571e3443a412596822d0c05e831d088902f65a380eb017a1b040c8812b024a2c6c0e68187057a259217bcad711a10b262b98439070107365418741103a339c5158b0682571a845a28ae512ae27b439f8c03181630fa092cb41168626a2082c2c90d5d02f65a08b3f024a041405e816b08da11bc2c240bd824a04142388b1b01d61b04421877515061d0440e80bd174a32341e882cf0592114430f8a9f0d5d049659f86a101d62d1c15e884300de2d145728d4312ae27b46018b43181630fc4408c73138904161d28b3f03fa157c2bb854a81d711644168b4101d607343068b47105602fe4308b451ad60c745a182ed074a1564206807f172e0c9c19182bd108601bc6e3849b07fe04142a28439085e357c17b8b9101462d14176855900fe2e5c037826f17ee32143698053022e04ac0928587017e04fc1eb899485ef01640e380cb1946126405f84a3093e00ba0e6c4590d421dd43068b471636218c42d80eb168a15645a082ed0d820af4037880311be283c5598c25171610345cb807f172207344b689e113ee279c55589c705ee088440041cd8a8222c42a68277040608141358573038e2f3c18a8acd080a141427c842f0a4607344b580ab02b6076c5fa4803968203ac5a289a91685200626080e88da72d1420f80971721183659f80eb168a15641d28e248427))))) (q (q (q (ReplayFast.packedGroup 6 0x2b94024821f028a38ec05284e1112a26f438f40a580920a4c05241f58b4614ec5a18b45074a395450e413f887e283c68540838b862b9459f8a8310821d043ba816f19862d1c09f80830cba1b3439f83a109c1020e2d58083167e170c09f884115061d043ba816f15ca15d45a18b47111e330c02488390f4a105c01e85ab163607d220bcb411022232c44b82d30e5e162c55e85cf084a32944af8293082d07d629d8b431caa172c19181ed03e9172e0f6859083eb163452c413f8a762c6c2d58b431caa1dd466189ab027e286c0fb81f51925170e2d5853b168a0e945a18e55143904ae43a878b0255114e5a08e6908a5166e5a283a50da630ba2c4ccdb02de2f922c3cb45074a10540508b9081bb15fc06e84b48b0b0ca446483fa8743162c1d045758276230a2b3c0b11ba104fe09f8a1a8a3f39cc69e8ec4858b15cc162851e8ac707c46ef4201967e05ac10041d982c20764613455f84de0284418454d8ce618122a4c729103107e60fc845d1a4d04a602f8129046515065ff8d5f07ad14fe43180088a53183c38287008a032cfc6da880d122513be4218a5500ca0502082c32d06620412053cb3913da029a21ec5970aea10f211ecb43106639fc6878e131e9a190c79e8f931ce634f4226823d107e3b4424644e98b4e2da419c8996884713b42b184230b69130e59c86a10eea2e12251c77318890ea66cc83a912e1127e27788aa88e739a45a08b431cfe20cc6d1446f85a627542fb842d101e1e02229ce731a7911464ff8c86874322541d0414d8f1e33840a6444d92622edc5dc444999f21c7467b40478646011a221c55b06ae2bea1d4cce50751110602f81c686c339fc5a18df502bd011e023850305c60d821acc5a306b10e6e3ba8bff0735107e52a8d7487772c3c6ae43a98b361eca1cdca3507ae1cac62243699cea3a244b8435f8ab62f821abc55b19d10b1e16a8e030ff50a7e6e682511b9508d601280230735085609d813d0711081e00c801d0735061635c82c3046d057e6c38e0f0a79053666c847a810707c40414145841a0824221413f841236aa054c2bd038d020e0af818501062d040a288410e822a0c3ba8c1902de1e1409f844d058e182422480a9168e264c11a875f0f52170c103874c81532f643ba88410e822ce45418e4702de10540a680a9168d05365a382350e5e087c5b88545076a337c3878bc8828b01bc0a2821501062d0459c814d16860c746f142159672020c5a08185028a057c023841500de2d1c11a82f91bc60a7c5e7415f9672020c6ef88410e822a0c3ba816f06ad051e47e890914d5051610a815f028a051a10ac18515ca020c0378b1b042a2ce46ef4215858e21043a08775183204fc10a86a918022cfc2bb82410ebe172c40e424190822c6c3d58651088209044db4357842a1dfa163c775058e330a0a3ca83028d0b1e09f887b089906160c281451b5e2ce46ef4185810606141638b391bbd0b1e42087751832085609f8d83089906165a2808316822ce40378459030a21043ba8c19027e113430482c708a20d5c46f821486af0e942948d22830b2d145a38b4105da156422c841f008e0da40c2835f17662d0c5ec8db3167e1e844308675197219a470682d7114609cc45083a90de62e5a10acb1b18022cfc2bb81370b9634ea0a7cb3f0f4219b440481488287057429241418286050441d414790821dd46fc408381062cfc2bb816b028e2b940a784590e82226c2608949105e12bc58b8e191685053e0418b3f0aee11c451485e2828f020c59f8577168a11646ed413788e228a429f4083968e2a0459c845901062b9444b80a91a46053c1d983b5152e04dc22c8b47010602a46918ae5150229040a38b391bbd051e420877519ea0b3209bc357076a2a5c22c806f030a16345518137168638640a38b171936294c417821486af21043ba8741113633d43c2881118be08e44de827505ea114c30582ef087e0be44388b0f130e051c5a142cd90221d7c129c65108a626f4270414f968e020c38980a9962a28a45f1408388b21e845a38a81167201bc5a283a50ab2348c20880a9162a0bdc514896f12ea25cc1b889ab06522a7453684e301062ce45a289ab082215641d2814f16fe025c3d182971675020e2748de910821d040508049130a2f2c07a83bb06ae020c175804115dd085610a8a4f149a201c44b8ae50f42094c42d88630f261a0c1668e2e88a719444ae889286032c6c61c81b0828f2a0446585b714ea2a6454d8919123e182c4dd89bf0b16051c0af81451c1627fc3c98aab107a0c0211ac88f046904de19c89b080af04dc09e8056889f116468281fa87cb01bc58b83e483f7146427781fa881f2c6c65443818b1a18d21b3cd550f1e34ca1acc45901790d5e037816d03850cae6a687bc85b727cc71942cd9612211214ecd7119110a6e0f987ad1a45095e17c8b0e84ab05b41f2423183fa043a0f4c19919f5049641b8afd1b2d045e5a0831d070e36b2045ca630115013e027836680ef01dc16b410f855e0a22032c82500c9041672582d080cb168c0328cec80d310d40348b0e817b0e942ac8c30802f005c00a8bcf1ab5022e3b182d680cb1dd405e884300ca2a2467a4065968e019405e808b19de04c4092408b968e019405e8b45021e17fc502829b19de162c54482bd0dc601bc0908111087e045c0588b4700ca) (q (ReplayFast.packedGroup 6 0x3c608d805f0a49036e2d180db08b207ac2bb8b2707660ec40aa40db80b2036c5a0818916862cfc078814b0b46069e01e80ef03da16320a5cb470f6e21043d08b1517c638541cd8065028104fe2ad82b5007a07c44bc8545032a1632078c5a30106036c5a087751082331c22c855b17c2105401e829303da16440788bcf15f61ca404a8bad0ac2320209bca911db23d4c7778f6118d61f1c7a0855d068a2cb206dc137057e11642bb80db006e199c07540db8b4604dc2bb845902d62a245a188cb0eea04fc29180db105e12fc2c185c706060afc5a380590296256c0fe81a702d615dc15f805f0e52091c58241a79706149455d8b35174207120a5c4590cbd04fe09b8577162a11642d585e2826f168c676813707620ecc0aa40eb8a4203aa09bc53b0bba2cfc0d38d5515121dd422c813700b22d1c09f852305922cfc42084590f422d1c21a806d1b9229847198c67155a10641c780fb0162052c2bf828d07a2201c59881ba827f2d0c11c8ebb0822156409f8b8b01de256c46e82570b6e297451c423999ca04dc5a18d691b6a396444f8b3f101a24a40d38e69062223e4728892d106639fc4a586b51ed21774041864308b23d343d08b9b168e016441f8efb1e7a3b444a7876912f6156c5c582391f26256c46e81c7199e20dc5dd8dbf08e63b747798c9f15223d4c7b087c70aba0ee46c8879f068a3d046358eef1db23b1469e8e731b7a1d4c3c78ce10d7a10ec54742399b6a339472c889f167e20344948e6911f239444968b43106639fc4a586b51ed21e84041848d08e603bc5dd81c7199d07d62db8a5c83771fec0b681be834f069c1d883b3178205520d3c5a303122d0c465813708b2105459f8c1b1c0e0d6c19e832706820c8c3d080830ab629645f08495038e12f45104155856a2fdc4bc41378b5604dc1d983b1056a2fdc4bc41378b562c54077412589e2261c6a940ef83e21c4a02cc0591682168c2cd81510025016602c8e49168901e65a28119013a2dac03c8bca80b3168c02c40bd928e069c0aa4059826e168c5a188cb0472020c22c8b45074a104414d89ab07fe07d41ac8b3f017a175c0ad8e0108720ad40e38339066e138c26a8059093606ec13a85f0817b07d45a28411074a1dd411c884108b20a6c1ff843f13562a245a188cb0ab22d1c5c5812510c2301c58e86750f8a1a8c05e85d91afe082c6118b1f174228ec0808cbf17120be40db85cf130e0124702809704d203ba092cb4506b23af45a188331cfe35541b7889f199e127447c89270106232c3ba8a89168a08e442082531cd22e6c6728d11024a20d4496894b0d6a104476882b5074a0ffc21c8e01087e26ac29186431e9a3bec79e850108e63b744aa876912f6097419c833709c61354046425d9aaa333c24e8b9b19ca34440928db51b7e20345448b4311961dd429188410106190c22c8f4d1d7a2d1479e8b471ed235a412b825d1b7a39cc69e8ec516f23b6464f8a911ea63d843e3855d077236443cf83451e8231ac7778a6910ea058425f8cf504c109d61478a64838f2d1c58f84ef0a81023622c8559074a10442118cdd00b215b4573828f0972379c680815b011a0bac3c2877f0b06078c02480f5038e027461442619272206212ecb9b19ca333c5a287530dba32b4175847a84af210432080a105262d3a129cb4513560e9456d833f179e05443e142419dca3b9c43a89cf0df908e658a85ab03e9087e4528b8883eb2d1422c83a51439073619a8c0e829708dc290825d02c212ba0a2c2bd173104de0f88dde8107020c67640a588da3312041c5a3028a2b943ba8cc300922a0c3a081370aee052c0418471145228ac5168c3903fa09042a385ad160e0f8c10f40838a76052c58d8b47028a255c09b8577014a2b9404185210eea330c0248a8310821d040b788e71a621c540e689dd11ca07f41208c9d05a60be422c84831041052e09b816b168e02940a28083029628a40fa825282972d1c29d8a8310821d043ba816f010614840a280a5026e052c0fe823908b21f9c0e64239968210546988cc3009208e41fe414b962a052a129c471042d08e6290845906c60db42e341cd95ca1d0469b8a9714a2226a0a5c13708b2197a09bc1450106148429d874110822d1c59f814b18022c6c1db8137086a01b46338aad01f608e45a08ae106fe0ecc1d88bf70d15052e0a28b3f014a020c5a3814b12be0ecc0fa81cc84732c6c3ba881111aa09820fac1f5168206220facae5150621043a0877502de0b320e6c84115061d043ba816f15ca15d4512843503122d04408889704a6226c11c8c5f05ea09d4438825705dd052e4208a830e821dd40b78ae50aea298471984151682204444b82530ebe292c62f82b3029617720a2cb450b46029209bc31d1a622d04408875e814b14ec1d284110106029459f8577028a07f409b8d3118f9051658d8dc8814b2d1c29d83a50822020c2908775198601245418a250f42372417b8c01086a01b46f287d70592319c5568b41065a0cc408f80fb09b237f45b2855f0a9e1554293408388b22d0c04185a30a7639542bb868107660ec44eb4083968614ec5a38b3f010607d405287b7039902962d188410a761dd459f8083168620740fa8ae515061d040b78b47014a1dd46618049082202841498830814b02941668b40814b210454187410eea05bc6618b47082a) (ReplayFast.packedGroup 6 0xfd409f4057805601645a38b3f076e2c6c02786ad1906168c077404f968e00ac02c8b4300862d0459f87a10106255c22c88df1636283c3ba8c25108226dc4f0868f10c6278c4f587e90b520aa45718aeb061a13042ad841501d2056c3ec829317c20884225874505d23202021c043168e00ac02c8b43167e0edc3d0895711be2c6c507877510822a2458f80db1b02177c3568a9b01a2270c448888b06022e240dc8a6310561a92021c05916861044041855911be2c6c3ba8057057e05ac0468b4105da0e8c02f811b00861ae41f68717009e025a02bc05700f1025e29181be811b15dc0b5802b00b22d1c4ab845911be1dd44208b1b1512036c2ef852315362c0425980d106061ca4718857c80f30ad42d1897880af2d1c015805916862cfc1db84591636015c3568c8304f609dc6914057876e0e942ac895708b2237c5078775163627842d1827718fe26344c78d2300ae320c1aa8a8e80ef26845f882d4805700ac1ac8b44805701640158c01167d00ae0158587168100be598836c805700bc015851d00b22d1c1dc845712da2d1403b82af02d6066c1238517111201e461681db116e10fc21880b114ca037203cc667075a01b4075872905aa15fc2b884b503ae0c0c0a14077805e01dc08c846a80ef00ac0418b45005e156422b82b5033601b428e8d4d00ee00b423540778eea0b5463d82eb00ed00be02c802f055e01e404683eb04c502361dc8059168e2d0c015896d141e115c01782af168a091c03c85a707e60fac6ff84e7012e02343944097858605ac28c894901ba15c42b34079805e00ac5a283b900b20abc5a38b430112104422b816b168a091c1618097097e12e425e84bb046e01e42d385190336017c35881c907da076c057407985aa01e457688f0812f1464417408d80be0612017c08d00560ee459f802f0a32167c02c8b4712da2d142ac8af11686283c464841108ae0e9404b833705be10144d382b50179025e02c83b9020230e439a82f9168a21045a38b3f1686283c4648a89074a1aac4ea87ad08ae07ec4ed8af1032620ac1c7877f147601243648097040a14b40588630811b066c015402f877200ac02c8b43168e23245a283a512da066c15a859f0ab22bc4507841108ae1464017833705be101405e89a6805f0ee4015859f00b22d1c5a18a0f168a25b42088b1911922ec40418b9f0a3209d43d68457033607ec54483a510820ad42ac8af101121dd404e802f074a01640cd855908ae14dc24d802715e6028406f402f92b21c942b6828f011a1464009816714ae056c017806f11d61522046c0af09aa0ce44c3808d012e14b45e580b1079236e205ec0fd060603c2057c66f080a10bc5ae402b8772016458c87751512235472e852308e20ad405e816b005601b4333846b086a30741d681bf015e030a015c059017a1dd41dc8e5d168e2d142088471168602240be85770055030e5fb80c305fe12d205ec0590eea2a241dc8b191cba28d437882b508e22354291808310822d1459f855902fa2d0c036846b086a046c08c80eb04ae01b417e84a905fe1a2c05e81c684af332c1f9838c838f06fc5fb82e708dd05f602c83b916321eb446a81c70eea397451a8a890de230e43478b4712da2d142ac8af11bfa26dc16784110a4621041878a0f184a2ec44f287f51a322d4c1d2899f05e20bb417282eb0b6602740be8277032a0664137841117ee14ac17380970092221c610890313e105f670f825713920b2c56f82b8829f2bf4714407795122104394817d0a322d1c07582d51a0615fc00284d7029e01da04ecb410232027418280f506660e84024839c8747116439485cd105e141429141cd86222bf40e6438d8e520dd4258816105aa313c5b9417d8bfa3202078cb43168a22740be852501e20e8c1c643b98b462d1422c81f11a450e8e5a2809d07a619521d0c09d0232280c610438d80de220c2db830705aa0f345b940d18a361cec0688cda871705ac0df437f9cfe2d0c4a58e0f0f5d0db63cb82d686c722945ad4335968239a428f412b90ea04ac629431f9dde0c7a196c4f512f90bee27a8f5485ef2a444be42f59dbe3bd2177cedd12a50b3644f89288593227c493400b8016249a159c41b0b5627641ff415582aa2d020c5c12f031507660ec8b3c815702ac5a0429b8622283202bc84100ad09d62cb82c884d731cc59e4261871a0e2a12eccd11679094e18e837e826b04d439942478b26108a11dc69d0945031e1d180c6847308ec59f41f583ea136a0f3c45d03cd07e609c8754825b238409641f5893a20da00ac1f908ae169c27480150249037606e84b280571dd40b582bf162a2a244658523005607d210fcbcf05f507d625984c50e5209ac569402b8056046c60f826f11e506ee22b81a78a32127a0aaca891445036e54488411612114202cc5a301b60ec41d989d700b1052e0018afb17ea14146b940db8c6a01662d1856301b601642d181a70296372459f87a110c22d1c33a88410eea2d04544815503ea06ea0a5c0db034e01645a08b43163a2d1c50c8b3f0f42218433a8841151205542d18993029606ea0facb3f08b215fc2bc8a3b03e22fec3e887d30f9a224c4de8588838b2d0446581f505ad06ee0f88936834f036c59f85a300b22d1c0aa81a68313218434a852882ab1dd44208b1518c62f8a0a5c57f0af230146e2821f14c5))) (q (ReplayFast.packedGroup 6 0xb3e5a08a891ace0f820b4cd9502d1071e6d08ce5062236a46da8dbf167e33341df836b00f62ce43f084ad038e22f2139cda119ca0c446d48dbf199a09cc57c899d000a34a443688bc85971c6c24342c783320a0215cc8bf037d0aa61c78d1e852f168c544822e851f0a442ed4273862236a46668b391b7e2be44ce829f0289098e2d08b7a84c316ac5ba42578652035a056cec515ea02b2126cb15162607c418e82230493345c6a2422f833206545d0858d0bb905a66728ccd167236f40e3825a80bb0dac1644043852205640f2856908b6063c3cd85d315ee33cc0b4824904c20174117872905fa0bac247831909f6010a0c7c56908b61e6c0c74247968a15a45f0842905da01fc1be4243881a048211bc32f024508867a68f3d1d8e3b6417a8c9f0e9e3d8469283451e8231b447b8aa08193124c06482f1072e21fa106c2f1014626441de4123886a1ada030c12300c20b52091c1231955082614a8bbc807b11640f8855b02b20a4401e40b3967e0ac40f28021004602cc5c6824483f715a44da403d80fa00f20f3c5b71af902f63a780bc83633b1455481b083c3193c41141db909e1fa20ebc8df03ad04fe32188e305ea327c5a38ed1107e0bbc46d8c6d11d23d043b4813e83af283c65780f107ad071e2248e228383316c436844283730d8477d8f3d08a62d1c762883f12a22bd43b481b1993e012679e864305ee3d343a78f611da201220b7c16f1681064e2db8d7b05ad06162c58cea82730934606411f999a1f2c6da8da11b2a2cfc73f8b3909020a7c5918389118a0f3c09c811e82fb2d0444b8a9514f105be5448a7882db168c6b5416787523b120aac96b1c7d053e7a680bc828b070445e414381122d1a09fc32d11de0bec5ac412b874a18d2090cb45074e1bb2015cf4d1e7a36841778ed90ed20bd44bd8c9f0e9e3d8469283451e8231b4015829f1255047e6d088c11c46090a08ecb411512232c4f9879d194e11d2077c5a301dd045e15a89de82270ad422040fd8b4e2da207dc4330b3a12da07bc5eb184503d634d8c5681e31a7c62b40eb85aa13e402140e7968e2bc4490891b16b630da06fc30517f103765a38af10a99036e4e387e281a321344d7812b0f22390a061cd551bba1f2c6728ccf0cd61cb2056ced9015902f64bf8bde815f154c2da40ad89ee02863a78f610f8e254463687691e820cb47a78688813b053c24e40979ed21f1a046c85f10d22d4a045cd950b72304a041cb4111962c9203cc1e30615016615a8c6716da10fc377405782de022a024c7dd1a49011e498844d106631da021c3c707962d4201bca8315121414073402f921223ea00ac015122100ae75e8b4518da2a847728ee718ba236c1e68d8b0a8500560178043002a00bc1cf84f100b200ac01d8b43168e116458d83b7006e167c72986ad066e0fcc6418a58802b005459f404380b22d1c017802b00762d0c58d87751082146422c82b5008e2cfc0b585770b8e010c1818049005e167c59f844f0c6901265a0804912ce08fa024cc390e6a336c0f081eb103d011e02c802f005600ec5a188df168e283c3ba884112ae116458d83b70b3e010c3568c83008e00bc22c819b03f5011e5a0815501b62a2402780d100922d1c01580db15121dd44208059163600bc01d8b43141e013c068859f12ae350c22c80471c56270c44583010e6a1dfc1048681041a0f8c5a740498d1a270c445830105f21cd43bf8d1300920ecc1d886c8809f218c264404780b22d1c017802b00762d0c507884112ae15fc2998a8f060e19040cb820903ee083402480f70d920b7c2c14043833606c40fd8b40805f00ac02c8b47005e2ca402b81171802010c22c816b00f2013c02c802f008600ac02b8b471652045c22c807902d6011a03cc57701d5015e021802b00b200bc02b87ad047e010a02bc16b168e255c58d8b4311be1b3c4f58775184a284c35489b710ba21942d487e90aee1be467f80b1047e2ba443b404f83e615dc1578dc0808f1aa458d89b70aee1be40a2404380b200bc6008b3e805f010c01782b513bd010e676802b00b22d1c5a18b1b0eea237c612802f0232010c05682bf0aee044c1f5804711be283c58d83b7009e1ab46418d9a808f07f449e4043805601645a38b431a8600bc08c8b3f0086331c5a04043876e1dd44208b431a86237c50783051636255c06d85df03622a2454d86ad01a235d430588a512322e242e786410136012407b80f504120f9c1f18712805f0ad40178187052e07c440b403d8a061c4201bc1b10b462d046ef803f008e126a017c03d08b200bc3618ba3006e0b52017c04300b200f40368521167e2d1c0158459086a09d46338aad0236047408f8121016203ec07587290cb615fc2b6802f1682105418e8ca306ee168c1c28bbd197616d2017cb3f0f421dd44208b4712ae27a454488d501b637f40178a1101a21b9c181868709620e3c0b68161058d00be1398877005e03440df82cf1afd010e01e84350eea016458d88df184a2d1c5078b3f0f421484015895708b201b46338aad023602c407587290afe181443b8303123626ec2588a6f02da35fc54388f51c5d00f65a18043011a2d042ad81fd0aee11642d1803d104206540f3404f8f421dd458d8957136e278434788630fe21fcc4f58478808700ac02c8b47167e0edc58d804f0d5a320c0218b4100ae) (q (ReplayFast.packedGroup 6 0x1cc40c24053852205645a181ed0a421bd408b806d086a0ad403b80d7161e01a4029855b044d01ce5a18521022e01b421a82b504ba091c16a82570839015659c8b410bfe2a240408b3f0bc217ac50080210c26174446c8d0902ee06b42e44043967a168c5ba4025897213e40ef401d967a2d0c290802500c600741c38043168a0bb4206812117ee07b41dd404396860bfc18d8378803b00745a283a501dd007600e8b3d004a2ce45a08b451686116c29081ed0086063c13b826f17ee175c04c8ce2808717fc4238a890eea10b40318569077607bc3cd80990bae056c11382690b7d00765a28b43003a10d45a085a310e500765a18b4500aa063c59e845b17ee0b9c0cc8b0b03da14bc0cd804316822a240ce86f117262ce42ff801d174228d42d182db19e2190414c40558b462cf45ba404396822cf45a18a89167217fc5a28025003a010c0f6845b00c6000c2b485210b5601540ce818f03322e4c5fb852f161633c404c81bd05b629845e886131be2190421680b1080e056c0c6822900e621cc21f84330bca0c0c4b48399072a36ec64c8107041901ce5a08a890bfe2d0c0318521192a21ac178839912d206fc25384a480ab2cf41304043968211dc5a3401d9d7a00941038e81199a0efc6d0805d1cd2378431e894b0d6a2cf40f68b431682018c00e85210c863cf41b58b3919ca10d471a886d056a07346338f69168e3b446d4807b009a36141bb8d0f00d204145878d87051e36d41738d551b7e22f454482df1d8a3b6417a8043019a2d12021c0431df6327c0d1819d0de23d3405085a314d233c45b74043856a38d41fb8b75033a042a012cb45167a00941768459081a2fac090809f16860c7417685690a422f845fa82d500860544035821e80872d0c56782d4804b2d14012845903e2168c691402580aa2d040398b450ad22cf45a18521167207b422d8025013e010c0ac82910f3634d45ea88a9044a0b440f98b3f04be02140358b47188e2bc45e140438b322a243ba80c9167d00965a28b4308b6015459e81ed168201cc2b4852116721ca4012818f0f360b442ff806b168e035415787c901f6165402140d59686148459f87b90cea2bc443081491afe054c0708434804b1ca40f68b390d2a15a467785d70b3217fc54488470eea056c59f8781055e009416a800505d61d6c5b08b670a5d009601288bf02c503260f28018818307c41d2815480ab2d1459e81d100e6015459e81ed16822d0c59c8b45168e11dc07285a3196901565a08073167a2d0c59c8b450a4207b40368b4708ee38d421a8dd5056a15a414685ff15120aa4070802500aa11c411a80c106520cc458783f117422c2c19540c196862a242388235018207bc04c80bb04da04e2060cdd517ee04e202ac56902ae15a44468b3d168601b421a82b51baa07b45a0852116720bc4324848505aa058402a832906622c3c64a852f1616026416d82290176030413681c880ab15a44468485167a2d0c03684350a4219245a082b5051a2a2459c85ff0e5237540f6837b024603b42ce85950a12142c02a804b193a14bc1688b0b08020264114842101aa03220e8c4590b460b1a072c3a7121d03865a28b4305aa0bf406b896906520cc458780e501c214bc04c81d085532d045448b390bfe2d1c23b8435056a16ac1308cb510e606740f783a70132192c0de894317a233c415980b118a2184c1c78641194e06343ad82d7115a060434986e90dd618ac30d8876851b07b42b48b430a42063c3cd8077161e035a09ccb43086a01b429080d704ba0b52085cb411672289c45a82a51cba33245c24073968a2cf45a1852108b204e45a28b3d168601b4290810b055201cc5a283190b460a32154c073168a116459e85a3058d091e5a18075056d01ce5a28459167a2d0c290813916722cf45a28073048e2d0c290806d0215091e0668b43086a03aa09cc31d081a10d41d28246822b31ec4d08161056a06fa085c2b5066503ae18c83a516822a2459c88470eea168c16d813910e62ffc1544073968601b45a28521056a0ccc03985a303da2d1417084590ad22f8415a81f1058a0c4c45a8281051606645fb85130132243c08a80eb088501ce5a082b503e211645a28569168614840858b41151207c422c8b4300da2d142b4852111aa27cc21a8c95092e0bc40ab832d0a7201cc15b432d856a11645a181a313be0674678832d17f1042e13a83a50346168c2ee82db14c2067445a8cf1192a101c2e8828b02150d165a1806d0d0e01d4442433383e215a40ac8e270522061c03e8076856f0adc16a432d82b6174218ccb39108e130a066c459167a2ce42d283191686169416284590ad209345898b1504c22d040ce818f086a0e940f88a61056617746338bd1080e17fc544887d019a042c6284319858e2c6c146c459168610d41d2828c858f07b415a82c719a5042e178815b02150c566d08d55093a36a40fa84cd06210c4e14a8314849309245ba431195f22f6c6d08a4315f22e540a6430f99aa0ecc2f7430d83e20a445e843018c522ce2117c22f16e9078634a877b06e218dc0f042fb9672211c34a8b411c2e347a11acb75086a21cc5d042159b32231c11a82150ade282a09ccc5907f102065a088d30915008659c8b41140217fc309864f0cb217ac16740198046008400c8569027202040ad8c5085bf3a044ce8b490625) (ReplayFast.packedGroup 6 0x2a240814027967a33b40138023162a006c5a088cb167a2ce42eb8cef0bfe211c15d87751512266c0ad81ab162e11c45ff86df14022d140258b47004e008c3ba8b391682211c0d5801b11962a2467785ff162a266c5ff86df141202ac15d8a9b048228045a28ebd1cd233341df8da100ba0dac6aa849d00f624b46d48a991ad20c6477d8f6919ca2cf479e83a50256028459f8db5038e3b441d58dbf0f5e11cc35a895115521da464f80491d8a114c00e8dbd027600aa025c56904f609c413c81d900fa012c5fc4027967a02240648b41167217fc01180271402211c044855b08ae006c59e823f1196175c677816f0eea2a24167815b0dbe0bc44458305090e06040bd85150922124c394862b09ae017c21680a88193065c22b859f16d2049419b833907662962044cb3d19da2ce45a080271402008c00d85ff108e232c58a8cef010601443ba8a8907c21b7c0d28171090e05ec53b890512021792042c31518b60222013cb3d168a02140648b3d1672008c5a28b410036021422b83a5032e15a42ff88470d1a167c0fb89ef0c3a1dd454486410efe056c0598849033e009c33288cb192a329c1c782f105ae055c06f40c98d1a167c4f78b688167269c2508bf2810b2cf404284f1168a115c2b48b210f820ad40cb859f04b2394a042c085168d02266d08ccd1aaa12746d48a43016604ec0a640859672008c5a08b3d00362d1404485d702b6066c15a85690a3207c41d28e3d04ea205c230856d05160a545ae80fe80472cf40358023168d00ae6aa8ccd16720d9c0a24023967a33b4042801b00562cf45a08a891672232c02880830bfe256c50082b503da156c22c85a303e2008c1408cf1120224140cc8317059e19040d28821148e229a05bcb631196283c07880f507ae29ea059cda1199a355424e8da916720c541098a42810b2cf471a402b967a01ac2d18b471da23af466683bf1b4201747348de10c7a0dac59e8e371aaa127403d8d850f5e1ad45a0801b010a35a43e58a8911962dd418b8645167217fc7b48b45056a190c1ac81f1167e36d41418cf104e63144320853d013e0a5c3788a35158a1154073874908a6188c762811d1df600aa050ce33121621aa04fced11d7a37845898abf1df6039c045c3350055021659e8e3480ef2d044658b39054a0a44010888b02dd01c6382807080e7169c3e440718c1e32ca035c55b0b4607c45ba8199032a1164267406997da2a24130819d0c89008e2d18b75033a2a24322401d9aaa33343e58da1093a36a46df8ce5003a34fc670814d1b1e008c0458dbc803b33343e58da1093a36a46df816880372cf400e801b00d201c422c855b168614840f681f1047e0c7470e80ef0b4624bc59f857f0ae60ecc1d8858d06422d1c33a8bf700d601cc21f8c05060625a41c2834700c60d341a78289054e1592039c37306ee12841a3834d093101c600d855b08b22f8459e82b5168610a421a834480d32d1c00d801d167a2ce44ad855b08b22f84034406f967e05ac15785771b8101a62d18b43063a094c2148435056a332c3b08345060602cc5ad859914260922031c28b0411010e0b082b880372d0c59e81ed0036010c07783b30b1a2c3c0cc8b7c8087010c5a34051968217fc52d4043967a2d0c290801b00c6010c02881cf0b46061c14887c90b762cfc57886751aca35fc0e14051967a2d0c0218b411672006c031852100a206745c980550b462cf40288b9303320674021807100e62cfa02aca890bfe16644238b3f085a0e2a028cb3d16862ce400e8b4103da006c03185ff15120204021800300a22a242ff85210b3207844238b3f085a2ea2028c5a312b62d0c2908281057a0abc59f805515e219d4152827f03e607bc1058353161e162c48b86c6809710b40894043967a2d0c00d85210086061c63c404380362cf40f68b4300c610d4633804d06f6000c00e8b470a420dd4181895b0dea02c458785570dce162c1738b4112ce0ad40348b3916de168c678401b968e010c0f884590ab62cf40f68b39003a2d045a1823f1c3a03bc2bf83b30b1a2c3c16c81990bfe32746768b3f0b462d0459c804b151218640288081003601bc33a8d6f0cc600843278d090bd606dc2e881770fed01be37a8117016d010e5a38b41167a010c0c38a89167217fc0ce801d140201bc03b8599060209bc13b8ab9167e028c0028d2080ef2cf4021819900ee2cf40218187033a06645c9806f0b4601c203bcb3f0b4601ce0f6838080e32cf400e81ed16822ce457885e100e6256c2ff8a89010228040f88381116a33c402a8c511ace00843098869053223640bb8071146a2b445644073967a07b42d58b0d160601c41c08b3e80e32cf45a08b3908ee00744ad81ed0bc219d459c8b410bfe2a24040855b03e216346788b6f0042146c1948def0b6101be00e8b3d1686010c0c38b930332067437a806d1baa10d40888bf7161601c42d1805396722d0450085dd19e20b2c1674043968e2cf4021801d00e601bc029407392b62c5459c8b4114022d0c29085d70bfe2a2420588470eea02043c0807305f6166418086950cfa2ae446c8b3f175205dc41d87090e0e26f433d87990dc21b944dc406f96721a541488159003a256c5a08a01167a2d0c29085ff1512211c3ba8599060202043538e17167e2ea405181e5055e09ac0e98d35044e01bc3c4856b19ae)))) (q (q (ReplayFast.packedGroup 6 0xbe66683bf1b4201740018e6b1bc218f41b58d55093a01ec6c287af167a006c01080270b56098458981950332005c75d86b5168e256c0cd8f691df6339479e855b03e2093422c858d16be2f4473f854b0fde2cfc6da828b052a343c2b9856d087e10bc66f827314ca328c0af83931ce607043f28e89117a134c6cc88c11d8a231409f4017968e06540cc856905da005c297840d17ee01fc04c83c4804f2d14010840d00322cf417681ed179e2d142b482b503e2068c2d18459074a2fac1418bf7133208640594003967a0084001850302b20a440c380450079000e2d1800280472d1c50c897306c500665a282ed0485000e59c85ff0006009c010801b167a2d1c4658a8900461a544238cef00ee166459f81e511962a243ba8523055e175c0ad809f0ad20064017899b08e22f844d287eb17f20d6c02a805b0a5d008e59e801b0042009c0018a8911962d1c59c85ff0096008c59c8027167a008400d8003168e027c5a282ed081a04840f68bcf088901de5a28a010e0634ac0c9402f88ae305a011c0231402256c5b186910c9e19c4309802f17a6215c4278c2514de1c243038a9b1bf5012e192819b0f75008e50085ff0e5a0282001cb3d061a11645a38b3d0b56006c59c802700422a246088b03161a232c58a85ff1432069c0118a0116c600bc538877d162e012c59f816b055e079403b808917ce33c424385770005022659e801b1672009c010802316c617fc5008b151822232c0d3802f0efa01dc5868b0300962cfc0f282af02d62a245388b1714322ddc2bb800396c6280454488cb0bfe08e426284ab0162000c18181930bca076c5b7407792b62c0c5868b390d22193c33887510c262ad44278dfa80972d8c4ad8a8911722bc433a85e10c5a36e416987e90e96213c28d402f96721dc418b85eb0eca178432786710ea22cfc30981f3050d008e59e8021162a07b45a282ed081a04845a28bcf0045009e5a384590112006c59e8021004e012c03b808b167200fc0178b3f02d6059415f80a9119618e41f2841e81530b9c3df82d0805f280428181590f6e156c24882f1119617fc5448639005e107a045c1fb1689022659e802100960c9407e4077962a009a025c0270042006c59e8b390bfe211c03b804b00422cf422b81a68097266c31c88cb0bae33bc3ba8a89035611c451a8a3317fe2c5c0ad804b14021a9c04486d480972a243ba88470bfe2d140a187eb06ba0cfc0f6804b03d2356a044c17f0bda064a03bcb15004f008459e802702b2140c1488187008a00f2013c5a3167a008400d8077167217fc0138a011c6a022c17380a108e2232c5448a330bd6148c0f780a9116a0a2c14a8c5102b6022419e833f0ab61242050ca8911962fb453d80a112cd01de59e801b0042009c59c808b0152168c0f68b75033201da054ce35167202dc5a340a191162d5a045ca8904c20c5c04581ef17a231440ad84591c6a07bc5e88295051616ac5898c11119601a458b8089067a0cfc2ad8490811716ac58981ed04c2066403b40899ac6156c13a808594ca03a203fcb47081a14bc0de864b194a02c46488b3e80ef2744168855b03e21634410846506b6033a013cb4700362cf401081ed168a0bb42068121179e2ce4013816c80e73334042402783da2d1471a82ed081a04845e780231512232c2b482b512da2d5434f869b07ae2e745d08a7b16ea000445283ef07ea0b4403f83c31cb6019c5be835d016a2ab416a80b1075e189a011c5ab162609840cc8d5a8043006c59e8b39004600840138077168e2d0426e823f08b207c4039407780422d141d280ee80e72cfc33a8189143221842ad85a300a32cfc5fd8cb90c0a038c1a9402783e2168c3308b4500ee22d2010c01b0042009c0158b3d011201cc02840899682006c0108023004e2a240d940518042008c59f85991671009e5a28b39004600842cc8359167d00865a38b3d0036008c59c80210d66022c59f802715e22d0446580a100a100862d18ccd077e368402e8e691bc218f41b58d55093a01ec6c287af167a006c0118027011636a40448ebb0d6a2d1c5a08b390bfe28046f0809f119601dc0288a8916c618cc49a802110ae213c30380a1167e36dc36b8bc5055e07946df8af91ed20a140dc8317121629ba050cb631172256c2f087db01ee24046204089968e2ce40448359167d022e2d18b3d1c6e2d1c2d18b3900362d040118027013e3bec75e8ccd077e368402e8e691bc218f41b58d55093a01ec6c287af0d6a2d1459e808b167a38d2045cf691ad21f2c0508da100f636146d48b4501160c446df83591b69022e7688ebd168a190c734853d01160d646da40a19682027c0f68a89196a08d4173872c81173af4045409f8d2e2d52044c675143205bc4c48c90804f009c011801b0b562cf403b81f11169009e75e8b450b5633341df8da100ba39a46f0863d167a07b45a0801b16720dac71a8e3716ea35540cc88cb162630442ff8a89093a14bc0348d691b5201ec05087cb1b0a11cc3d786b5168e2d0471a8c1111962d140348f69004e0d6459f4027968a16ac6f0864306b236d46df8311013d008e59e8ced004e006c5a08023167233bc423823f167e2d045448b390bfe11642ad88cb1c3a03bc2bf83a5076a2d14500808300a22a3c47f817880572ce45a08a01162a17fc42387751336132c5a088cb0576) (q (ReplayFast.packedGroup 6 0x1fe46844003968217747198a14800307c40008003047e2cfa001cb470012000400185a300362864000855b08b219d459c88b9047e0034430818900a1003659e80010e26001a004cb470b46006c010800100062cf42ad8459116615cc4978b390e26001c4238d43000e1dd41d883b308b2156c0f682b5004a2fdc5e7858d1ac633ec6d2806705160a5464c8d2d1946379c2888499035e0d1c03c400787620ecc5fb81a280072d141d280ee80030064004801b1672001c59e802103da000c2cc8b3f00020034008c5a30701000659c81bb0eea2c545a3802f0ed629f454389950b322cfc0f282af108e22e44ad8a190d2a07b45e7801100020b8c31b893d1b1a02c4432885d0fd236e45748607170227ec00e830880232ce42cc8b3f055e2fdc0128459167e07942ad806f0b4608c43938be1002100be45c895b0d2a28cc39686370dfd00461078bf48013006c0038019167a00840dd801100122cfc013c55b0b460c3c7124009968e256c50c8b39117217840118af10cea1f6c66f862d0bd60b4c6dc8a670ed61d2c4df89bb15a2260c4c58a7d0b161d6c04685f90da200246bb4011967a07b42d58027167e00bc0088380805f2cfc0f285ab03da12240068380804f00645a3895b000e006c50c8b3d167230445818b0d0b5622e40f685e111ba008c578867519be17ac169862d1b721d2c4df89bb14721d6c37e860f0bf218ec4a087e9011a213c5ba8e3703321e1c0d683810b91006659c800700322d142cc8359167d00665a2835908b2008459e81ed000e168c00c8b45004e2d1c59f8af112da034c18180c717ee2dd2013cbcf088900960f68bf7179e357200ec93f06c9001e0038b3d19d9001e22c8b3d004207b40038bcf04022cf459c801b0042000c0128027005e07b40038bcf05ce069c3ba8329184a0c9c5a68bb5168e256c4238e6b0f722374578853f0ab600745ff83d7107604b42f9885b0daa168c2c68821194a024454786770a0a2a1c22187e91c9a04a200ec021168e156c5f08f4d063a39fc59e81ed179e0c9c5a68bb51672006c6a18efb107e3b440d38f690c861dd466683bf1b4201741b58d55093a01ec496884719ca3cf44ca85a3038216346b4838103ea32940488db5038e24cc66f89cb029a052c00e8d0f18861ecc7398e130f9e231c4628611129e3564110400796722cf40178025000e00cc5ff8b3f03ca07b42d18c8b07022b1c05882d9186900ce0018007167a006c0108025004e2cfc0b581e5056a26540198021004e006c0128995167a001c17182e9006900ce24a84bd097e091401c803307ba0f6431a4035967e05ac0f281ed056a168c1ab8201070209145fb8b7c800f00bc59c8b3d003600840018025004e2d1c4ad8d43034e07b43ba88470f722bc43db853f0ab600d45ff8a3507ae20ec39582d9025a17cc42d8c2503e2168c6b5858d006e03641788a8f0cee14145438c97000d00de4ad85a3156216344b08d61137e26ec3f48a8b117500d60128b39167a006c0108003004e00bc5a3855b0a7e256c6a181a70eea0ad44ca876b0b4607c45438a7d006a006c0128027167a008459c802f0006069c5a38af10ab626540e087750ed629f454381f10b4614fc46e895b1a860ad44238e6b007a06640338e5b16fa205c1a8828b052a0ff41fd8d2d087e14d438680e9060606bc01b889c807b008417482e31aaa33346d08ce503ea168c6b58ebb168e3bec41f8ed1167a069c7b481ed077e01741b5849d00f624b400d8f3d18760b442c683811cfe24cc04880d91b6a071c68786b508f6272c66f88bd1b0e253c2698dbd15521da47398c9f1d1201246b48166806b125464b80070332019c5be881705160a546964007892a12ec0f6858d10420fec2b984a108261db400382d10fd20244726844300be00d411940378b8a1fa2017c459168a008400c8b3d1672006c0018025004e07b45e7816d0032069c0f68bcf168e25b435088df141e27844fb8775184a2d1420682ed0ad207c42d18beb06b20e9456683131bb6028c59f83c1006e101427c89950ae615b42de804f14de10bc5a8839b000e246406d4027962a009659e802505221702012c5a3004e000c735802100362cf45ba803d167a2dd418b81991c6a07b40178027199a000c7358de11aaa3394010801b1672237c5a38a0f01e203d46b483d70f961dac1ea80730a0a07c445a828b052a00946aa8de116ea066471a8f6903da3d3445a828b052a10bc21c8a651ce610d473f8e8907d63b445a3883f077e368402e863d06d6127403d8d850f5e21646eb894f19ca3cf42ad845916be07044108d1b0fca2cfc6da82150ada25ac75d81f909a6011c762839318d213ac26f8aa91db213446f9831f0179009601283f3179e02440f6855b08b2208413a844300be1ac40938041009a0ab4185896a804b2cf45ba8317005e006c71a88df1672009c0108b47141e03d407883d70ed614141ea81f1116a06640f6855b08b216344108275080a15b42048c99192e0b8c1a18bf7004a0244221403d9df62d1c00b883f1d7600f47688d55086a39fc21c8f3d199a0efc6d0805d1bc218f41b5849d00f636143d786b5129e1da459e8b75033238d47b481ed0ab607c422c858d16be208445a8db50ada0a2c14a8273072639cc29e8e891552366464f8ec5009100f659e802116ea06640f6858d0fdd) (ReplayFast.packedGroup 6 0x6640ca80108037002400185a51525000e001801b03462cf200dc19b1679000e0018b41167200e4428801b0052359a00dc01b001200e42d28b41119617745a183a5006a2d1200dc03b006e33947688b391682000c01c803300122c4c0158f3d168e37847348b3f101a33341df8db5059a18f46aa849d11f239446c287af151217fc4288efb161a0bcc7b485a5140227f45a28ebd074a1ad416d847300362cf46b4876903461f2c18b829b0f02312c1208f4d08a62aa43218ec5193e0bdc09b403b806e00cc0048b47168200e45448b390bfe000c4288ab7157e329c01e8b3f1672195c33681a10da22cf40d480591b722d0a01bcb391682000c01c803300122c4c5a38a890bfe21440988b0d05e62cfc55b8ac1157e169459b8d1d1a122d1401d83a50ab21d6c01b86e91ade1b642d78b61167a06640ca82b301460b9416881090a5900f616b8029071d00ee15182670d8d00de5a08b3f0cea2ce42ff87fd1476202c40282c103ba21ac01b842115fe0b5c3ca8071194100e601c8187167900e600485a50c2d00de15082650d8d00ce59e806a80572efc014c0391679008e15a8bf704f90026014800300461eb459c8b3d006e00cc0048b4300562d04080803b0a2a2a243b7403b93ea232c0328a8913a6312201bcb470f5a1a644ba8d5f146202c4645402b968e1eb459c8843168200ac4cd88cb0eea2d145628bff10760d640328b3f119e107a019cb3d19d9008e01180271679008e0118b3d0b462a92017c15b0025008e7b4800916862d04465802900062ce417988331cfe37847348ccd077e2cf46b4809d11f20b2431e894b1ca236146878e130b4600cc75e8473168e008c086812f0076339411182b5030e06743f68d5501862efc0858a890bbe309414d8f3d1e9a3bec54d80d11896190c229803c80472d1c0198b4100122d0c4198e7f1bc239a466683bf167a35a404e88f9059218f44a580031ca236146878e131d7a11cc00d8f69119600a459c82f3167e168c01b8f3d005e2d040048b4300062ce40148b470cd60f5c59f88cb004629ea017cce50446061c0ce802f1aaa030c1eb8a890bbe309414d864d0b7a2a6c0688c4b1df6114c7688769036100f676880ac807700245a188b9167100de5a088cb150228a45d081a2806700245a18b41119600a40018b3f167a168c59c8a010446061c0ce885111ba0b3a014c5a308b22d1c014802d167e15dc2f1402d80062ce422c8d23168a2d046f587b7005a2cf467640298b4600a45528b3c8053168c01b80331aaa33345a08009168635a43e58b3d1ed2168c5a38e7f1066378473483bf093a23e4164863d1296000c59c817d1a3a00a46728efb044600bc14d8199032a11c441a8d511b0a312c11e4037968a15641d2854480532ce44288b410bfe27cc014865d189a00da016cb410bfe04c4544808105a500265a080090006347459c8851005a19740da843505621b0c22c806117462cf201acb3d0b4600d401cc317034500de5a081310bfe2a2437b402d801200b401b803b167900b62d1802c806f167c5528b3c805b2d040048003005a281201acb410006347421a82b5000e014c633403381de0a44660402d968e2cfc004800316822ce401687b7006a2ce401686950066000a01ac775151205c401a4033967e1e8459e882b0dea045c0588b3d030e0ad4036852108b2387c6588aa71afd00b659e800900062d040168b3d052222d2016cd1d086a068c15a800718ce0c5c029400980122d141d2859f005a15dc390402d80122d140198b41005a167c59c8b3d154a10ac5a3819b167a0cbc4bb8123056a37640e54033805a2d0459c8b4708ee2d141d280090b3e0cbc2018b3f167200b42cc832f167a14740cd84e509da167c22f850f074a1c84062896a805b00cc5a2400980122d1a014cb390c9a00a2004cb3d006e168c5a283a5000600e4004802d030e168c30b400996822ce442885ff1512359c0048b411672214454486f11ace04c433582db0531002615a84350bba01b408882db0342002201cc02d033a068a01bc5a3168a0e942ac8544806b04c45448a7e805f0a5c0d1402d968e2cf4001803516722d045a28775005a00dc5408a29005e29cc56b84d91b3a1ec403682b504a900de59f82af09b2061c2d18964805b10d40758b45030e00dc21a806d056a01d40168c66806f156459c83a50ffe168c7128b3e805b01b42ac85211c4e11640168114806b2d14019c5a30cc100be3bd88d914d900864718d78803b1d6417a401b9da20bba001c00319da2cf200cc2511025000e2d180031682000459c80190bae1cdc3308df7168900665a08019167200045a28ba7140217fc1f4817d16860ca46a28007167900660018660801b2cf45fb8a448013329c47640038b462ce4000800d14522cf45a08a950bfe006459c8001001a2cf45a0800317560c642eb83290e6e048c0044019968639544658007034608bc03482b5062e2afc55b8cf10c8237c4524863f03ba10ec4808944800728a45a08a95000e068c11782b5062e2c4c0018cf1149237c2006c001167a2ce471a800d00322d0c0be8b45074a11840cd82b5102e0a541458b4302fa2d141d28e35108e167c5a08a950bfe1dd46f88bdd149218fc210858503ba24ec06081e30a1900662cf803b046e2d12006cb3d063238d2004cb41168a2e9c44b8a0115aa))) (q (ReplayFast.packedGroup 6 0x3664763400180022cfc1ac80068003168c00380031352168c0038b430022000c0008013167a005c3ba800c802f088c18b800d968e000c0038013074a168c3f78439001a35242068d6b06520c8c176801708b2006c59e8559167221446528af117c200e4049818302962fec46e80331471006e6768b3c802f395459e8a8314522ce44288ca5056a088c0118a27062e2e84173802b157e060c541888f0075000600680110006168c0038d6b064610341d28b4300022cf400b8d491ca9005e5ba8bf70132005c5c84011967200440068b43168e001c3d3801b074a000c2068b9108b2168c59e81a70042283c0c88af112da1e9c46f8b130d421dd46a0853f0d1e2784612806513ce0e6c466402183e2087445a40119686237c0068b130b462ce40008b3d145207c45a3896d141e2a0c5d080110446278442587b908c6350429f89e71c422b2c5748ac88027080c1028bcf02d900362d1800703e21982003cb39001a00945a2800700662d1c56c876710a219742d180271686000c21a831d113214c42fc86130da21c746338b3c800f2cf42d180270006001c001802716860c7421a802f167200345a285a3168e009444c803100262d145a385a3004e2d0c21a8003063a009400687a108522ce458d80a7005a350459e86010bf20af4290806d1baa32f41a28c9d0042126c181830704ba27345fb857f07662e1a009cdb11a8a0ec41d98037167a11645a1831d086a14840368cbd06f60d2c1a18349193a0c8424a849b0026128423f8546806f1dd45a2865d15ca1cfc63085f90a6100c64ab8c14805f33b459e400d8b462d1c0138b43004a2d140018001005e00c401a8b13086a1fbc1d883b3001900c6001802716860c7421a802f0b462cf40368dd506f6001c58d8030800f07c45a1831d086a0b1403688b5000e0dec2a2855100c500be59c8b45004e2d1c2d18b3d19da0ad40f88b4300da14841628025000610a421a831d1baa33c41bb8899070a0e0c018802f04fa0a0c0cc8195052a0a2c031896b0aa211644104031863a2cf415a806d1a8a36c41d9834b17ee3824190402f8eea2cf415a8b4300da14840008b4500062ce44ab86a102e600b41a2830702c209740218d57037e09bc3a1822c805b1dd43db840f10c21ed44b14027967a00bc2d180270ab6116400081f100060ad40f688b504fa0a54145821b033203a425c802d004e1164000802f03e2168c59c8b45168e2fec01280311626075c233403183e2001c389402d800e20843f7842f12d5009e59e8a83005e07c40128b4516720ad45a3828f0b4633c4140819d0062001c077876715aa2b0460180270e8200cc02b4027805e07c459c8b45168e0a3c6aa8ccd004a0ad42d18cf10502067401b8003000e1fbc21f8f4d1d763784768883f04c63da424e83bf11f222d477d843508720a2c14a80ef0ece35a43e58ad5180623745eb8e7f111e2a0c6d08da900f610dc6c2837f0d6a253c52183611552327c27e8459004e2c9c6da856d1b2a0e4c01e8003167236641b48e89118239cc14f802c807b3b1476c8c6d1a5e053c47488db007a35545418003167222e42f98ce50c8200b408f403d80760b9c06e8d9f18a900ee5a38af105a604d439b8c3c805b00b47354037806200bc58981f1000e03ba018c02f056a168c140819d03e2098c541876b000e28a4077402f968a000c59c8b471a8600dc58a802f000211642ad80ef1c3a0ec41d9857300722cf2017cb3d006e2d145a3888f162a2ce401287b719da03bc54187751672211c00183b107662fdc01782d305f21cdc2c68bcf0efe019c3008030805f0b640c5802f0b1900de59c8025168a2d1c3db8847006e1d9c3dc803515e200046158c83073600ec0a0403796722d145a38d43000600dc00084590ab603bc70e83b1076615cc01c8b3c8077019459e40398b4607c42ad8459056a07b45fb8bcf102e358c14a828b0436021201bcb39168a2d1c6a1800303e2168c01c8325191e358c01b8b3c80732ce45a28b47004a168c0f887b70eea211c40e8ce7167a395c238872b19da0b64096818b047629ac0ad873d147a28dc0a38919123e004c2c588af0b1a0b5c2bd8bae806f0c9423485a303e20ad428c8dff196e09d41c840358ece28a456a8b15186500a65888028804b168c59f802503fa0ac42bb862505062cf41008727032a066410889a3104100965a385a308b22cf40128b45006a2cfc2bb8b4300022ce46a181eb02d60aac15f8727049e1a1472a82c300060c946b184f31bfd009659f81fd167a2cfc15f872716722d1432e8843006a2d0c0128ae5111e00dc59c8b3f167a0afc393802500722d14572865d10861eb43a08580807305ac1008003007e268c10b403780561d043858580804b00dc2d18b39168a2cfc59e82bf0e4e210c56c865d0f5a16040ad845902d615dc6e082010006092c2ad8b2717ea0ec40124037847e2cfa01acb3f03fa2ce4001831d086a2cfc59e816b0a4201b45a285a308b220bc25d8577147e1b0c21e80a5057e08046e085071a862fdc08787570392032c20940338f4e201c223402d9196079a015c8510eee3232014ca17009d000e0f8800280372c4c0eb801a804310d405c401b95b22c4c5788a6680230ad4720400998da2cac01040038022000c0048b15047d00460048003167e2c542d28b470059000e001801b167a) (q (ReplayFast.packedGroup 5 0x1c5a1800d03e20a4c002809b150a005c2ad8c65179601f40ad8867167e31c40488119001e0c142d1875d01de2d1c0018bcf1682008404185d70f722cf407987df07b62af436d89f88007168c00b8007168600340028867168e036404d81f10526156c6328bcb01de1d9c59f80110c863d345ed8db51b422a146aa836f06d6370c03e815b18e204641828b9b167a35a448882b50006381c6a18c6e80072d0c72a8f3d1b4236d459f8cdf17ae35541b78e2914be1ee45a38b41010607142eb80030db603cc1ef8efa800f00340f88293000a026c00b855b18ca2f2c6388091001e168c5708435161e2d041fc8021168e2ca437a8b3c800b001429d8b3c800b005c2d180090bba003400e80ef00462c5459f87b903e21164593857300222d1c2ad82930eea2a2415d8bab163e2b1400d8005000e2cf46768dd5002a0b9c04a808f1b9e35d411580b102b617dc2eb87830efe007c40d841d0ffa05d400c40058b4600341498017003a03bc5a381f108b22c9c2b980230012006c2ee8b15163e2b143ba8a89155e2eac59f80110c863d342ad8b3d19da00940068da1168635a423e8b150eea309459f8b4700522c7c51a8bab1e7a2a2437882bb0f7236d41498b9b0816020c009800b11ba01ec52f8efb029a000c21f8bfd120a28bc20e80050bee0b4c3398db9179a18ba012cb450266214c242815b0bae31d200cca070031007e22c800d168a04cc63a848510a5001e0738b3c80072cfc7348da1000e24b44998b471aaa2d0c4198e7f0f723b446da8cdf151e310c36d8cef0fc233946678d0f04b61ecc5a485430005006e2ee8b15163e28d43ba8a890de22eac22c855b0bea10545708b430016381c700835b167a0d0419e833b08862ccc00f811b00be075404340098046007400681f1002e168c22c8b270ada15cc5a380ef167e156c1498b410bea1054004803506be1dd459e81ed004a02546e7874502b6007c221850509f2057400d402595c22d0c20a8293002a2f3c16e8bc705aa350c362402392222cf2010c9111679007600b85a30c69005e1d883b3002e2fdc59e400596822d1409e89bd11222b0c3bc80bb0009006e20a82930e8e391c07c40178b4625e415a8b3c802b2fdc6d24013968235a454488cb0036005c6678ce5117217841eb8b410bfe122c2f08a7a80232bc45a34005968a162c16b8893000a160c0ff400d802a2cf2005c9e912da30e45d84009884e13fc2c780ae800f11f40054003817e000c00e8c9f0e9e004c0038ed90ed225ec00684c700223d7c0048b2e80370efc04e8b3c802f2cf472c829c80273d8404b40119ed2364a006cf690fa9001e4a682ee8007) (ReplayFast.packedGroup 0 0x2000c29d8b3c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000000600000000000000800a0084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000000600000000000000800a0084000000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000000600000000000000800a0084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 101, 103, 115, 173, 174, 230, 235] 0x840000000000000600000000000000800a0084000000820000084000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
