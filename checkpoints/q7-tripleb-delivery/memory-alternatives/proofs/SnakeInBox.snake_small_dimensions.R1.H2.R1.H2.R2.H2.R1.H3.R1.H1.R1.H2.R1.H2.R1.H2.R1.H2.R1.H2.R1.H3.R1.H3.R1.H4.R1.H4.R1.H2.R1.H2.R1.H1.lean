import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12681c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3345688d)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11161b434)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e82c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11e80c)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13d84a)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a2544681d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe9dcc252)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x11ee36270)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04406)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd0d9a244)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13a66d280)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 9 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe3dc024e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762726c)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf1ddc256)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x126645274)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xa213c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd7da8248)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17e2dc578a7)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x114621440)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11f80e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x13e8cc)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeddd4254)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xb4d62234)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x122e3e272)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x109e0c264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd45a1246)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x141852)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe6dc6250)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c678cb)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121892)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1376674cc)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf5de4258)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12a64d276)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x134838)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xdbdb024a)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023c4778d1)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee35c5b897)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x6604c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x15623445883) (leaf 0x13065927a)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1398c2)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1328b4)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd259d338)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1288a0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de39c678c7)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x118e2a26c)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a452889) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xcad8e240)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x13666527e)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10ea1b)) (.fork (leaf 0x16629c51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf3de0258)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x128649276)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd9dac248)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe25bd24e)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x17e2ec578ab)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x115623444)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfedf625e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc758723e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1c22844e891) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b8a6)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb6d66234)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10ae0e264)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd5da4346)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x13de744e6)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe7dc838e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x138840)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b45582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x131832)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x11718f) (leaf 0x1386694d0)) (leaf 0x1ee39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf7de825a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbfd782ee)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12c651278)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x110619430)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x10f195) (leaf 0x144681286)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(bitC h 6 1 5 (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(bitC h 9 1 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdedb624c)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3544e895)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c436)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5602c)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12f65727a)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeadce252)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x11fe38270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1422741081d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x106e06262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd1d9c244)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13ae6e280)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe45c124e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da394668c5)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x117e2826c)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18620c21803)) (.fork (leaf 0x1622a452889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13f84e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1c629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12c828)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb9d6c236)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x13b846)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc558a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba372)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x114e22442)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12f8ae)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc658523e)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422744c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x13a844)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b45288d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd55a3246)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x16625449883) (leaf 0x13d673282)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcdd94242)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x137e684ce)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12d8aa)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11d88a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13c8c8)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10fe18268)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e4fa)) (leaf 0x1131ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 7 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c4688b1)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb836e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x113e2043e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6a054)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4581300)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x11a804)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x121e3c272)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10960b264)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x13be70280)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe65c5250)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1378be)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x1d22c454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1025fd3f8)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcbd9031e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x136e664ca)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf4de2258)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12964b276)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12589a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x141e7c4f6)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe2dbe37a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1368bc)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15229c52889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13466127c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf0dda256)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x125643484)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x124818)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1298a2)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728e3)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11de34270)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x105603262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x122814)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1408d0)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf8dea25a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12d653278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bf))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x115195) (leaf 0x144e82502)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(bitC h 9 1 4 (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de33c5788f)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4e01c)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e88c)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13d8ca)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea5cd252)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb155b2b4)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x11f637270)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x106605262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd159b244)) (leaf 0x2023045f8bd)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe3dc037e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x120890)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x134e624c2)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16629451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf25dd256)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x126e46274)) (leaf 0x1181df)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x142854)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe0dba24c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x114e2226a)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12f82e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11f88e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x132e5e27c)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb5563234)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x12363f272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x109e0c416)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd4da2246)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1418d2)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe6dc638a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcd593242)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x137e6827e)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12d82a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11d80a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13c848)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1348b8)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e284)) (leaf 0x3d83f0780ed1d43305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩,(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4778b1)) (.fork (leaf 0x114197) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c4e89b)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x113e2026a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x6704e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc3d802fe)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12a8a4)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb355f2bc)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f4568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x108e0a264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xd2d9e33a)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe5dc4250)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13783e)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15222414809)) (.fork (leaf 0x1722c454889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1025fd260)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xcb58f240)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x110a1f)) (.fork (leaf 0x1662ac51883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf45e1258)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x20220430841) (leaf 0x128e4a276)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x20238440861)) (.fork (leaf 0x1de2c45788f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10de14426)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12581a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe2dbe24e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13683c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc758730c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x133e604be)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227448821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf05d9256)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11b806)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x125643274)) (leaf 0x1be36c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10ae0e41a)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13e675282)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x129822)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728e3)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1388c0)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x140850)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf85e925a)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc05792f0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12ce52278)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x114195) (leaf 0x144e82286)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(bitC h 9 1 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x114a27)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x146685286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdf5b724c)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1722dc4c897)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1358ba)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5702e)) (.fork (leaf 0x1161a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc357f23c)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12fe5827a)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeb5cf252)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb255d2b8)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x139842)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b4558a5) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd1d9c336)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x128820)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3946a8c5)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x11862926c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12222408809)) (.fork (leaf 0x1722a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xca58d240)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12c8a8)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14167b284)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12789e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1622bc568ab)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11562326a)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfe5f525e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x13365f4bc)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b826)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb6565234)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x13a8c4)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15587a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10a60d418)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13de74282)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe7dc8250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6b8d3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11c63126e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xce595242)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf75e725a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbf57723a)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12be50278)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110619268)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1438d6)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe05b924c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394568a5)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11462126a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x6d05a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc4d82302)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13e84c)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xed5d3254)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12263d272)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b45288d) (leaf 0x154878))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10960b414)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x13be704de)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe65c5388)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x102dfe260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x121812)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x13766727e)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf55e3258)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x129e4c276)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2ac5388f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdb5af24a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x14267d284)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe35bf24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x116e2626c)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf15db256)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8569236)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274)) (leaf 0x10d1df)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x124898)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe95cb252)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738e3)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11e635270)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122894)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x139e6c280)) (leaf 0x1ce38c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf95eb25a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc157b2f4)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x12de54278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b3364)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x145683286)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39bc52d4e739ce6291a768ce7314893b3e7398a429d9b39cc5204ecb9ce628fa764ce89146d3b1e73a89e69d8b39d44f24ec39cea278a760ce7513c13afe74089c49cf739ec4da4ebd9cf626ca73ece7d134d39c673e89a49d0b265c7428e7113113aee74289849d7322043024eb790fa121275ac87d07ed3ace44083b69d631d0c4474eaf911e1cb449887309d5b211c30087c09d5701bc754c28d01893a9e0fc82e09d4b223c36187550e553a8e4438501120613fa750c887060a3a7e24784fe9d3b222c17d81ed045d3a6e2f587d30f453a662f587d30c3935066a08e429d2f39341f586bb07bd3a565b28b671d27180c0f7888a9d232d1c7288b489d1f1a94353889c9d1b04744434e6d837e071444384990ab9399e44284df11fa1372734c9bd137e39de1fa888c9ce728ec7278a3c9cdf295c24d8a589cd729cc53a8e79821a221425c88869cff299472b8a669d1728a45138a01118a280a744ce89142e2892744ce891d1639d44f48e8313b639fc4e58e7b137639e47358e6f1ce639dc7348e6719fa33ec4a54e679cce2562734ce6912cd39de73b89709ce739cc4bf4e6f9cde263a735ce6b133d39e673c89ac9d1739d47418e811cf639f44fe89ff13d627b44f389d713b227344e389b5134e3a2c7388e6d130e26244c189771b2625d2745c99701822642744ce751d063a045098a151402280c74389f913ce27644e289bd116a26fa743ca03140227ac46089ec9d0b3a144b98e4b12e93a1673689769ceb277472a89de9d073a0473f89c89d033a047418e751ce239b44cc899b1326261c4c4898312ee36444ba4e839cfa26a2740ce7b136d39fe73f8e7d1cf226aa73fce7b137139f64d08e53134539ee4d78e4d136139e67358e75133939ae7378e6b131939be7398e6f12f939ce73b8e7312dd39de73b8e7919f633e44a44e799cce255a73bce6912c939d67358e71131539ae7378e6b12f539be7398e6f12d939ce7398e7519f233dc4a34e759cce2552739ce6912c539c67358e6d12f139ae7378e6b12d539be7378e7119ee33d44a24e719cce254a737ce6912c139b673589691cda39bc6798cf1128139be733894e9cdb39a44ae4e6b9cd639b467a8cf3128539b673389509cd7257c734c87f12b5399e43d894c9ccb002447d800a9cc7002447c800a9cc3002447b800a9cbf002447a800a9cbb0024475800a9cb7002446c800a9cb3001445680069caf001445580069cab001445480069ca7001445380069ca3000445280029c9f000445180029c9b000445080029c97000444f80029c93220443e88989c8f21fc43d88969c8b21f444088949c8721ec43f88929c8321dc0054e3f90ea002a71ec873001538ee438800a9c7321b40054e3790b2002a71ac857001538ce42a800a9c6320340054e2f9016002a716c809001538ae3b5800a9c531da40054e278ece002a712c7650015388e30d80069c4318640034e1f8c2e001a70ec615000d386e30980069c3318440034e178c1e001a70ac60d000d384e30580069c2318240034e0f8bb6000a706c5d90005382e2eb80029c1317540014e078ba6000a702c5d10005380e2e780029c03172c0054dff8b92002a6fec5c7001537ee2e2800a9bf3170c0054df7895e001a6fac4ad000d37ce25580069be312a40034def894e001a6f6c4a5000d37ae25180069bd312840034de7893e001a6f2c49d000d378e23680029bc311ac0014ddf88d2000a6eec4670005376e23280029bb3118c0014dd788c2000a6eac41f000d374e20e80069ba3106c0034dcf8832001a6e6c417000d372e20a80069b93104c0034dc78822001a6e2c40f000d370e20680069b830f740014dbf87b6000a6dec3d9000536ee1eb80029b730f540014db787a6000a6dac3d1000536ce1e680069b630f2c0034daf8792001a6d6c3c7000d36ae1e280069b530f0c0034da78782001a6d2c3bf000d368e1de80069b430eec0034d9f8726000a6cec3910005366e1c780029b330e340014d978716000a6cac3890005364e1c380029b230e140014d8f800e0e0c0024d8d800e0e040024d8b800e0dfc0024d89800e0df40024d87800e0dec0024d85800e0de40024d8380060ddc0004d8180060dd40004d7f80060dcc0004d7d80060dc40004d7b80060dbc0004d7980060db40004d7780120dac0054d7580120da40054d7380120d9c0054d7180120d940054d6f80120d8c0054d6d80120d840054d6b86ba00226b4c35b0011359e1ab80089acb0d140044d63868600226b0c3410011357e18580089abb0a4c0044d5b83ea00126acc1f30009355e0f880049aab07540004d5383a600026a8c1d10001353e0e780009a9b072c0044d4b839200226a4c1030009351e08080049a8b03fc0024d4381fa00126a0c0e7000134fe07280009a7b02040024d3b80fe001269cc07d000934de03d80049a6b01e40024d3380ee0012698c075000934be03980049a5b016c0004d2b80ae0012694c0550009349e02980049a4b00c40004d23805e0002690c02d0001347e01580009a3b00a40004d1b804e000268cc0250001345e0028023000d34560028021000d344e002801f000d3446002801d000d343e002801b000d34360028019000d342e00080170005342600080150005341e00080130005341600080110005340e000800f00053406000800d0005) (ReplayFast.packedGroup 6 0x220c6e88dcd08893f6e44787471fb53fe66938d1b1a323d147fb88869f9f22243108fcf1ff13fee3e289290f913fe67b7864c9f773eec4424ff7837e033a7fac4bb1fe711dc2374ff19e8a349c68c8d1b1ee13fbe44284eb09e2136a7efc2d711da0b6a7dfc2fb1f7d3a861818ea09ed732a472f8caa9ee306f40674fe78c421cca7a2c885006e22243f68d1f117234a468c8f451e963d347498fe1111608cc4018fe700e2221401a8883006e349c01c8e531a3a346c7258f711172346468d8d271fd93dc613182671bb63dc44488f7b1006376c7b888910932220c4448f6b110a3d9c09b8319111a0fbc23e87751fbd3dee2d18f7a9e8b3f9c01a80391fc2221401b88891ca6392c3f6888311123dac7a2888c9bb716fc0644f459f42221444483ef07d23d142f48ddb1c92391428284b309b9376e7d0888907de376a7f6c8b701913df64108921104d376e1f48f450bd239142388e489fcf01c468d8d1f006a220c01b888911723dac7f088851a4e34a401c8e531a3a346472580c91fce22dc2df8ddb006e222444287ed1a3a349c68d8d19006a220c45c8fe11fce221406488b70b7e01c47be85af1ef6065c44881391f253df601a8039006e22244418f6b1fc2392c7bc888e9bb7222c7a58f4d0466200c7498f7111223dec22384450fda01c424c88891ed63d9c44784251bb639143128f7c9bb737646ed85651fae3dda7b8c49910923e4c7b887c09edb12647b64feb97be2fca7bcc883088e10947bc4fe9988a39746234fd599963f527f3c035007200dc44488851ec6223a7f2c1bf01913f8668c88b9110e349c68d8fe09fc70a9418c4fe1837e03227efcfd71c913f762fb8e489fb710ac43186210e5d3f66445830304653f5e7e18fc90f8d39867308cd49fab39846694fd38d861cc27e8c7d10f9e227279bc4b3092a3cda7e7c85f10f13f36421883d11393f2e19188d306313f264448e1d1c4219227e3c88509ce13bc26d4fc5833223440ca4fc39112384470986489f8317bc4464fbf852e0b5a7dec88509b637b426c4fa39f4622227dccfb911093eee6f98def09ad3e667cc88849f7337d46f884d69f6f11f47244fb59f4217944444fb38a6a11ba7c8c8511f213ec6447842b10c61cc27d7c8850a0a11c42704fad896a16cc7d5c50709fd3ea644383031e493e9e283850b11393e9634589030d113e8e32e866d0c993e86444864b125a19227cfc709113939866678e6119a13e7644384f9098a13da7cdc4990f813e666f28de709ad3e5e2a485471c893e5678e881c9f2721247c8c4990ab53e063648f809f1f222434987e70c9938ce7bf855b1c663e36422889c9f1715142a18e449f1310942234dd79bb2375c2b24f59910a22243268f590cc2198c26384cd09f53e1e44786211eb53e160a181949f071d1c4474f818d8e39127aac123110d3d8601b8889006a220c4478747110a349c01c8d191a36188406485bf037e3d847a9864d1eaa131c2668ea29ec33dfc44780371112188401a88830e8e221401c84451ba21fb4444864d1ec23d9a7bfc565123e15727bec8890c96193470c8f770aca37642f28e449ef716bc09b81969ef3221471a8f669eef37446f78e489eeb13dc48b84f89ea33d4427b4f7391163a747a582331d26200c42487c10ab63dc62a28f1c9edf1a44349889c9e8b3d144444f6d90921ffc2ad85450a863c7472285fd0f813dae3a3888e9ed3374c7244f67910a136448b84d69c1322440978e089ecb388c7244f639106168c7a04f619bde3c6a7afc5ef105e1e7a785cf0b111938d644484771c8a187c2f2864a9c130cac1904f599122123444288890c96193434886931e363d642d485ad1c1210d444e883f0afa209c71a84209ebb1b342a2842507bd3d6e44786c30eaa1cd27acc88509b2139426b4f53899613447514f55910e3d547a94f578a8221242ad4f558cc23d527a9c88f1c96340c3978735084a1b2c722854309663d4a7aac88f110e392c6818f5109ee198c3978735084a1b2c72285431ea7156c40a846e9ea3223c44384b3122e13e4331872f0e6a10947a7c6cb1c893d364458f4b11be08ca7a5c23711153d260df819e9e8f0c744484f458c3e3d0e2f1864a9e83220c3a3842b088d3cfe14b82dc9e7b07ec0fb8e429e77221c07d82fd1d193c160ff8f049e73212c2ad4f379c9e14ec23a846e9e6b20d440f4f339106069c03080aa9e63146c2908f089e5f069c09b819a9e5b221c24a84f69e5704a40cf4f29833e23540cc4f2789663c0a792c121110d3c8e732885f0ff6210c43c4f218d0a24a43444f1f9122209449c88209e3b1df43bf8e449e371a543478e489e330d440a3811103293c5e42388909e2b0a641924f138896220a788c7510eae2272787c8611e193c2637f8f089e1b1cfc39b889c9e17386c3718f098e063922783c44f11053c160fe8e429e0712543bf846e9e03221c280891309f53bfe14d82b310763be277ec0d301aa391a77dc33d06313be62f68ef78fa61e8277ac3191de7096412b8e429de31a1c4454e1b911a1b7c70d86e29ddf1abc3984eed847a090c7234eeb99de33fa748ce9116a53ba67488b509dcf3a445a74ee59d222d32771ce91169539fe73f8a709dc339fc5374edf9cfe29b276ece7f14d53b6e73f8a689cdf39bc5314ed99cde298276bce6f14bd3b567378a5c9da7)) (q (ReplayFast.packedGroup 6 0x26f44df80990866220a764c9c513b23b244f58a2701662732764c9e713aa27944fd8a0f142e2882762cec513ea3b247458a0a9d8f3b247458ec7141e288c7448a389d0b39ac53f507d95022a4273ece6b14f93b467688e7d1cf6288c83e8ec7142139f651a8e7b142e287a73dd07d141a282c743907f9d8627c283ecec31d8a27da761cec320fa41fc73d8e7d20f63a1283fce69138541f683189d2a0f726447ce8992a0f32ce472d8b3aa0ef2dcc72c8b74a0eb223c5c0900d170541ce61d8291187141c64428c950fe2325a837ccc1204a32fa75fccdf1cc63382836cce71cca33a2763cec513f63b1c8318e8313ad3b16762906d1cd23afa836d06313a939a64de8e69110601944df506b82de0584031888d0e82220a834c88f1e9e3914314872aa0cf12642db8562a0cb2bc40c08af2a0c7273403889cea0c3289c514845b08aa392282fcbb517922f2c5dd8bbd175e239c5d24f57893216dc7ab505d8736111a82dc88f0e8e2244447881d0e5a189c7c54fd3911e1bd47e950599112189c3a3839d0c95415e44483a70e8e3e8282ace491caa391a829c8890e8e22241d386250c95414644888310a622092827c1e70406075a826c8910d724082825c5ed0dcd41261d084e0a08f123c27e50458bd2194a820c6992081410e1f6854ea0831a7c724503f84a61a5c444503d911a40e449a86e4a0771e8c49387a4a0731b74446503784aa093c72350359816303438b888ca067224440e893510493a9e17d8ea6a0630c7c448502f91163bb472380451e9940b626d8884a057222c1469029809608ba813c6bd111d4096419832d1121408e095812d1c854086417876f104d407e17382ed113540762268882a03704b402e501982da04ac07581649f3b3e740278886a02f02340478e42a02b0ac41578e42a0271a8c3548e48a02322342f7873d0d72403e4178fb4a01b18b4103888aa017223437189270dc9402677682229f6b1b7c4464dd78e62223a7bcc16f1c8d347622b845911393e363ea87d10f9e1f4c724845108a622727fecc7b0fae31f27a9cf0904da3dc638987191c913fc64478733121a1cd27b9ce011c5222727a8c51511393ebe0af88b302c53db627b88869ec30b7c47282d89eb31d4c3ac889c9f3b01441da888a9c0f079413d826c9a3f1dec16b4ff787d2111a7f2c5250a4222727a2c5230a5222726acc88711163f641818fa9045e04746ac8d431c8d3d3e3668f4e9a37346c44883511e893f8629f853d1f1f18947224d19911e1b2c312872c9a37221401b88890fda346c68c8d271f1e00d444188851e8a03347f08ddb1fca01c401b8889007234347258d0106a20d5444787471fee18843268d1f1c0e1d6433086631f3a12342498f1b1ffe39143658eaf08723d62703cd1f006a220c7a28d1b1a32349c7c780cd019222dc7f0888f006e22247fb86210e8e0d5403880391c961cd471a872f1c0e10e472284931ec134a644784250d9a1cb268fce4b1a32347c69480371e8a3e3c68d8d27019a032445b8fe100e2376c01a8ff71eda0d5401c8fe51f5e22244418885111e1d1c1aa8e4b1116188432686610cc612647a84faf806a346c68c8d271f1e03347f080c9116e376c03880371a5200e47298d1f1c963ebc7b68f729f5f2224441888f0e8e222c31087351c6a3ebc7f84ff79a3634646938f8f019a3f8406488b71bb601c46948d1f1c963dce24c8f729edb3db47fcc2fb1ff13e3e01b8f8f11723d1401a8d270072394c68c8d1b1c96033c7fb8f71038a0d5414888891106223c3a38887110a0a3444586210e6a38d43658e4509263d4c7d7c493110a12cc44588891f5e3ff478d8e490ca238447d24e338fb21f6c44e4f8f9f1e0a344454f8f9c96346c68c80391a4e00dc01a88831e8a22e47fb88871f1e35ac4448355111e1d1c3ad86210e6a38d47f84f8f806e22244428e4b1a36346401c8d27006a220c7a288b91fee221c0678f8f1a36346469388b91ee13e3e2df888f0e8e1d6c43286211f1e193439a8e350d223c6c7038e451f1612cc2498ea30a0e3ff42d68e331f1a241c2b14ffd91063ff47bf8dc31b8a11127a2cd271a32346c7a28d1d01993e0e119888a9c1f2aac55f4f7b95e205c45794f2d89663cb27fcc1ed047534767a28885006e222401a88831a4e00e468e8d191a36392c7fc88910fda3dec7078f6708fa3dc4444888511221fb44418f7b1ece3e0c06785bf051a222c44786210c9a3c6c7fe8f791b860f846eb8fb51c89383e68d8f451a4e34647075007854a0bec16b50058dce2232801c8031fbd40066dc8dd91c893f3e14d8e089fe3381c7224e0f9fee221a703c8891c0e383c3254ff99e8a00dc01a88831a4e00e468c8d1b1c963fe47f8848d110a14144448ff7019e0a3414885bf111e222c3a386211d4612cc3f68fa11c6a17947224e35911e109436687329ad7221428284b308e213727f8c885006e22243f68ff11a3a349c68d8d19006a220c01c8f451ff2033c2df8d6b006e2224442828d0522222c44787470c423e3c32686911e363f6c71a8dc71b8a370c22285a90b5e16b40cb8f8d027212642b14e359c96346c68e8035007200dc44488851116220c3a386210c9a1a447c78d011ffe38d42d485af0b5a3e340cb81390ac215f444e88051f9d38d644588851c6a3d9a7c6c83f1f193ffe1f08f5c9ffb) (ReplayFast.packedGroup 6 0x2f845f95195976e2f328c9cbb9179946465dc8bcea31f3b345d04e91962e3a428c6cb191d21462e5778b02a3132bb4581518795de2c12768cac715b141f683e8ab69d87286c76d4ecf9d9e3b0c4f94ecf93de2822775ccd91dd53b6666b8eea9dc3336466e4e7d99ae33728c2d185154141f68c2907d15453b7676e8a8aa30b461473e8ee11db23b3c7688a52a30b3b7454751839dba2a32775ccdb1dd539866668e60a0df32f48375181997641ba858ccb9216145fe65b90b09ed7324c7b5517d99223daa83dcc8f20f541ce646907a9d77322c75d4e71986e39c275ecc351d793fa66198fe920e630fa7f4cfe9189545ee5fc917997ca45de5ea9175977e425e5d48e95a0ea2e4a766cb631d993b565b08ed49daf2d7c76b507796b63b7a83acee320ea41dc5ac8e9516d141de83b8b76a0eb41d45c24e9196523a42774cb271dd13b9e5928ee6a0f32c847724ee3a2e63b8c83c8b1f212e2cba83cd079167945ce584917195ea45be56f916d959645ae55e916995523b2e54b8ed39cd62a1276dca2d20c539ae8388e6b1db63b4c5268a2b1d9539ae7358a76a0e3286475fc9ef14093b064c18ec0a0db26047604eeb9dd641b475f8ce4a0db41b46764eeb9dd641c475f8ce2a0e341b46754f6b9ed6329c8388c9c9ed73dac658507ba0f632948388c9aa0f73dac6574ebb9d76328c8388c989d773dac6564e719ce241cc6214e719fd2313a75ecebd20e6310275ecfe9189939a67349073187939a67f48c489d9b3b347348e9516e139a683b8b7e9d9b41d45c64ed59daa3b3474a8b6e9d9b41dc5be4ed5a0ea2e2a76bced71daa3a545b64ed5a0ee2dea76bd07517113b7e76f8ed71d2a2daa76bd07716f13b7e83a8b869d233a4476f9097166d3b7e83c8b449dd33ba476f909716693b7e83c8b429dcf3b9c76f909716653b7e83c8b409dcb3b9476f909716613b7e83c8b3e9dbb3b7476f8ecf14a23b5a76ece6b14f5418e8318edd1daa3b3452750639cd629e2760cec120c639a475e8e711d7641ea8b3c3a91cf6220a8b2cc9f21163282758cc2f185a3ac44464f518e021bf47a88f08a2c7069c0d5905d11093bd644883391de94586448833d1de9350643282db05c2044c6a0515f9c9e041c07a80e8a123302c60690352121457672886290bfa17728adce4d07ca0f7a8acc88d0e16412a823c8870a0a411a8abce4d00c20172827ce51209d4126442850920913fce7278ff29f1b3934036805ca037393480d5021a042224268ec7cf0fa234747c64ff79106108c7fb4f2d9e5a221a7aece4d1eb945560fc82011d4a222a736c1bd1cd9454e448825b1df53cae0d38f2a9d33396474c4f039c9e3c0a793ce4f1e4d3a5e21785371d2d454613a88b904dd453e4418449120a3c1a8a6c1971192066a8a5c8910646235418e4fed9fda033279bc77f1e6d3e967d2888a9f5b3eb444351499caa020a8a3c4fb110d45162808886a2870c8444851418632224289fce5b0b9944f627e8886a27713fc443513989c2221289bce510bb9397e72f880ea26b396430e51338d06222a731ce6306b144c60558882a25f111c441512d8892220a895c6e5111944a6370888c9e471d6479151279ca2075a892c0711102101a891c6e31119448672983cea23f39743b6511d8ca6222288dc65111113c86790888aa2331a2c44551178e6a223a88ac72d111d444e397888ea223393c074510f9cba0a52886ce570961442e726805ca21302bc4415107814e220a882c0a91105440e0568882a203392c01950ff8442222287ec733111d43ee08f8886a1f3394c02c50f79c9e11ba87ace5b039943ce395888ea1e308c444550ef844e2222876c223111143ae26e8884a1d3135c44250e789be2212872c6491111438e26c8884a1c3192c44450df9cc621ba86ec64f1111436e11c888aa1b308bc44550d790422242732ce6510f1435640e8890a1a7209c44850d190462242867c81f1121433618d8890a19739341ef507f9cca0d7a73dc03f11120eac4424ecf9d9e39ec5188e8b1466285c50d8a0720fe27ac04b89ec9cf7285c73d50c98252431e0de81a0a18b223c3a0842b1d5d430e10182051c8540ce44888490a8240ca860c887020e03d474650bf911e1cac4978dd6a17b2a942868aa6a1770a7c72150b99cca0d3c1af50b79c96188c1d98394a16b221c2828e9ea1671c3438a889ca0f741ec4ca4e7b9cf6287a837d06f198942c68378cc29cd339a44e05063a0c62742857c4f9110d42b63268888a15705844638164a1530c1c17b889aa14f17bc37350a5977609145de50a395e215c457950a198161c14606509f95e215dc579509d911e1d1c68c872d0c4e391284dd00d0e59426672c8e46a12f2cb40e28b2aa12b2bfc57888d715e5424e5dd869717794246387889ca11f0894444508d9106029c45e80a4a1170c14400888aa113222411488af0449421e154908585fa420a822cf1b208a3922841c2df11c60b5a840c88f1e1a375a764c7010dfa2272743c883015e22bc0554e75873e192a741c149028e390a7e5cfcb11213a0644384991ed93a2611a888a9d8b392c1ca4ec789062212739c6bb0d6e3912737c0c91172033a73fcbbb049a2ef2742c88f0e5e24cc395507da0fa3a1473f8e6f1da229547398ec71d8a3a247408e831cea28dc51c8e871d9227b44f58a29144e))) (q (q (ReplayFast.packedGroup 6 0x41ce8b29072a34f4af48d351a5a57a469275eceb11d7939c67588c2b1ce14c3e95e8c56a61b4af462c530b8846109c722530981f24442983c1bd1e554c1608281091c854c0e08881131c854c0616e88cd05c13d564429049074214247aa52ff9c9247ac2fb87c6a5fb0a3406580c900d6012c72152fb90020b5a97cd1291246448a97bc849252b20bc94a52f5910a44e47aac90f205943ee87d88cb1ea941565dd905517794bce181810f05ad4aae3a092aaa5e32bc40bf8af2a5df2224121803d21dd4bb6448854110964352975c1a722994ba642484990ac54b9e8f5876f1ff54b96763848102c94b8e3b791eb0f494b8608581bb03394b7e7fe8c80a5bb17b472452db8b56438a96cc1bd0112066a96bcec120da3b4c7078ecb217a2a5296ac74108524452969c2d911e20b6a968c23f0482226a73bc5f11cee3ed2967c0651f694b3631392cb8e7a4452881c883220a22cc88152c980c605bc0b252c7974e222c5e48bcb258b42945d78b8f17314b0e5e28bc7214a2e3c8de52c18aba246c2ad52bf8c3e188c722507d8bce1e7a95dd06d15024aec83e52bd98a21dd4629506d94923b1c5254ec1910a3b048b3906ca5773b748c2522fa45e223295cc2fb05c54ade78d90131e994ad685e8a82a5671c6481c52b18086346c88052af9452036c513529ba5361f22956cdb71b263912932c88d24ca2222955c3f31f694aa64829004a54f387c70c9128a54b042c0df8fc4a54722143f684811ecd4a868568e1921c14a7e0f491269eeb3dd4443529d9bd242ba94dce170f814a664438505091a3a8a925cbdb17e2300c925529791123c6c72485eb22394a563b790d6a4c7498c88e5293848e391a948c2e51135493e0dd924ea51f1414724528d8bbe44da945caa5024e2a9a831caf10af62bca745d0bd152a45da767cecf1d16418a944ce7b074e441a943d06d1cf63b02942cbc525072e645d75281954a147c5534d27a262349c883511f981609fc6064f519ea2447c44e527f910e123c3e48df5227549f66308c6ea4f715fc7245267910e3a0424c9266a4f32b245685277910e123489d8df30ac949d6443848d0ac637cc89d527386560c92938caf10afe2bca7b8cc0b1ee23032937cdc91b86448a6e6cdd51b9a448a936d0051b9e3ed2935c13f0282390a934c133026a390a933cda52275492e8d091cf234630948d28ebd249549962f4911d1c3e4012931c901223549862408884a4bf43dc722525d9c923c242fa86faa4b706fc06252599806305a6d9cdb31b4e451292bcc17184949565aa921b16ad494e7268e42a4a306fc927c10b0329493617d82e09f0b06f47c24daba1c636ac873524ba3523164922924998ca491e6398c80a48b46c48398e6122fe39f47ea8ed8a48715b47245241896612dc722523f95a22b9291ec52721d148ee856892321b948e617e92249be31e7c6f887a6a46f0e6476252359bee37ac2b152338bde48c68708dad223948be7848e490bd244aa916c88d0bde20ec7da522b91120e9c3f690e0a453220c3a583a7244f220c1f985ab225d489608582d6a447042c910c30305ad487e2d19212a43b22341f891f69b6336c46d6912ca43717c444652198e761d247e85217a1160c0c89952158b3e484e25a8596a423422c16d520f91220cf47e551d79e3615e48eb520d905e2244812812f2061482e44387ff1d0148261ce8ec4a40f130425f8e44a40b479444384c305b1480e4418d1d23d60e848a75201897a12ec72251ff873e3b128fed0ed11b643ba8fdc88d07d620ec8fb51f989763fca8fbc88d0bde47328fac7a51c3a1e7a8f9c7710ee639128f8c5e5226d41168228888a3df178c8ae51e78ee2479a8f6ce432046457a8f5c7d30faa39228f4ce771105479e2f3915ca3cb0b6446582e0a1770a7485d51e383d6449a8f0c0f52221477e15682ab1c85406e03680612035477601d810f2201476e3a6888ca3b31ddc3bc8e44a3af3dbc2b98f1aa3ab1ddc8e9c5fb226d47463a1888ca39f30645ff8be317d54736446873d1f69472e35182451111472662f8c709cd331546188e68a38f303c6105175a2ea30028e2cbe71801470e5f38bfaa3832f045eb51bfa0ea2eaa8decb95175541de5ca8bb0a0f341e483b51bb95ee2c2a8b5caf7162145ce8b48ae09dc72b345704edf959a2b9a765cecb157d3b965438a9e9cd739ac54c5177950e2a628bdd17922f630428bcd17522f22ff28bad17522ee2fa28bad09722ea2f6284bce95212e2f0a74ad0751d2a2eb283ad0751dca3b7c7718b5ca0eb41d45cb4ee5a2e23b948b98b22a2e345bc8b88b0ca2df45b48b78af8a2db45a48b68ae2a2d345a48b58acea2d33b2c8b48ac09d973b4c7658aac9da739ac7698a9a9cd73b6c7358a88a373340c6808e4b00963cf401951b785221d7282ac2550d3a1a8412790549f6712fc3b98e4f092a11e47d94fff9c9a0ffc7ff4ff59c9e1de42a38ff4a36b17041dc51b38ec20ff2837c8070c0d3afe40387f4a0e321ac2044ec390d21ab2767cecf1d85418e7678a1b20c641c45174edb9d9e3b6c75f8a1c9ed73dac837517da2fa41ba8c0cf6b230146c68be9180a35f31e464351ad98ee321a8d5cc79190946a663b8c84a34f316c63551a598b631a28d1cc291ce146866048c1ca33f301c60e519d9812306a8cdcc07183546665ef8bf4a32f) (ReplayFast.packedGroup 6 0x39c498651a59ce24692773cee71dad469e8c28ab4a61b4c348d34ecda61a319a76aced524aa3b345d154239daa2e7aa10ced517393af66138ebca83f22347b885170a2a424299dc885036216bc4414f4d9e9a4cea6accffb11161f243e288031d2608ba695cd2b1ab14a7e684929ea77f17cc9df535f92424d7a966d2cd111d4b5696a888ea52b4a5444852f7a5ee22428eac6c723a95076448882f0ede207a8f7c6b723dd47760ff91dca5531a7481b86a125bd42de1cf90b6a5f34be444650fba1f6221a70fc52f07c60ffc8654e199c32223470f92a9254d48ee91d8888a3fb47f444451e78d6e479aa0dc353204a20448184eb5a3d23ad2772d1831dc950661f49417880a3d72a0ac35521a1504e0e281bd2581504642390d2a3eb20bc8fa540f90964342a06c2a70552390aa05c539219d502617982ff27d5501e4489015219950167c592f6a80722441a890cca803405489353ff905e22429fec42b27f716dc2a0921ea7f317bc44453f7911e4034782939b21f94fd644886b3108e4a529f9c88f21fa3fc40cc842d0122220a9f8cf0527df0bac16c53ed984a3af29f5c1a90346226a9f4c089012e3bbc441529fa3be4a7a9f3c7d30bf21f129f2d29b1c914f8e284913ca7c3012c06653df9b5e368c8a253dd85420a8c7214eef911e1d0477753db8126025472153d98bde48aa9ebd1a323494f565c88b98a7834eec9e0889aa7a71d044464d338e82375a697cd2f1a6605829e8c88300c63a1a9e7c6290c564f2a7f4cc13261f4c3c6118fe8a13707e49cd909a9a7b2a947a28aa69a7334e469e81609a6f34dc69d8160a79b220c78988fd20394a3e284928ea79714fc29e8e44a79328a406e8a26a78f223c9d98eaf0e7a22329e2c83921bd4f0e6019257a4ae3af29e0cbbb207e2ef29dfd1f30bc244da9dec5e7226d4eee5de8bbb049209449dcc88b212622229dbcbbb11ce2ef281fd03f0496222a8e3d1c71cd14ed6146804d01994ece35e888ca763223c9958f8f8c4e3e3a9d7c04d110d4eb644890cd11d2450a9b0c88702164d829d5c0db08aa220a9d4c5611222157a76dcedb085a27b450b8ece9db7220c501808b13da3b6a9c7c42507ce14bc9c753a7911e223435e90c4a74b2b748518ae515f54b6e44283a725b54e8e4418a031db54e868399249a61a49229cfcc8120e5417e82f92c6a1e743cc4475329911e10b4994539d911e3a944858f5aa7371cf444450f3a22e242c87953998eaa222a955d2ab11193de60b68f78a21f4b4488750af910e123c3ff90af123244f29cbc47d0f3d4e564438505091a44ea9c9c4050a8a3ce29c8c6c10d8a39129c7c6c5080a432a9c6caf115e6427c2c0889ca6ff044c68081ff00764dfa948c2e925214256580909515ba2b929c5c88b03f23a729c4c19d117e06529c3c76f270b47ac3e44f8391163a2446e8f82a707211c8105381812a4402965c88f0d724b2a9bfce43202e44029bec3b326f712dc9bcc39b1d894dde83192711c9142de25b90b6a6eb220c3a383a722594dce44786b90e8244529b8c09326d54dbe0c98b06a0d3223c83490f2a01322241759008a6db0bac444536b80d6442a9b4c085010e390a9b3c28111354d9660b8c81184a31cc75e9363a61a31929b0c3031d194d7e4478d19222a189c7cb510f85ce407c76582810512443a9aec3ef1c914d6e218842f1c894d668f491cca6af031445e80c6a6ab212c41453539d2645429a8c3e9269f179c722534d83f2222a9a5c27111ba09ba9a4c04d1fb14d1e74981ed268b1f2c48987c4a68701bc1385327910e4c9c695c88b110e011c1818f831a563ea27f6c0451fd94d06417876f26714cfe2d18884a4df2234937915aa67b16841f9912ea3d301948f4533b9f063d2c8458e930f814ce63d0890f0f4d4cde2a0884910514cd6729827b1c8d402644481f920114cce3898e489bd337a489e5331911a179c4179004a65f17fc89b532d911e3a943aa90698c5641a2995c88f08564ca63a39114a64f01346ac51f18c4a47c2992c1b102b94c8e6a28efca6431ffc756531f81ae43d27b1c883074e3d8a98ec76f108e20a298dc0eb01e24442698c0c91a62031298ccba511162f145e39093172246f2925d11d2462387c7244efb9122050c77d52bd911e18843a391129a8b05746a281609d97035c06c889aa56b221424087f121c539ae3f887ed05b607e44444f95912221247ca4edba55e3b6a87fc88921fe238c8775245a3a20a4488b52df9cae39228d7c88d255244a28b2d16518ea46bc96f9244a50f41b45498883250e280c73588871c1e4ad47654eb1a2ca3ac495e8bcb17ba2f149255317a2ca49128bed16522f9468e75891a29cd34af47588e689d77459475d4fe99d623fa28c1d06d230541e692a9078a0eb41b492a8ec120ea2ec276bd2551dad45be8368ec122de2c4276ad2551da9463e92a918e9dbb41b476e5185a0da461274ad06d24aa3b0474a51bf9d8241b492a91bea2e741b47609172a2db41b4760916ca2f33b0492a906d22f1425e760906d24aa425c5eb53159d8241b47355171a0da3b048b853139d8241b48b78b0aa62341b47608eca9da741b47608ed29db741b47608eda9d9f41b47608ecea2d341b4760916915cd3b4695d8ed0a2eb41b492a8ec122e946c68b291b09ed745947b55181a2ca460283dd16520f5)) (q (ReplayFast.packedGroup 6 0x45840888f60a9fb3c3480254fb9c463874a7d94e529f946ce3e987a69d6f06f49ed819aa9fb14c4a7d8e231c3a36346c794fd1dee53e47638dd91d6e121c8d991af20e236e475a54fda9f653d470e94fd0a623874a7381311c4653ec835816d259153f644594fd22ba3e2a964d1af20e2220c8f481a7215541ae29894fb1c46539c0988e1d1cb241ac46391af200a220c8e881a725924022835c53129f6388ca7381311c3a39648d79005110647440d3906aa37746ec83c506ba0d640264448e47007a4022a82d16711093e3672190171de63e32a81c1f925a2226c17990daaa0310a4315937ca9ff42ec98182d8a9fb222c3ff85f70c560ecc77854fb8d722232a7cc7d3267153de13988bb04e953d67098e21268953ce0fc900d24122222711ce151c464d12a78cfcf142e4abc76954efa92e0b6aa76c88b051a01346e052f99c8a4e4489b4dc191160c0c0fc90d8a2bf03b48af54eb8c424034911888aa9d353a47e7c9eb012e27b270ece111c3a4d1270bd42117653dfe2c98b069a7736346c48d3b23d64d1269dc8891c2a34ec40d8f7e9a77539c69d8e130be6385c70a833d06a23f3c44790711b1a363c99c87a11d8e376475b9001090e46cca754d3b9c2e385444494e71a76206c7bf4d3b911234ec14d854b0f413cce47790309eff53944474d3b82720d448a994e5111d51ee29a85371c89539e6c68d8f09324a6c3ff87f92116539c9a28e150be63844709947b1a76126494d87ff0ff2222c84594e7268a51ec44881f929c2539c9a28e112672221269dcd3b112204dc4488f7f1112224419593390f423b1c6ec8eb7090e46cc7998e452002370497c4f7f86a24eb414d9339110934ee444853311220d44448854b1a5e349e14d91869e67223ca75cd7922363ad48384ebf9dda05d49685071911a40e44999128a8f738542fc8e110be6222c24c8d8d1b1215042a285311f1604e4447888d0d72539480291af2252222439f91e91d6a07e4a3d83f907f64c048388ebf29d6220c0d391d11c96363472c94e1215642ec869808d1e660d546938d3b0336391c0e2912502f63dfaa75d3390fe61e9aa74ca171d9d446e444839d0c4e1d1c88d54e79b1236348f554e5911a1cf480254e39c9a3912a70c2eb05364c02a6fd1e922514d4644691af26a2402aa6ed33b0b0e50baa6dc7c712561f22a6cd1eb08fa40ea96fc27b0e264b7a7aec0711eb9535e2149208a06f2eec81b8bbca9ab3b9c57d8b0ea9a72eec954d2a9177953462b9910ca99f07149744ee7a30a3b9a83cd18520f13ba68c28ee8a31b46148c64e91a30a3a4274ad1851d2946fe8c291bea12f461484b52dfa5be391a9b6c62126d953367f290e8a997077c89354c983760652a63c137034e50baa56c3512959531635e888c9fc3189c7f053558d864d5269ac2751a6a09aaa61c93921f95306441874b074e44baa5fc891106a1acc86b524986063f7a8cbcb99176a417c8c88bdd232e2fbc8cd8c0327ae305c8d493ed24924c5a82fcbb520bd3cd644886b91e6952f6026925aa977224443186c321a952e609e825900d6455aa5bd0a117ed49e657f9095214649e2a5ac04d1cdd41164448f1b208a0e9491d54b39b9e1b5c36a924aa9634094418815ca7c7221c1d893e2a95f525c175903aa95b4b8445f924ea93b527449d9498a4ef49dc4849274a95716dc9e58e4509261592a54caa50a4e2a9aa53cbbb0d422ef2a52c4b51109528ea4b82eb0f39528621c843725e9527e1948e62a93b1b6436b879ca93718ac1d99132a9331b6436b879ea92f0bbc3f78888a92b1f0449d87c2a927223c39e86211fe152465dd8bbd1cfe4a4aa47c82f263952368a2913b1f3a422c86c548b838a4e4aa44c90121cd48be6c48d8d245d521e9f5819aa90b223c39e8fe6a907166c2d2889ca9030ec42849146a8ff223c4318d7b1af210c49965477a8ee2232788c5070a163c42a3ece591c9151ee17782eb25ba2212a3cc8631f2e4c72a3bd35d1e1550d644686ff286951d66bd8d7f096611dc249945aa8e7218c99b4fe7911e1d547f354719116436c4588e88a8df2eec8098bbca8db11ec2b5946b8a0a4432a34c88b0612013486c54678112220aa32c1c50b6e3cbaa31c883034e4f4644180d327a14d9e1419366a30b2c7499d8b1aa34f469c8c29461153946168c28ab2a8c32a945538a95119e2a4aa2fcbd317a2409c446545d884e4822a2dd1d924bd516624085ef28af1e74a2ac93b0f3d514e6d78e48a8a3422c16b544f9b7e3784722544d8d2e091c445530982560aa4984544ba1160bec3e4544991221dbc86951498c4e48da926c2a5249934be3d089250f493f3e7e788909a730fa48654d379a6e34e46979148a88f16f43ac884f1cc951162f18e73226d510e9879441982630548508bf7238550fe0d39017032d50ce44283a128653e7e3838f9ea87b2214282943b88fa439a701ce03111a4cc44178e1526ba3ed2a1cc88d286f1ae444754358bda46baa19cda525e94b7641791eb25c64d0423e92dca85b1ae4a16543195e205ec579542f832e230c0ce542d905e434a8c3c89106564eb28c5d18b230e2bc45798ae911ae2b72a15c351202a4502a14c8310f3d509e8968dcb225d50960d3813703413b5e0a192d89e5b221c3ff8f2ca1a72244867891f21a54c361aa8863032d468e8d1930c9ce3) (ReplayFast.packedGroup 6 0x14fc20285b71f213fb606a8fecabe304f4af7c06102b948de1d69236abdb1f5424594daabd70cac866515d910634748f583ef22b955fe033957ea0f31d3c9e25313a62641e2af4c5a70b3a3f42960c8510b6e4b02af3c5b70a56165a732c84d1cc946168c295d6abcb2bec8b55257980a495aaebcf0923d6575c7244ee79f2e523a8b7d16f1dcd4cf699e8882abc710942148e44abc3366472255df88061bea6facdf50f8557766368c5d1ffa491aaedce0f1dbd576637b86f52929575e2fc95d58bda44d2960c499258137ee6fd889caa572f1ca9555d3a1462beaae8ca2901be289aacec28d2b39573e0df81a0ab9b289cabec0e12af9572e72b9490a37f41848df55c98fa617dc3e555c79b1e36246c692feab8b3b346395319972222244458ba7214a5592a53cbbb177a529c8c25551aaa244ba9dbd52b276e4c62ae1cbaf2b4d57060db9269034156fe9d28f7b15f556f66058c0d2b7709e413e889a9d6b3ad444855b99cae391aadbcb131dd156d61a98137285d56ce63d87d718f94b7e13f92deab632abca9355af9e7a56a2ad6c3270649567612c959cab5701a413f826cab533bcc94f8e42ab4f2f14a9555a587fe456aad1c88f0e7a4d6c75755a1a2ee383aacfc13b027a390a916c5ef0e7a48b441d854d29325392806d00d111d4c1e0449306ab3b01ac135559b89221f5423f95998ad64432954cbb323223fac5c88bf71732517c5d78c0b181a3ac438c92a917754d968b5945ea5532ecc8c88feb172222245fb8b9928be2ebc88f92a91d6141565fb9055266a2f248cd952527ae2fbc8d48c0326c9565e7078ad2ab2b1e643cb8fb4ab27383c7714fd59816303488f92dea16342c47ea51c1a37a534c8e0559197362eba96fc71925bd563e1f78719201556365d7958b97fe56265e2952b17d5561e5dd824717794b0e961952aaa7720bca9d527fa4ce49faac2d1eb0f8d545644581e1047a3d2a98bd52f1cb24dda9d2cad327494d969b29316a74b2b749d28ae52a29560e5878ee6ab03383c5698ae4aaff017c885557d81c6226aabdc1e7224d4f96199832720614a16942952aa4e74f749395171a2e241e293fd27f27c9491e8d49363248e4c5aabcc3a3215955de2f7882f24d955d6282847d21d55206a408886aae70ec48a3557197da2ffc5f19440a3bb012404391dcaadf06e40645507aa0e390aab6c06f26ad527e0d78283293d432604481a7219145261d69148a37f46fc74a91c12ad742945c75569866a559e1939142aacb46f48e055639c2a384480255619b4244f28e3c52d0a5e39128bcc5ed0f51352e0ca8d4b032d39962dd8e64a9cf539c8bc8bf72142471aaafc0ed22215576937955ca51b17cc946555d9c36392287bc49321ed556e0da81a30339556629f954aaaaf3b2c737555588563e12aa0c9152a81554e72491eb1bda40eaaa8cda91e254a165d3888b11122e448529284aa9f224419c91e31d064502aa6c741225d552e2028d38aa933c241f7900a9b7336e47225547836606828e9c5e723a5548e1f99522aa8b126c7639110a5c304a49705543981609ec606548f8d66523a961cba711162e6c5d792c2aa8336246c6917aaa7f49b478d53359816303488f93351ee154f66c38d8b22f554ee2f78fb4aa7317b48d955378bce17f489b5535a86a51da959c3ef256554ce28985191c9137a66f98de8aa63179c8ea552f95e24b24579552d875a39128bdd1eb0f963fec2fb84911c9141b62488ffa9d833954724529d9be64a72a8fce1b1b9a392268dcd1b2a3d49568df91c09cd3302c13c8c0ca557179c95551858d3a39228cbc88f0d5e1d5487e55079de6413a8bfd17f1fa94e8e17f92d09f9f3f3c9d1545fa8be541c8cb54e7a8be3f3ca7391851cd24954760906d22f630828b2d50722c93ac6a2f95071d614a1e7e794e7250d4b5ea738fcf25ad4c5ea839316a383517c8e05075a9ce3f3c8c29074a2df3f3ca73916ea333517c8cc4feba8be3faa8dfcfcf29ce46fa8b9cfcf29ce45ca8b6cfcf29ce45b28bcd45f29ce3f3c8c29178a62b3f3c98a51719f9e539c8b853139f9e539c98953119f9e539c9884ed39f9e3b4a767cfcf1d9d383ea738e0ea2d3539c7e791689da3539c76852bba9ce4aec5638adaa2eb517ca738fcf230a45d2730d5071cc13f56a838fd4aa57517c5ed5529a9ce2b12a93d4e715855496a2f8bdcaa471d2c91655218c021f2aa8fc041220154763778d38a12f123c3ea94daa48715ac9214e95a9ce517c7e78e952382542484b551b9ef62b72a8cc88d0bde37647228e731b7247da6eccdd91bc61e7aa8bc8911f9604ec779551595fa2b247715513905e2232a88d4e71f9e2a04988550f82ee226a8b5d16b1dcd502e44888312815543681282b70bde1e9a83fc28b20fd542e2f794e4aa132e949db8ba6aa0f331c4298cc8a0132bac84a5349a692222a8aecf1311fe3c1a964c17f02f6391a75ac137230d539e55c81391575472e5dd91cb177941ae835888e9e67224479991409def3de485551dba3b622226efc063215541ae7118e1d20d636e48384d3ba6c631caa7dc6290c563912835d06b1c3a53ec4488d3b1bb2377c77b929b0ffe422c44581f929c141ae6c68d8923d638749a285f31c8a41ac72594fb1122539c9a285f71116387469d813105d60a6c75a506ba9f2221275ac89106a2)))) (q (q (q (ReplayFast.packedGroup 6 0x431442e886123e25b4c87e86730cde517ab69c67f0cf2517aa19d1e70856168c35d8e732d9e53ec900839b28663b12b66d1e708561d0435791970c565b32b68c10b05b546d68da91b6ad9f1d04739839b284e44bc8f586d326715b368fc95591c895aee1d0914f1b5e4bd28f8d2031a3a0fbc9e651ddad965b1c44191dd29724052b65d6c7111e1dd490d88890fda5afcb65921b2d8e1dd444487ed2d7e0ac46a9804d0606223c9b4873d2d6a0a34a5c96691c8647c4725810f220247e49e5916726b63914ad28fa12d764392b65c8830b461d2c1d390e51fee10acb5e94271b6211dc74d8e48ad8f486cb63922303f248ac9cd888ead933f9481656c7ad4a486c44796c7201a07e4b5688890fda5aac8fc96b2ad8f220c44796a51f9601341818333066e0a34a5c96c523ba5b1c6a7826704be390c9ab81070372443c17156c7851a0134181823b041a0b82b62c3032d46486c444873d2d36353cb61d0d90476188434b911cad8310c4217963cad7f11f43ea87a2a45740340fc922aad7b22247c7922aad77404c7c14d3780c634dab34ce932cd24362b5cc7ed2d655ade19b889aad6b22243f691f92d67222449986bb1ce63e3c73a56b1825e0cf47a356afa8425a1283fc33720fd5ab609d813d21855aae444873d24364eb48c3902529ca47dcb26847d29393a2674986011d115aa623e879cad4f1cf47c790fca93f0bb4a4f4e8b9dca56c47459526ad4b223c35c9602ad1f0d44044968e9ab7404ca384d579aae356c11d56a38fe20b82b50c54123b24d52b48c16d2d215a7e146956cad3b39e416b569b86064bccb4a82d6ad33011cb4bc2431f055a560838e42ad273c34936569181de3ebab47c10b037e5092b46c867111d5a2e868893f219d5a26448876f20655a1e57d8ee8a59315eca3e92c8a8bf1f2c48a87c69bdf1f546f7903aad0b2ecc8c88feb17322ebc758968528be2eec5de8e570d523dc2b42cbb323223fac5cc945f175e447ca488eb0ad07361c23f9628a1c353a48704eeb97fe2e6c7755681a04a40c2b3fc773092e1f22b3ec3a3225953c64418a0329e159ee7fe8c5d18da3ac4aee8bf727da428460b5679a7da468ab3bcbc92a4959d68dd90a3262559c698991732ce159ce8498b90ace3428c8dd501d9a3a4072870cee52b6150de1a8943711214fe69fc90e0acdf17bc32a56678ede599a778cef1111559b614d93f0acd7221c24c92672cbb156cb2e8562acd32224310865f2239599e424888709323e4c97492672cbb371cb2e56659b0a3dc2b0fd61f182d598e4458ba7214a570ab30c1c51f8952fe4488531297d597e21491d8acbb1f2494d92351c91596e934943eab1b2e64ac64eeb975e5622869d1d921a5394e9bb8e532a5d39867308eeaaa9f3bccaa754739e3a51cab2cc88f0e8255548cb4ef19e363bc2b2bd63923d559560a68af0aca72f8ca9455cdab9a28a2b28d0a322d5593e774918ca8bb0ecca2e564da4da492c802564b95ba2804a7491771c1e3b8c441916b20c645ba75ecc131d79418e8319060ac93508c5d95611982e5084b088c02ab97572ca374ef187623bc29b5c2b1202a3bcc9b55647a02a541ab17d62f110d591610582092119590e7269014ac833f4444e87e30f45497e903925eac7f24242b2563da3e647c47225603905e580a8dad1b50ec558ee443849924ce44ecb0b8e48a2bb220caf4915cac730fbc38186e8ac6f509c7245635a0264392afccba711162e6cafc8baf171e4294ad35343867a4d0ab19ce4523e611e43cf5631a04a20bc9d65479911e51fca3c562fa40e39141d9962d8b6e3a02b15c5e7265d4f4604b93d0ac5314ac921854eac4f3f2c429849929294336812882f21993b6624c929aaa43211ca904e7d9cfa3b62b12c4992bfd5506aa095c6ac4717e4a4a5621a972477480a561fac1e300a863d3db218d573e9ed95ceac3b0fa47da535590c620bc9aa561b8672545c77a56198e965564870839d1c89585e287851111394d96a109364ac2b0b1c1609140ac273b3c8bb56119766583e5e49528aacf0cc4ab35601ac02223ab06cb8f2bf1582ea5c9506ac130fa49d85607a3e61ea2b02d1c52885580e3b79472ac031d54a4955ff90a21804a4a50f9808a43e2adfcac915a23b7cadf55fd906e20e47ac55fb980a305aafcd0772b4e54ac8498ba723794c4e564916d2376546c9894ebf9d7e05cc96851999b163614a3b555988465562a87caf115e64194a874ed598f61f5c63e5533954a54cc55354458c4a360ca2254759b06150ca3a53bf9afa36049df537f9a0a340c9bf518da31a3b52748ce911da9463e8c6918e9dc33a448c74e619cc23b8273ece611cf95496a929198abef54945f85529aa4a2fba8d3d1a72a513ba658a8ee8aa4f2ac4a935503aa06222a887c2ed221d3e369358f8ca8f31b0ca3c548d9d465232701ce0d1c0553ce21494f2a85750ac448553baa7622329f2d3e51121552e35a954aaa6f1dc4a9b5575aaea2212abbd5771119474e35891d2aad355a44485555812e5552a86c7ef2a1948be6c7922ea937526c445529f9a0a4a7aa23c805288d50b6a168890aa47548c44654dd82725372a6bc62729ad52e604294b8a3f314f43b9849723f13ace7ce8eb29d733a4c75c5571aae22232a27cd9d289d3dbe3e187dd1edd57d61d98e80aadf3b2cab7889aabe7) (ReplayFast.packedGroup 6 0x370613182611b8148d635c9152aaa70b9c1209088a93f0d1ca4f53b188ee1dcc3cf569b9a0e342cb4d4fa19f1e445282bc23d0486415aa22c28d11125114441874b0fda17bc1d38fa121ca4d2435486a30b463fdc97993b11112220c3a585a3074e3fdc3f685ef111e39d47b191f307de1b4ca9c53b1911e4ec47b184bb08ee1dcc1f7955309c55a6e158969aa88b4bcca2296889a575a54695544586a251126fbcdf72c7e48d2a22d2f3111e511444487ed111e1cf42f78e75060601346ab8775055e0ac49b496b52d7e0a34a5c949d2cd24054b4a862122023e0c8b390e5202647e47f096c12b4a58f2a22d2230eea50b26abc04d1112223c39e85ef06060a34a5c8d5703ce5a6aa0ec8910bde4134a0e93410ede1ebca228f96ac4311dc7c7541ba50252a472456df88fa1f5481d52f3911e218c44892f305625b7c80681f921864f64a5c8882adbf5a3418196df021639aab6fd2f3111e218c44882af2dbe1c74a0d804d2c42220c2d18def1c9a3fdc80a969522ce4e026f7d2f30eea223c431889105360a946f796df2836285c42e962110c2220c38e890d0b4647c481d84812d9a2fdca749183234e0c0cb468a811d162b5c5648ad115d6425414692bb231642948fc8c89183e3e3ca7d8b91174e5a64a769349231e3a4c12291952c56594c7ea85952d7558ae44191f12076280496b8a29144e418422e845f0bda46cc89a88370db2227469e912f1c1e133cb1556cd911e218c44892f329d2460c8d383032d1a2a047458ad715922b44575909510ba588443088830e3a2434152829b0b4647c4500828d009a4aec8c590a50e4a1ca48fc8775191232d460f88512d9a55645d3969929da4d24a8a8f8f1d264d1c122952f17222a548c79177232a577c6c494a920c2383c8b695bf22d63ba4a118b991766417ca928be32cf5577e4288f092bbe575ab15ce5f22ee1fe454a565398ba32d4adf8ee928422ecc5e4952523364f5caee93ed182e594c6014def9b0e362c6c7847d0faa12446f7955322195366a6c95d6a837223c38e872910c62244979829b23f20ac41578775121a0c0c44485ef1fc218847c796bf1c9a569480a9695009a3e0c80990e522ce0e9c880901711055b7e447886311224bcc14d82a523f21dd4486886110ba5a3418196df05221c8c38d804d293a588444185a323e25b4c81d94ed269211f4749941b1c9a096409e962b277a220c2d1888f24023914b5d91370736249ca139538a26f168c21596bb0e823fc488a913710c239141cd8ec5229e4bd42768e27236a3acaa0dc891055e4054b4a82db04264e02b15c8830b462244b1582692402506cb5d9534a93b0ac415793d927f2220c8b394b926d24054b4a9100adbf223cb6f8ff10e7a218c44892f311121d04b108882adbf223c431889125e60a6c8fc8775121a39cc725901529725b3e35d86b7240239cc49988830b465aec1cd96cf0da244bab5ac8890bde5ad275fc5ef1ce9415e82b8ebeaa0f0fc4b1452f3911e218c448968d2d4a4bcc8c3968d0606541c447886311225a3439e85ef0fda5b7c80681f92d5a58c48fc96b32b0e40148fb847d29395b7eb4683032449541e44481f924494bce09e96ad02764bcca834e7f83c2436aac3d6b32c9957e6ad395f92b0e39fca9791baadbb1abc41b87012a1543060e390c0adb74a3c28156d98ee258aab6bc21d043e4232b6ac20f042642329cdc88f201a07e49cd8ff0a3bb1424875524b911217bc41793f924960e7c8ec9396a647520c89c5233a46622229dac883111253041d3937507de3ef481692a128a55b2638096c8a7b322243a593d911113f66a4b82e0ac6b3e84b1a8fd89f6f20eca2c5539a3d61e94a9c8fb69e6b224429c88631e6951663f69458a45b224429c88352d1534de7bc8d371c8d58d64448fbd2c69408e721902322bd5b463a583a71f41434e448882f21a55a96b5296d12d113d7e3f684770ef23d7ab68d6a51122218c447540f91221504a075433824a391ab64c6fd1e120e94b6456ab85223ec29c1c8910d664e0a73ac8890c4e39d2a2ad455294559ee5e49529174e3174b318baf17d630148d093d72cf55b1644183f31ec55b1e7c7924aad4b5a94b63829b2d8a5ab41a89186ad8b5b1c195829b2d4a0c0cb6288db03b60d449d682e3021e567ab62d6c52d8e5a94444874b06a20a34195829b009a4eb409e96ab111d5b16b478882ad2b043cb4a4d579112436411d86210d2e498ab55d21b06060b84b4d94971a9e5b0a931d26311114c962cf9324a0af05f40bc8e46ad8f5a94b63902704b2223c82b900d03f20814b568889202a1fb41a896aaa0af0d44b63888f2436415c6ab88832d8a1dd4152943320ae0c0c0268f83041a5b42b62d6c704b23544b4d4d5784b23544b10969aa0af223c026921b060622243f6873d20ae0c0c90d804d2d8e223c44487ed051a1cf4b6182631aae09648138d512d8a1dd41588313061a40549169369021e44049da80a3013e4c8a915d01505c5559e1529566ad8f0d44b63556f95023a2a81fc04d207e0924ab7505791063d8c82b9059074e0fbc1f48f8321ca47ccb5f9012ad875b0c44456cb991241cab63d21b2d8e0ac4b6581f92186223c444873d245652e444156cbad8e0a943ba921b111e5b2c8ee962128665b2c181804d1f060834b68543388561d042d191f92866)) (q (ReplayFast.packedGroup 6 0x15049aa561bac362242ab7d56f11094b2e447886325954cbe3b8932e9bef37ac6fb4e7f9cfe222a809d0131115554e0fc9552aacf559c448515f853e457aa2ec4c128b94f4621593d09ccb1ff473251999b1a4662a85d50b11193df67be88909ecb40347b2563fac7e158aa0ec25728395b76b6e888ca0f316b483c52c98afe4b22aacc6b52ab13a2e7458884a823504444857159a2234349454d139a2e344c9455713867e09b2b88d1eb1c9217e49a24d6187c23582697c4731a5d433690d888d1f6a04dc866560dac1a2222b87c2eb2601403e90d900f11195c362d196e8aa8b1e94aa287c8ae171fe472f54ff85d653fab45d68b11215c2644185a32aa15c1e23e8e66ae0b20dc41c889cae07131c264912ea3e347c44415701927a4352b7fc5a924055bf698182d6adf75a2c44856f9a01a44da6dcc29d27e14db6806936d23c9532e0ec94ca9bc7378c6dc56f7841a436aaf0d33b0b46066a6eecddd2bc15bd63208f1b0c76509ab79c47d25c55bc694790eaa1db541487650dd91fe4372b77c7ed1109452e4458309009a452ca3456edaade2212b75c8850b4612d47aa56e9910a12d4a1e5185a30a222ab73d36923ce222a976c89110c6503e361940f127a4bb2867c82f219d5aaeb55888eadcb3a0c9ed9250adc7041c1589082adc30bac14d91e49d6706fc7595401a802390a759c10b01123f12b55c8632d553d96749866f21b14e5e9cb8f650f4d3c9e23b8f26a36b342c6828ef3067a09aa89bd49705b14ef673c82d8ab432a4c4438885150242f4ad04fe5910a0e8487590e30b5a3f92997c5e5265d59ee84594e0a0c759c483191baa0bf224429888491e3d594e1488f4cac571ffca4a5699910600f406a9104aba7574cadf5095a96a560a925c88d11121cf441787ed2a1655dc92556cd982a4c3a6f7d427251d58f67768f4c9a574da44454f57aaa23da2b4fce471dda078ca384daf850e226aa14c48128515aae44786b921894c6e361931ca77f16e479154fd9d9253f2b5fd08b05f60c0c3e08495110d497e24a925ea07f3f446b2c7eb27895ac635c96b1112143064438303009a43028a5c8e121e1411644486212089477e448833923be452aa0ec2af209d54de5688aeb24f158963ff9624a5234da4442545986a2505269ac1ed1a6952d6a749183153a56c456991692ba63cd2b03c6b9111d433e44888630d72433a919c863111d5806b00888eac171d2cb1c51d3a57e474ab28d16d2ca15a9677490c92749496e3ba829b21ad51ce441874b1fed500e2d894030ac5408e85d9022a80715d48eb4d618802432aa44c88b21e223947a55323910a3e9c25a932329065222991c885096a3e9c9915433a01a1884926888aa3f7223435d91faa21722348ab910b110647a43a0900aa5172a945538885217a221c9459432a977224442394baa987223ca6192bca5b3069c09492d8a78b1cfc9e24f35a9d2460c54e95b122ee383cadf8ac922da45bca8d916aa5e74c0c8645635874a4bd29b4d36903f2223c444963525e61dd479a829b1f6d4bceb1a888f25e635849b4888f03f22224b1a873d201a4bcca019115085e10c4a39936903f222249799635111e1cf48069403222a5b1492d85e3086210bc10182052d4a567cb05923301da461c19582d1057e20ec3eb84810fda581a6b0c8910d7248b2a39c83528e5500e9b4888f0d761adc90086b90d7a07e444492f32c6a5b142cf8203040a0c0c295925b0216165c1a88e83280607148a090251ac20224a5a907f28b2035c06c929105bd496e146888f009a025c9ad925b1c9e54dab1ad36903f24bccb1a888f213622242f787ed23f25aca819c8890fda4fe2b1ad2f32c6a1dd48199369111e10ac441820529724052b1ac88f2c0658d2919d369111e10c40fc888925e648cca0e553780d6430ab1ad369111e013421588830862025c0fc88890e7a080c102900d2d4a0c0c448959f2c6a4e6c14892330656461cb0582d106960d1c72780ed26b65b042f382bf1f5e54dc74992631aca40fc8785233a6d25a94102888f086210ac441963527360a44101959f009a10bc0fc88890e7a403418191f30bde1fb491996bf24c61994b058e4f020e4d6cb6093bf1d2639248788e5526364a4a9abc0d31dfa511694981e321e158d67398e4f2c154da69b492f32c6a1dd48195635a5e64da44489635009a223c35c944506064d5c44187412d5636bc44482eb26014d5e9ab81bf009a5a7a6d7c88f11061d042d18f631b820e9c9ba83ef1b5d4d5ea22830326ae22241759300a6af4da4448854125e658d40df804d111e1ae418192cb259a0a3431090d920663e543bf8e4d2c124d5c0388f5700d2079c6954daf9b5e4c02809c28d1d3958d64478431085e4da444886b925e615047ca4dafa92e0bac7de902d1b5e39242f49634a2cf0fa4a6056b1a04e1ae4b584dc1911e12f425d8e732c114a4e1269292acd34c648e15369a88a0a6c9b456018d5e5802b04c88f110658247b156cf9b5654e29b4c351244553e62f694f8ad13379ca4a5445a88a4bccb44544586a2511273fc23d1cfd511697994452d1e220c026828d26d247e4447960324461dd415782b12d9e43149a48241047e59a49ed8dc1297959a6181813727ca042c0df95cf20fe4faab01c6b92c0552767f5919aa6d310ac44750798fd641e26abc3e92799) (ReplayFast.packedGroup 6 0x42a620187030df535c686182d69d834a04760928a9ae735cc6b890a920fd3d160d68e629a3f4ce4442556d837a55b2790d49721160b7a6cad4971ec151fe9c8932e9f23221c7c8840310a2126493b92671c9247ac2fc87cca26751d472250b9851e42e26ccc2f50602226aa34c88b051a07b4a34572d91121cf49fc532da6d222126cec6c30eaa18ac6ce90fd0ede4cb443188650c5618043aa972d1b3244cc315947f11123674996885f10b6218c432972d1b2a366408a8f210eaa07e43348d1f096e221268fc601110e485c0df804d1a3e3a32899d1330ffe221c952808911061d044464f218c021d5442386c30d1a3c8484587ff2106221c0df804d110a3a3479292a509360b1404493e71ff6220c3ea87d11a3a486439d8f450b5244847838ead1c915bceb798e48ae5b47446ce947f111218ac30087550d865cb444383b30ffe3b14899868d2a0a07e46d6824521da47f487f9497243622141cd8883034e42348f4951329be5c649cb572da65a5cb404488830e822232b96c86310ca4a92996cd9d1af635e499650ed911244cc3468ec5048a43b2718c2c51d1936762148d971b3a38c4b968351119a1c7c44188470d8642bca01876f21a95cb6718871f0d865cb409c8ded110e511c71c931cae5b025c21484311b2e36744419251241607140d3819aa823211ca08891d21a942be0e281bf2415511e718871f288e42ba718c62b1eb6217c42d8865215f10c46ce8d97012e18ac3008755108e1b0c857868d1bda221c90584990b6a44f471888851f3e4a3c710876f0f9937b62188097254942be3ff92a5110d51fe31587550d8651fc8578883011237b4b9687ff110e042c0df8e011d4a365ca018f211b261ffc44381bf009a5ca43fd87f70c021d5442386c30e8a1ce414694bd00e21bec2af8f391c6e37ea6c9cf5b10ca3f12752d47f2e5a1ffc44381bf0d86042c8578883011218ac75288651f89380636190af2e5a1ffca3f8887037e042c44180890c5638046ce8ea510ca3f12700d72d0cce18ac3618e011bda1b0c857972d0ffe51fc44381bf0eaa042c44180890c56211c6c994032e5e100c78d972b037e042c04488651f895cae88b863b2e563ca43b790d4ae5f1ffc44381bf02160224b9786c3108e1ffc44381bf0216500c3fd871f2e4e1ecc86a83511d655c9e31d8745037e500c30088470d865c9c2af8df923ad5cbe7ad88651f8938067f3863d1d895cb636187550c565cb470086c30eaa42bc441947f0c561804423885f10b62194b97810b110a221c1d9868d2416411c3499640ae5f0224b97808925495cbe44383b3241607147e2572da22e1cf4446572ba6763ef2a01c139034e500ab94c49b09324d82b93c089108e069c7a481390ac63ce420191d69bf31a4c3aa8f9f1bfa37e481656418b6a3c6c7cfc4031f3e1bea700c6c328fe42bc44180890c56367475288651c024a944434e01a16e2212697c08924a2221425b88869bdb1b0c857888328fe5ac2857c74708523f9a756cdcf1b861bea68fc49b0216489468f82c51d5959b625e91fea807025c2c8819ead2304a4b4856b1a5b223349834f419406027450056f583da0a3413b4e098e960e9c3f6966ea3df3c14b704eb591220a6c1a88eb4ad6b220cb5a83a711095ad6441888f0c4217bcb92874b0caa1fb44424f6f90a60ce424b8ffaae4b220cb55889106a25c944478f6f0c865ad44424f6f9106223c215874b0d221a54a2996ab112218848628ff110ba198432d8f6f23de0a948ae87c7122a1f2a8f7cf6f111e220c862885d0c421d2c7f8972523de223c31088830e963fc433190c5085638228f7d1ef0b4622128f7c88f23de190431b86930d221a54310888308561d2cb7a8ff7225a39147a0888f23de198c44194532d5622448c396b10272500ca8b966d110e42bc6f6925e9e833d0469784731c0220dcb204f6f911e1884441874b1fe2198c862842b2e4a382444190c50b123dba704c59524113dbe441874b0c823fdc8f954038cb6198424888530672500c7b756b1ad562244195888f2d620cf4704968d21895c9644791e728e7220c44283a728e55c8642983392929514e447842b10c21d6495e54738c42220c21588850b4651cc90088830e96509c7de902d1e36514c2f486549bff221490090e29a5f479c441842b0e9651cca138d2f1c89590644796411eb221848894f41911e479c441842b0fc61fa43a594731e82453ca1396f51c8a47ac239848b1a5e443441b86d31bfe3d647f8566dacda1884447566d910a17bc1a8810f1a063404441874b0b461fb481994730caa59b4b9096df1e360fbc7a0888ea8a7453ca139452a1bf1d2c41c87e90b4e437ab91c2fd054a0b7a697cf1b23d634bab90ce4b23e55c7e9b48884ae3b0aa416b50dd9112437488e56b786665adab8dd4e92b414b5e96b8884ae2707b4b8955ebabd622426e4cdd51b921572b8cc88d1b0a362c78486b322514d663ba829b062e0c3c41785ef111e1ae44428fb70fda1e7c9ac8ec7034e0572b8bcf9d037a0312a5ad1a715023b72b0cd619111153f6a7e888cad9f5b3c4425587ab0e2232b64d6c911094ed69da8884a6af4d5c4455651aca23cd292fcd7b24bd5aeeb5d8884a2df4c448b755c183465702988d311296942569889094abf357e444556a7ad4e223a778cd871de15a0e6c79682a6ab))) (q (q (ReplayFast.packedGroup 6 0x53c0b556b5ad6a3f6c43188892106422c17e8849277e1dbca4a945f092e1f446ee94bd1f624cdc83487490e761e3c3c48fff110a53348bd56b5911a222cb5a93ad11220ca4193908b06020bd4ae68de51c9e125c7798f72ad6b420cb5a8888a99b0e84a664ddd85fa422c4249495092e1dbca2f888f277e218c2a08f4f1bba18ac2d8921922253dceb9091409bcb0bf4845888f275a40944458de517c61d0462e8f7305fa3ff4636908b196a224456e8c1f111e2804a749183234e4aec644888b298a1aec73991412c4e53ecb908a952dda485c889911909222b5c1d78d910b122174430972523162ba47b88a17267a453ca138b9124f254445648e2b1c92463c9d28ee30d363ba49c693649ee752f486293f30b2a217443096f90c5653ec9a888852d760fa493795391c363ed47898e490f0e124487394950a3a21047b94ddd911e218c7a786cd0d9618ac90b91131bba1cecaf451a187d23e3a74cc6af111953d62fc8e2329ea3a62af4d5e90b2d4b1e5d39423176646449638feb2a52300c8d093d72352305c9f6936318e632048398f6b1cfa42c475d8c7f18de31849878c132d8a2ffa9f4c88f27d21d54445888d0112220c3a086af22aa5964446818d281e064cb185659aa6a59fe99696eb110d4fa6446888f0112220c3a086af22aa503c0c9818d012e4fa42ca85892d7658c4a9a54f3a736401a7f3c88f0e8e3f9a752cea5110938e67b09497111e420c16b888920b2403471c839d0bd616548568e491b4e53ca9d7c499275e5ca2ae4c76f2b9137de72492430806159ab1bc883110a5bac2d183a72c6d49de21f843d20153f5e84d9006a2ab22348aa888b111e1d547eb940f0326064404b96011112420c8458de501124fa444185950b1a55643a09277232e0bf4a7d84892bfd37964478593279e3a128aacfd7281e064c0c880970112024c8aa50f1808a43c2973c04d25cd455644788832e3222243a391551bca37dc44695592cfe220cb8c88890bde1abc7b094970b2a596480690c31c9e4cbcb0c567f9b822144b3f565985ae488c8459276acff40347c782d721160becb3f4de5911e16342db8dc1110e40349115155911e164c7f08dc0a5cf221c07b83091d193f5e7eb808911053f5ea078193032206347eb92e7204a45547eb8de52cb2379404b92331e42503c0c9819125c55966b2c8888a2ab1f548aa88892106422c9d6893d2a414556b00888ca46748cc8aa52e79fae503c0c98191012e4b9c6f28f21111e5964431888922aa4b8a973cfd7281e4a440c9819125ce51e444752e3a26e5c32790cde51fae503c0c98191110e0bf484188892cb3223c3aa8fda9bcb3f5ca078193032222444468de50326503c44688911fae0644b2c96f92e1937964439239201a5962973c7d51b16361c423876f25ce54846f28f2125c551e67eb947925221f54a07819303225474448847329f65964446551d9122547480696591119547644891370f4a1dcca7d9659111951e67eb8601281e064c0c880971c9a360444794790eaa1b14a8e9689267e52f47778de5292a4bec9fb888ca97b168c4425689891e58aa777c88f267e3f5c3aa951d0d8a3f5c3aa8e4d1122503c0c98191012e223430096591dde4fdcb7c859525f65a24873551d8d8a35e46bf8097111a1d0477793510b26547299fc8911fae1804443940f032606440c680971c9e4784763933f111e1d5444696591dde1d04357900d2df218aca7d85930b2a4d4497d8d3921ce1bbcb4457199ec2525c84183032e31364e84b88869faf222c7eb85a311095c66b8688869faf22340c9940f03223d84a4b932d2dd2221ab86d70d11093d8e28f8884a9b747aca6d547f9c8a3e3ca3f540f812a024c44790151122218ca0756099a7e3a32b45c2a727b552ee44885472975438e7ce908b09ea3a32b62cb992d8937068898937222938e644787471c7153061818e6aad8b598c5f54d23aa5e45aa6aacd551a46390aaf5c85326954a46948829d053e4f6a948c193031a223c9488863230d4a4604b818d03264a448068089111a220c447874126e6445481395ea9e871d2c7a152db910a48043f6848125b54ae617592b89f7f0bac18182e2a8233c74a085291911a064c0c8818d012e060c04488832522223c7df8889226e22142d196c529820e9c8f4832b02ba3b1c6e0859521c53efe0c8819327dd370644188850b4637043f68ea5874e438a948c88f110a224404488832d56222c94880970322064c0448ea4a5234a444434ea5896a224444187410d72218c75296ab1116168c7ef82d9226e3efc948968b05d6422c444960926ea3d8c1d3877f092a372c36d8fbd21ca3f5cb8c4ea5a6be4fbc444569d83f2529444383032d393806300884d0ff61f2aa2ec7ed0f394afe72292bf28b94c7673c82d6a1ef490487b4dff890237fa924c1f924913cfe1758f3e9c733e3c8895447a4da40143888e48a7bb4f747218ef32af7076cabd4f1586723c526f6c88f1ce6568aa01cd151a2e222c0fc8eed03c60beca384fe386723f8a9cbc5631b8e156ab8cc8871c924a3c6d3913ca1ff1ae444756d1ada222228fec39f2065502e448876f281551563f89454a54722141d392a2a1db4094195888d0d725beab36cd791f1e59b26d6c8870a123ab61d6913cae171a9c28b970a9e0f430c911559988f65662993d3271115) (ReplayFast.packedGroup 6 0x382e3ef87e111394feeae89316a8db1234a3655c391162e9484995c29fc72e4410a8b8e9a5b223c9e9c86326e5374604a8093281936566ca88911ba20abc15893da9ba302244478edb2306469c95d8dd11116064c9e9900d24462a4cb768ad7231606446968fe328a24fec705818d27d236549d68f61292e2e9c6448c1f25223ff46369025196a2fdc62e88831402285c04a8fc111160a347fe93ad204a32d44488e932e323ac4b75833d22a601bc44687411ea6558c9ae91229f8322245c78627125e3f04b42888d110617bc1f793ad204a5464936903922a637548335685911a17bc5f1971b15a640248c79633159256fc77494212d0a4a6c1f486bb23994a6e31393ad204a3e3c8f98e4f092a4ec494d9161150654ccb255633a3f658ca9e9c193032237444478edb1fc631b40c693e91b2a34b49fd92910312025c0c18089110628049e984990b6e222c7b09497183e223c7fe93ad204a32d44488e9317ee317475888891f821d1c9f991131c1a164c2ad93971b7a4494205906f1d72384470990dc9d63222c1468a170b6e2b747b08d67174e32248c191a725765a740fc9083214a0b9cab794ed28a2221454082ff15ae2a4cad08e81217a462c57493a51f3a49e477494892a2a463410a8243232a2e44a108bb3179254947588baf1732348c19395cd22e54df672787730a7a3c1cb354dd1a7f617f40c98d2d0322062404b81831ba20224441937d11094f4e447915327a64fca9bed37d2e1a47e4722570d911e35fc44687411ce64fcab6dc4b52db53746447819303225be43158dd1110a4fec2fb85fd1b2a34b40c9818d012e5bacb868e49011237126e8c089110537162d1888d0e820fbc9e694271b8a37446e9927722a61aeca554fe3831a064c6ca93ad204a224469681910312060c0448fe31106095c446888f204e1d049df93f311165be4aae4fa3910a3924947970d1d4239aa6cacd950112220a6cac097111e218ca33888ca80f47e44424d2d9a5a223cb01888c9d8352a4760550da9a6569a696cd2d0112220a7e0c7af0f6e3f043d34d2d911e34b4a868c6d11222a54a5a888727f63a4c9f49291032606440c68189012e060c76d96ed15ae022404a8093183e4054a1594071df6214c199833715ba2ba493c8d95125217f47d194bd0e822232a5ec183012e06240c8819327f654346968089112202540499015031a50ac4298efb1b2a342ca5e8e4f24de393c2fe85930b2a16342c487291c72391476289290bee0ebc6c8912d284e45ec72487bb0ac63ddc6f991389d8b3b141cd8884a4df444c71c94faa97b4fcca5e8dd7279e16542c6926e9f473e8c9048891202a3bec65a8f05280222345f1913728e652d495d8ad723162e448c7932d174a486c7828add204a28047fe8c5d1912420c16c82f5110a2a046b3820d28aa57345dd848108fa46545648feb142e54449d28ee928422ecc95490551a2645ba904c8892412514c95e87731ede125c29e858d0b122174a9e8d1d272e59f497f4fa38e822232904c8890c424af43a393f30b2a162471c8e45073a4824a13865d075e3e8c88d878322f538e635d888c9b2b221c749888b29da0c0c026828d275e222486c8f651b2a1d1c861911327e6393c2c985950b1a162470693970ab636f47228e39073a3ef2696c891110e064c0c88189012e060c69688e904ae223c44694c50e82375c9f985930b2a16342c491e10312060c44794c50322064c446874127e64034696888727f63a4c181866f2c12488a8f0c88b24de01bc4488193032206340c4809527b6405407a93ad23c2053c0b5526fa7f617dc44687412522064c0c8818d012e022404a93db202a393cb1896f929f62214b5d83e924de3ed472495390f0e12443db90e71be6158aa86c88727f6064c0c8818d0f621ef444882fd054a4eb4446908305be54344444d21a81a348479d4d558e7e1cdc7d350df90ba437a828c84920a138c61608e30ac13221c445828d009a582486c53fb812e0224441809527f6024c80a8891111e218ca33888cac1358246aa5467911e1ae469956b58eea126c16287c4a8bf47aca2f534f9fc622429fdc18d03264fec9d6902511224d3c44596b5110e06443ff8ddd04ae223c44694c528ce5be4aae5467911e064c0c8818903064fcc3a09466aabb2234447809701124f6c4418e4f2dd643143a0970d29f6164c1f4955ca7f75ad444280891106221c04b888f10c64fea9a7c88f269e2224a7988630322064c9cd82d70ede025c8408627217e3d3c42496bea10322248408863012e444a840c7470112220a9cdc097201a223c43191130e8e022444154f3911a223c4429291269e22242f7818d03264eb481281911ec2525c39e8e7529e64ec473954f3ad6a221c44284b5032606440c688910312025c0c194f3273651448404ddd9122450424c9720a77f22447f1902729e54d3e0c981912d6a06340c480970306420cb4e908b05f62214840c8870b6e3a048fc849922763eb4a4a850b10a62124420884f22824eb44469027204a223c8408f0d10ba164c9f98fa71b36456494795a5269e49b2b5ad6b5111a4da444256b5ad6a02244414fdb911e450444686bd29255ad6044888f11164fa45fb9291032606440c68189012e060c04a96b5012a222c0c98191031a06240378fdb2d5622327edc891275a458419e80f523c2)) (q (ReplayFast.packedGroup 6 0x4cb4a7491829e833d045838f2b15ae3a44adb92d91c7d52ae447883106a2417a708ce111d214efe44293bf234e53a48c153bfa5764efca55918f26fa2b24a558ee1160e463c6e2968f1122581c44781a72d1e2244970852b2df620c4448537d95ba4df493c53bf95aa462c8c79537142e3b3cb76555d9d9e460a9bed4e92dd9581eb03888c9b8b3714447888726fa218c56b93fd2ab937164488a171b8a3b3c56b95a1277d52f656b93beaabb4a1c9dfcad3201152ae9be8f2a9b8b5a3c9968a811db94df6a7496ec9c7f2b748518fc0a46b0774844515da7fa280a795d2bb15ae462a93ccad715d249e2828c8910eea4142b86c0892e1a06f4795570d95ba4aec8c4918b21462b2456a51318d72223aad6c3332b5959d68b69674a3b73a1c8ed9130a463221c3ff93e2a1bb520444256afa5ea36847804ff5892a3fd2892d1251115520644387ff290242d47245401a43650027d7d3c92ba242648304d499a923eba86fd0df111954ce215888ea3674a3ca46571b8e7a223a86fd603111d51068e29440a6bb221c3ff962e9ef3345468681a71ef2018c09490aaa15f0ecca8090af110602249ae5205a01a43f28f2d1e505c2481484592669fdb02247f655239b1236142db84992db5359e2c8935ea98b022495253b791060e9ca135663acc64edcad34e19812e10ac0ca52e190c621949704fdd9fba1f3287bce4508ea43dab7ec3512df943fe448853121fe4bdab16c4992c5557761a882a5064946f61a892f2aa57569ca959509237940668dd9715ae2a52a498b52ef8226401a910c10b244145ae9b48886a5cf221c0df92e71f893d068d394e923053efe0fc810b1f7d4b1e42593299f164352a8ad48112224f8aadfce7d06aa3982a69ca29144e4f249d594d2aadf302c3878c0cacbf1094b2f5361910e01349b0571985825c627d1cba7111646448ca956b28415c6616190d8a5231f3c764562981aa01140685157a4d2455ab3fc88b03ce59fa95ac27322a201c4429855aacff080c86c532d910e2a4c85e91129c2354dcadb5637a4f22ba48648adc9a6734cc4474d23a86e43126f7cdef2059373670d8dcd251d37463f88ea69db70d4c6eb4f47a06223cc7a350598e8e34a27ebc88f1fae580c4464fd79fae064c82c969d111e3b6c8c191a72576374469185b7093258dc44685ed20b206340c98fd7275a409470881910b420fcc7b09083265a59fc95a908b110a44ec26796289ba32b2456a918b1a4616dc6e884992c6e4a4444685ef172217b45f1921b20b2224460f8e111fae3ff46368c5d1b2a0a449f48bf70322060c0c98c8921065c640fc932d283a59fc8459061110a56847d1956f1526285c7b68f7126ee42f4adf8e552a6e3e743408ee9231e545499492c714023d048b5809b202e4bbc7718e4720322b72b1bc88d2c6e2e4482c90a5031a064c9f48fd7275a409465a888f1db6460c8d392bb183e348c7088dd1252231745fb81911b2a32247b090832e32525cb4e932d2cfe422c44295a12ade515c7b8848115a656fc56b90091dd2462c8c7942117c646447f5919b27ae57749f68c17180654a45e48bb3174e1a04b165637a0b206340c98fd7275a40944478d231c224a440c880971ec2420cb8c9497211622149d88089111a22141d385a30e8e4eb481296371fee3e3c7048e191c2653146ee5059911222342f78e111fae064c0c88dd1111e348c94888891ec2525c82c80891402285c0c693e9275a359c6448747171e409465a88911db6460c8d392bb183e3ff46368c5d17ee36545f1952315920c9c56a918b21be403433894eb0e42189416b8ba7152649b48fb951905fe0bcc1f495cd2dda47cc72292072e3654dc8d984951fe656fc8c7953315063ba4b2896aea1bf22244478e112522437c7eb8193032237446918f61292e416404980890e8e06349d690251b2a025c86e92312e1a38946f887a72c9a457491a86bb0d6e39cc2dd8e411c7e481c9be570da3e61dcc4448747031a064c9d690251ce60fa47da4d23910e22349b48884ac67409441893acaa47222444695232c6217bc35b90592c6538460448882a65353a48c191a725765bb456b918b2a6e3ba48c68c8911122e449638a812ca150e6b8d8ee2a76b3c9c7224fd79fae224415782b127b53f5e4479603111937466e88fd70b1216540448d950322064c04b888f0e4a0bec7b09497110622343a0908327693ae66858d0511220aac77a506f83f239fa973c88725ce4f6a7ebcdd11fae02244418191032641bc75c81f9111250e49944eb985f60b5a837c2fb1ba206440c9900d05ad3f5e44882a511220ce40c8818d0326025c8a0888d111e4ecc7eb52619fb24984a2b4d2b8a0a123c6c78d8b2db63c043ff8d2aa50f285c44192af250d37de442839b25e9526e44586010ffe526a8c9c32b0532450a8c8d191232654245d9562390a2588c6fb5125809a0c0c86c51b5851a01bc0f391b4a2ef53a48bb4e0d8b420fcc41d9682aaf3222478d9579252d4e469c88fe6ab734f24ae895b920c1444e54e95b0a92739cca494d5791061d042128d56a24f07f489353f38eea0a949a2564ba1164c72909c5b724254a6e8f49010aa9b55344414dd58eea1dbc77d507d8ee241f281cc1390a820672b42c50d11094d760d3819aa00b22343579004a57307e495c4eb18e82465a7e0cae915fd) (ReplayFast.packedGroup 6 0x22126f6d1772b2542de85b8ded111949dead188890c421dbc448833924ee1dc43b9935b12761dd49a791431fb64f1c812871b22b61dbc93b88910672464a8adc8852d53222444685ef0fda5aa4ac355a38ede5a5493b877127761efc3dc87b50eea568c75c934f2106456c9d9888d09865ae48f9962f0b6e36fab5cc3b30b6e3db2ad1c76f06a22242862ce7321895a5693b93bb0ede22443ba88872d2a1884444835122b55a5693b88870ede22449dd87752d2a0d448ad5695a4ee221c3b788912d2a1dbc3b88773112222241a9888d2b465ae444256959d724d3c12c96951de1456e4488eb9269e420c12c96949de322343b992770ee24d6c9dd876f11221efc3ba83391de222148ad87750ede4eec84183511121456e44496b90bde1cf43f692631cea1a4c8f993cb22b63c6cad1847d29a20d4cafe919328ad3bc644883391de2420c7ed88889de30d4c7424dff873e37fa754c04d1d5158562f7873d22395ae644485ef2d7149de3b7813711214eee3b7889106a20bec44582fd110e0b1c3b787bd0f6a1dd49dd888924ee58548a1888d204a17bc813888f0c421cf4778926d2dde4a5c8c9945708fa2212b77d6ef111149de3b7813711214eee9dd876f026e22429ddc2fd05f6222c443876f0f7e1ee43da9615111a409c9dd94a5111e3ae42db8f6d076647cc29f8dbe9bc715ec88653bb911e4eec44282fd15023b74996876f112258543ba82c7111a409c8a182fb174a222c549888705960be41788c89196a1efc3dc877112763ae412c8c1f260644dc9f7942f2ace0544a63911111064f6ca8081951f0a47cc0e28de30ab54eee16582c70ede22443ba82d503fa07fc741961522863bcc88893bb0ede1ee43df889105fa221c0fe81ff1d060bec445888f2c2a22349d987730ee216dc44781fd26ba14fc6df53bb82a250ba6dfce4d1a72156c97988829a73109469c4de38eea2234b188c5d17c64aec76e92b5231642f458395191bc636fc5c88ee1285e4cec0a693eb034e055caa68af1277639a44418d57159246543a083a122ee49dc56895371fd6386c7da95db1ba656dc3c394d51c924a3cb248b99221a583c5d7919d2b4e4f5c5f58c05182e4fb49b1916518c24c3c60991c52aca46ec2a9925f95ba564aa35c47d28d553463ea851b29a142b644483a70e8e42b28e9d1d31c89477eacf8d269d9f3b3cad8952728c2584a6a8d55d153a549c9968a832c2543864428a81217a4382708ced11c21403e682921b201e35447da902523bd54a65e59528abef2f2cafb5525979654928c8cbc92bed508ea119190aca3508c5da5421a84246429eed42117693ba657e8ee8ab072bf4ac154b5a96a2b526b9d4b515ad4aeea5a92baa34f469c56a52b5a34e2b5a76fd1a725754b5e96b8ede9dc74b5c7714ee5a5ae2b4aa74d4e91dc9460ea7491829d9f3b3c77250cda92e422c1704d539aa2354c86654f7a9ee4ad2963d2c711215046a088890a1ef471c87b5493a926223a6b6cd6d1ae558be29f853d2c5d511ea23888c9e7b3cf49ee5311a62259426c1cd8324bd5aeeb5d8882a7fb218c9fe568dad1a348aa8ad515110d3ac6758888ea327464c44850cfa19e22427a1cf43111155ee0fb957aa173070c85c4d279a4e2242b36cd7b2cd957e6afc92849de336147784f4791220cf40a282591e8d484e7a388909b8337044475553aaa62222b6cc6b12db15bb6b7692130b12285c5408edd234e22149968f2b277e2e4476795a1297a2b4cb2795d3250e280c8b45287a546221ab76d2792d1e2242909d21324f25a3c4485213a426280ca749183234e5bb47959287297a2b4cb2795d322d32a4c4438885150242f450b92af22d1484e44292791122223c21585a10a56484cb478886a65f1894360932ea4f349e4828888726de1dd4418935920be223a9acc35105620abc18b9017034e4532828d36f277e2e44828935911194146447936f10c641429b7d3bf17224dbc44287ed295a18c43b79428a95b49e4a5a93bf110e52b4a7496ed1e562e44a88888f10c610ac3a390591a324b6aa88ca032a2252f48c6810b111e218cb5283512c0e502a6ffc8850b3e37faa56d4ad29d25bb2a56d279110e2c1c418888f296a3cac56b8e912b6e38fc09494ad2e1b1dbc82f536fa4f2221c9b788cb21be5c32a88ca95142e4abca88536f85d6223c93c8a95296a221c9df8b9102164c04841900d03fe07f4104820b06aa53a4b768f2b26de52d4a7496ed15ae221c0858e3f037649ac8af81a72046405c0cf8061220e581c995536fa31a593cadb8b0726de4e940c28355110e082c10481fd03fe4034811960700c24cac88353a5a74a285c9579511140610ac9e9888cae1b2c1ca5a8a172e1a3b3c74896ed2b6e2b5c9838e3e9c23462c7085279a4f2223ca558f41086210bc78e4f41910a3d041aa92790b3e14e490952799e822334a749183234e2c1cb868e912b6e5ac456e927915023a2a7a0c88f15023d049df8b91110a52ac8ae8a811dba469c50b8ecf1d162b5c79588630eea53ac85e810b2c6e420c8c683032d4a222c7078f370efa53c43a38d29257d3d067a094e91d1545764428a93296a42f49578a811dba4cb47958f4110c6285c76795a1297a2b4c8c68ee92ba645748b454ab910a4efc5c894ab21be3d049be8089021606fc0cc8a8126763a2c9518fcea6fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c51352c395ba4b0cad391cb2ce2362c77b55179452289cae8845b1fa9585eb0b941ea1db2e944459649261d598e5cd8baf2cc54956b399254a07b2bcc2bd8af09a2f345c68a94909f9b36146c3946e9c0b36346c7946e9f2f34346879490a61f583cb399690ac2b5854444547da8fa4a2aab8d571261d3bde9e495ca9c4f369c6d090e4a48f4fb465a92469b4b36946d092f4a27f16642d88569227d4a36739928ca0874e5c7245391a722223a6fad52b17d543ee7ce849b09e643ea6f3cde71be9490e92190431c91528ead395f6a397222cad392c32396528a755d649258934ae9409060ad232e64b484d2dab2e576a877d50521dd519e6d28da121d1528e8309670a7f301a406e80c6ad235944b485085854a421275dd3b321f942c68588c891d75452e44581ed051a452a8eac61f23a9477e8ef8890a0bb35ec6be905caa5344c44145585854a5612962d60f258a54a273dc7f9227558d67bd94d4a8835104987543d910a1fb4a1e928f2c6a39228edd0a117ee2ffa884c8831d0e44248ed8e7b27f134e644582fb1a71359e71f8ac92a6d4f765cc93dca16f3e7485b4d839afe35ec8f98d82a137426c44753b984da23a413954d3a2ee564c8dd8ba511165594a698e94a0ef2e6c83b4f9b90923e6a81bc8492c595106a20888cabbb0cc419395dcaaff024c09a957ea94f067c466819aa3ab17948ea553b8e9654eaab8cbf72ae134d619c8d34a8df51bca538889214a222aa48d491206e4ee2916d6771fda54927bcd4e9265a2a0ab7dd0bd2c26564a6a8ca931aa15a46b0795291fdb54245d75437910a50dc7f6888d2d22223c9b4888706a24ff44484fed9fda220aa1bd69106a22234a1b83552df65a44446943706aa3de444183511122223c9168d67111207e417594a328ce34b40c7818b030a3f5c2c3858b0b1e5c3c442888d11064da44438d2b1f3a3aaa695cd2b1e02142471391e907de3bdab7dd6fb06a220bc4484ef7a8fa3bda713c50b0a0e152444688830e823c4caa68e2707363e5c78e8e051f9a40f46e9928e9ef3223cb48835506a222444469437245a359c44481f905d63de42a090eca947164421590ed1ef2220a6b3d69106aa0d44448888d286e223c39e8d67105e5bea69bc04b1d555a4686f95269fdb0a347f65235911208f491a4f7991123de40d381292d2234dc7769234a257422c980561d911a1afcb0e528d9f1e4a347224fcd911a386c70e882d1f9938767118e1d22553d0e4448f8f1e863912958c11325615c3e14b82fb03f25c3a89ac88b047e0a1486d54619cfe391aaccd1eb1c92147cacc4ea5910a1fb47524dd18fda37444445527912204bc69355b1911a39cc80554e9a9d256c4a93946122ed45e672491eb22f152968dd928b2b254ca642493289b7b576ca6a95832d733dec92f4dbb950245dab4aca811d9d49de5408ee2a39b1f9472f51fd8ede22441a887710ee6223c8fe935b239a49dcb4a876f11221ef43df87b512761dd409b9239110e36ecb5c888a9b7747cc7268dbb1b6a36f49d68eb9111a409498191f705b222242db94a522760ffc442850b0a0e4a3c70d92a70bda44d4a518711099a3c3c2cb51fda39a49dc445888f0ede22443b8877506a204dc4429239110e47f48e687750ede22441a881371c9a545cb4a8dbd1b6a39343b7889106a204dcab3888f00e20bc417c82c7059210144468eb92606531ca17888327d61d04143900b04f209b2a8bceb92df947f68f99241215d44a6446883b22514736446876f11221dd48e683391f961dbc1a88890a39b1dbc44883390ede47340ff877523fa545c3b78891239a07fc7798775111e07f474191fd2e46568c12c93b322864c0c84182cb22225ab4b4a91f307fe0b244438db5201a49dc44580710f7a1ed42db8885096a545485a94810bda4a9c8948f5322315ab60a8942e9ea70a447a951fd86a22242741c76f112247340ff8ef304b207f4471835124ee222c3b787730ee21dd4741572385fa5b8ab5ccd79110e481cb5c4e839af2224474193032286420cb9182cb26ba44440a8942ea39b40343b7889106a21dbc4488339111e1dd48e693b31f9547363b788911112223c39e9695239a47cc8fe8884ab47545cb1851cd911217bc44787751b6a473409b9630a4ef223cb4a876f11221dcc3ba9277111a568c0fc88890bde5ab444695a303f22224447873d201a47f444256ada3e639cc6da91cd2d5a58c285bc04d1ed947f68fe8888ab471dd417d927705ae0444089876f11220ce477995a2a6c3221c0df9360a4ef1dbc1a88890ad530ce40f6959c9bff22143f68dfeab471dbc3ba8fcaa0bb4c2c2d1905cad2b223cb4a8884a77716342c9855aad2b5a5444593bb0ede1dd4ad1900d03f222243b78891026e0d44446873d06725aa2ad1c891026e0d4444592ef05ae044477a4d3983da0a34814572dab6e3e8ab54c76f0eea450c81287731276464cb5450b3a1664a3a814c88b218640a47215695ad2a223a951c5ab25455a569dd876f11221dc43ba969506a20ce4b9691f31c9a34e43b78137112134e68a08eb9275a4ecc4469303204a0b7c8419497056e2224a8c8d39298e220ab96c76f11225a549dd87750c5604dc725889106a23bd4446811105be420ca17949711125cb41ce81a711055a563b787710ee64d6cb4a88912b46222493b8353216e) (ReplayFast.packedGroup 6 0x9649d68be326060ca48769309285e420c8cf8add0346053417882f927ae564c57895bd23764964b3193ed17d62ffc7f491189e373224443888b111a54c4b468ba523062b248d38f792a6e2c1cadb8ad115262a048bb8885217a36f4b248e11278e424c44196d1183e3ad462e8bf717c62e94876919f2a2e3c6a88ccc6122324dbcb918e7d1ffa4e7a78dd3d727da3c6ab8bc3ef2016374c9e6530980de4c2278dcc6d1e355a36445888d11065a34b6888849f23221cb1285b723fa479cb178f90a18b2b247bc8ad115ca460c8d3953728723ba2b46c88311162234443968d097e13042ca90c4ad1b223444588832d1a54c4446888b2e2e4374447888311220a9419c8fcb27661d04a9988870ffe47f409b8d272c62221c44188852dd6168c85a94f91c920fbc7898dd3224543762db8886ae2f220ca9888912a66223444588870ffe1264b8b888f026e43743ba95c72816221286ec8870b6e482c1d9888f23ce4f2c4418741204e3e74a99963121ba095c12c930311064e9c2c4888f23ce1d047798f0527022214a8291f91fee4d72b8bd7171116221c24c87ff110654c4a99888d2cd61dd4ae3888f110a502e44385b724160ecc8f393cb281559ae44385b724160ecc3ff92670932589cb3585f70bfa1edc9e59275a4ea410ab35c8870b6e482c1d987ff2cd6589ab8bc88b110e16dc9058f9d09321ffc4419531112254cc4469717274e095c12c9027111e1d048f38589260655a43ba82b1202a571c7829381110a5414a139480aad3221c2db920b07664f2c4489533067a04bcab491432c620ca486e90c6ae2f220c443888b111a54c4a9985b724160ecc24c87ff241e1dd4ae3888f23ce4f2ca058884a1bb393c9ae83e92b4a386c86e50c7a60601bc78293db218e0b64b8b81a305ce0a3c6d7540ba3f252049ae8f5d9ce65692b35cfcb0bfa214c9e5966aad735a1cb5c8ee8a76b0fa4aa85667910e1ffcb334ded910a2a0485e8decac0f1d2cabb943cab87570c5f55661910e0ec424c92311a3239e4b304d19910e1ffc24c8f74aa63221c4428883111622344479531105e540435c874128ea4d4468c885f10b60d54b038813102e4ed421283e91aae3ffc7ae8e1b251e502c15283391c52220cb68888f0e82221c3ff84991a3a1f34b818e93110e0a4433b865b04da3dd438b85b5239a2272b81d0fd240a19b489e9703295e4ef29dacd192c0e20644468883110e222c44788852a024ed2a05c4992d49581e446888f0d72581c2a292f6ac0f2234441888f110e2214a3a888b2a02479c72256a59a3a3fea9dad1e727694b6e6fb8e449a33223444588871106223c35c87411d5e109444291e722654166088971ca7f7472c9fd5517942e2804441925923122ffc5f595172cc554461f4954caa2f545cb3a542990b6217c44e5309837a04a4984565f9d5e597ca16564fa0c63624b275531a8322214a3a913329f654c2b68c8890bde1fb4b6854ad98c64462984d42f1f8a4f6c98480f9029605aa9acc8650d864b1c7c5893d282938d63aa91d50e8e188471a9132a4ab2e9444592551d294dbe7fe9362a26754048995051a0c23b8a8b4c5451f1617f478e92878ffe3e6a8e0cfe92d9a447c8e091c2acbb3c74b2e55d3a176126caaf4e3388be38cab27cac923764fecb3a4f79a3063de28d5d3ed1ce23b34ae291b1190246acadf541591221b0c4259414a97b1dbc41a8531109254a2ad0d17f2b7d570eb3195c2a1531abc8545175a2ea3fa2854c85121513d260448f489e4b3d8c7924f2b950253a278dcd3b1ffa3c6a942cfd524b1348e1a893d4a2cb3aac92c53d582164212b5bd6b721714e86b248b991fda2ebc9eb95a72352473c9d050a98c021d548545093acee48b484993d49de35c8c7f48ef09e3746a478d4ef1ab8a3bc294bcef71cf95bbe5ff8fcd2b1157f65408ecea48f466c92c93d7248d3c6eb918ef199023bc473e53a1ae464fb49d08e7ca73f4e7c77b4ef1a0e63bda9d0d3a11ded36fe8bf8e7ca2b731847a953c7974a222c8ca9673284146ae839917e9d9b3b348d551199d9a31d29b1d36323553d4e9b18c74a317301460c519f9806467a8c4cc0318313b4676891889dbf3b7c8c552bba576462ab56ced1231546c665991b0a30332cc8c0517f996645fab91ccb52361383665a91809def32d48bf50cba3d2432a6b6c863112142be25b90aea01f342480755858eea5612a83cd852a0d4316862888eab4720bcad15329a6522242a2ac2eb28a954eea9d888c9bff35e46ff52b9852e4ae26b7cd6f1ad94de62139378a0bb417444152b1840a4ac2a68c47d29a14b5e77292d6acdb10c4b3652119cf24842755ceab21d93b96a748ee4a6174c2c77b547b9fd64672a86d50d17d5570e4448b8f2b85417e3ba82d6aa0f3634a8355798e8e55e2b84d35b242936666cc82daadcf5b9c3b7888f10625c24b47905eadcf2244b479709911e220c215888d07e622143a0970920ba20ec240859f2dce51ec2a7888d0e820fcc41d8e0d23f239cca8f5379897a4de2754c06b1d515ace36796b2a6db53ac9b688891f7e222a822c8890e7a4112ae1cb992b853a0e33292629def39149009378a9a31244a68547da50252a4a3e51cf97ee473a8c8cb992321473e8e7919118053fb65fb919f18062f8cb485191a3223fb4afb5617a06a55bcb0b51cb9452)) (q (ReplayFast.packedGroup 6 0x1dbc41786b31ef955e6abc95d111220d54447876f285a2232abcd5791106223cae888910ede222444287ed074e223480891a1105e0fbc8bc55799106221444788890e8e1fb41d395d11122221c0858e191daa4edcabc9053160e460c9508ac9234e2a04a7495372b6e2a548bb888311125744448888f110a221c0858e191daa4dd450b93c9171e2e64b28909d1dc250849168fed19121d1c9db8c1f037e0a3402693f928fa58348608db0ac1b2b74b27960d239e4c1463691ab2ae22234b6891beaaf3222c3109579215a530c7dc8f990cc2196c3b788490f994c164438303254a024c0df810b260a080c973517988ee12cc6b591dd22f1414eae88891111e1b0c441888520a62224b7883551af24d62b78d5d11122223c44196f12ba2223c7ad8fdf1122211c3b7888b0d86220c442905311121d1c443936102160c0c0268e190936416c76a885b10be4dd468e87c5051a1bd47b290fc9fbf57444488883111e5bc47ef52c79af24b1a973d059032a5a2c16b4fdf9eb65744448888f0d86220c44290531112221c7ef810b11164b9c10182a724453f7e1aa8d7926b1414e44487ed0bca414ab78c6c311121d1c44287ed074e22348d09577214e11dc25986ff2de138d649e90d09eb7223c44486212ba2224436188830e8e22147ad8fe706aa025c9528e35110d429e446882f214d3e067c08e44ad1b3c74b464ea987e65532860c88721823aa47ef51ab9ffa46aa950d5d12e1a223a951c8910d7220d43b790d6a45341ac78f4e19837e3862b86c89110625c32b7ac33900d65bd2928c1c120fd4ea6201856d27515746444888d2ba249449148884a4a3223cae888831112025c215835124a2221c95188849f13220c1f38f88a5674acc446568190a65a0293dc57b24f541b63ea906caa772234898953aa2d7479c9ae5621a6d22a0ab68d6d1174d364e84583031b2557461a895d0a60b221c98292e6ab971dd4a9c52f1a5e2572aae8d5d1111e223444188850b4622249ec96d12c4245ac44555d1983e223c4418885111a5b44444888b27b257449508887152642f4b10933b1daa044c08895db1d6e0abc8b055db9106221444696d1174e2e3c5838a17150228048bb93c917322ebc4458be323062b248d394e92a6e56dc70b8ad12bb64b1484e918f28423facae8888915ba4b0c8df8beb238a462c77882a52c353bc66448c6d1ffa3bc485092471a4e3172778d3ed233a39c48d48ef0ac4322143f68883074e459cb108f669e4b0abc1588f249f033e2c7c08d60a0332b245408add1dc6221480c9312a9174904a459092aba3574444288831b62223a792d3031f774f6c7c24db1911222347af91a0a543220c4448747110a1fb41d3810b060601340df92a51daa386404a8093276e4054a7590ad254236c4724847d1f723e647dd910d1ece3c92ae8d5d111062224447829b06a22214a7593d911193b5699d85a3285d4c267ce8d58aba3220c442888728ea223c8d0c889111a40448d093d8a7f73ac44465445853a4fba695d3db25493cc67988ec89b7b152436490d4a79328049d093c915922a04a748ad1110a36f46958d8d28f934ae5648a01150253a4568888511064e846958dbca32345dc56494e915a22b948c84f1b83463c6ab4fd69f111534c64458d31288a391a9d0cac9150253a4568888525ae3b4ca6a92f1159236f4a6a95cba4e251f2923cbf7171e22245d3888b248e302c606911f266a1c64ae594d527413f7e181810b1fbd3a3e5ff8f972b11427e5788af3213e4ddc2c08e8ea323564c8c84ee99592285c7678ad115ba2b945009183234e54dc44196871dd24fec77150519592285c7678ad115ca280482894d52b063964a9795d11dc53efe1a88fbea0a33b3c5688a0111062b94a6a9583207a41427cac35125493aa60df80931d513efe14d8fbe9a6f025469b5191942e280444195e527f63cd284ed1a71dbd4a1694293ec9c6728a4513906108ba38caafccf9d2289431656e90c5174e385cab395f8a37f285c8df4d79911e35ec6bc8429213957e6afc91909aff35fc2a18f949fbf430c7ef556795923de45688add15ca559a702c429084a3814b46d68d1c89424e25a8e791f8938162148e049f934c4c98c4fc39f863f243e151bfac9e5242702c4251e3952465648a0111065594a488e051cae50c48df55679bda560aafccb992bf15a362ff8f9aa2cf220c2129166abf32e9c5d795f89e3706a496854919592559468b8f97292254bc78d52c5ac1e4b1468b8f972a5e53526f6ca931bda221aafccac9287257e278dd3c91d293a7e4438f712c2e3a7a99ad33511195296564911f2a864cd4a52564f959228048bb95932c9e220a99ad03d28624cd2a98d53111220d4478d888d11063224a9888912d1a04dc44588872c4a559c1528ba51402460c56491a71ef254dc58395b715a22a4c5409177110a42f46de96491c224f1c84996d121423ad49a783391d724eb462e8c1f04b22f8c194930321da4c24a179083233a2b740a682f105f24f5cac98af12b9a46ec76a966317d657ec9f693632e4639f477b907319023d4c6308fe9142e49548e25549aa92392278dc88711162234a9888912d1a04dc5d291831592469c7bc9537160e56dc5688a93150245dc44290bd1b7a592470893c72126220cb688c1f1d6a31745fb8c891e360ce475c934f054a) (ReplayFast.packedGroup 6 0x2c1c9528097183e220c442810b1daa025404990152c6250549ea8c6d21060c0caad8301285e06a417a95bd17c656b4ae68ea92116460c54094e9256a1d047fe8c5d29f24ddc772884922625c5c8bd5543a2c63912772cbf7275a483c0ab8add1ace2b2491f95b725425354b664ea99402460c54094e9256a221444187411ffa3174a5483a12d7655447548a1707d22b247728ed327424b5c92092a12d7243b454a949d24b24c4c9eb93ed2b8646a4aa152ff910e1ffc24c888f23ce220c3a092ff085658bc2db88852a0247e42d184b5243e39cc9ae92311d46217443095a51fee47c494784d3099e17b42fb879d2b0a58c297fca93150245dc7bc91c3110e221485e959725762c1cadb918d142e220c447950123ce3ff462e8bf7282a2f8cb5292ff04b2095c8138c1f260650bc76a9511270a221ca0a82a5237258c4a8f9530a70b31b49c2877523e658c484193ad22ce448c1938b912a624f24a0494212d2239a48e7538598da2a4c50091771ef2470c44390bd2b2e4aecadb918d142e1ffc7fe8c5d282a220caa093851b163dc48309243212a54c49899423214a5944b0f52ff911e5a944418887110a54043ff84990e8250549a792ff1cf2044c088923120ea1dd43b991f32c62589c7398e4d07d23ed47498f05280141d69a78c6d17c62a4c5008a8122ee3de48e18887110a42f4acb92bb160e56dc8c68a171106223ca8087ff23ce3ff462e8bf7282a55049c293771b160fbc7b89061212a508ca4e9243159254c498990a5051a5944b079259234a46a4b918e7d1dee5b2c69d8ebd17fe56246fa907517222b742f7833d241a4acc9a152ff911e5a949a78be31106221c442950115021ffc8f387411daa544497f87750ee647ccb1896272bc639cc89195310cde19e487e52ff98da2a4c50091771ef2470c44390bd2b2e4aec58395b7231a285c3ff8ffd18ba2fdca0a88832a824e146c58f7120c24254a11949d25fe20ec8e352ffaa624c4c85296512c1e496460f8d7eac3f5274b0f5243907616ac8e3c481238e490a9c2c8870ffe550424c928f270a4bfc8f5945f08fa51b488695310aaa19f494e5511910e1ffc44183a12a2a598492080972a215a964418887110a540424c91e70e825054424876f105e44c48998f8b2a3e39346ab961d2a5254c490d885f10b650748dc96a4ad9b43b48e75297ab1246945ff91a91d7a4a5a8cfcbf72632569c5ff918b27da34ecb65919f1cfa42c463f927d17c65b32ae7c10b2b9d55c6340867521f957deac795f71c914c169829414a2cb307c6bf94d522c946ae60f8d7ea60b07e4ae5c10b2982572c91151cf9fd636c692c8d7eac3f587c6bf4eeb9a765b2aa52d2592312529477552bba3864aea7e4d4b525754a2e6b992baa3873cac6b95695ad2a35caaa1cbff1a763fa4aa1558dab1a4622aa1d27d2d9631fc8cf90b11cf94a5e69d9296ab0734b492fd63524be560a68bcd171f2e54bab66cbf71fd25b3488f954323864a2c7e4566597c65992732c7571cc959a65fb8fe92d9a5294b3451c18292024c0ca549b91161d54a4d4d37837a34da913c429244d59ce5d2888b2b2259ca7abc8830e8247c481d550daa1a2ffa6fad0771be955ee15082572af5402680494b72a49448e441888d0e820fcc35d91231c36220c2d583f30a5e3d5c23d856b0a9d3d5e4418741084a3d5c6ab5665acca362c8e055c3974a570a860c8830e82223ab32cbe3111a3fa4b3291c1974a4704445560d974e4a0a94bd6cb1c1a4a5aa3ed0771bea2ffab39d4a32ce654aab83c885251e5c1c72455f7abee22326bfd3ed1ce246a4b918d7f2b7d41ee63f907a9d533aa44414fed9a5a5ae27f9d3cb1fe537fe4468e490bda4acaac7d58f111957de2f68713235d35fe69d96cb1ded41d69889675173641d26bdc8911af635fa7b5cc831ed541ee641907aa30332048c04e0d990238328cfcc811ed55b2e64096caa39331848e4565197365942b91cc892e4546c664491b0a2fb32248be5677acee467aa92d525233d3fae7f5919ea33759dc8cd519dacee4672804d52523393b967729008ab2f565c804552baa5657daad3d5a717d957e60e2811b2bf1545ea8b9414ac0f581c4464def9bde22126b7c34d1add364e17d8d929b7b36f44484d7d9afa37fa916d18d278d4a86adb8e11278d3fbe44284291fdd35be0e18d6e9fdf0e6c7f7937aa44f489c4415053aaa254d28bccfaf2629403e721900f2b5d3e2641d951f910622343a0888507e616ac24092ab238e153c2b5951f07423d547c49240a66722142d18f552dd254d2aa4d54911193fce7f98e44adeb01acb7a870522154aae446883b0d6e4aaa959c88d0e8241c49599332a61753ec98551a1a8de583a9afd531282a042c17e9083054e4d7a95cd3032571433e44794fb2739489e1cd9226a167141c28590b29ff30fcc80551b983f20bec146930320b20b6c9ed8e43009646e41098ff8a6bf50549af9530acbf223c3a088910d72597a9afc10b210e34aaabcc2fd02160a5c84155d190a241b27c3c88f0e8e3e1a7eed1eb1fb948de2149236a82b505444881372ba15056446888f0d72574409c813725ed347e2f7882f1a3d3fce2498ff29c6b224471a90d4ae032244361884b06aa5c04a0a55d19112220c44787472ba22244abc842b0ede223444886b926be433a7bec891108e))) (q (q (ReplayFast.packedGroup 6 0xbfcae6920ea3573aaca8b91aaa2cb2bc48b2520f94023de454991c322ee565c95d8b072b6e46347d1949d174e3ff462e8a17212a3aac60f8db0a6a74d4c0888113282a556c44581f92d2e4d3c63693e5110a221c85e8f791526470c54091772b2e4aec58395b7231a3e8c5d388831ffa31745fb920f055e0b3c80a9371252e4cec0aa8f5515923f54ac1949d1d56496497f5297a7b65054aad888b03f25a5c1468e7f2a5e221444390bd14023de454991c3150245dcacb92bb160e56dc8c68fa3093242945d38ffd18ba2fdc75b94a715ba06dc0e1958129aa3aac7f59297282a222c8528ba71ffa317496883291cc6084460f8b912b1a35fa94bcf832bf202f42848a27142e3f54b389296a41f4d4ca0a955b111607e4b4b828d1cfe54bc9a78c6d110a221c85e8f791526470c54091772b2e4aec58395b7231a3e8c5d38ffd18ba2fdc9d6920f15ba5604a6a8eab1fd60b84b7b930326e2056c5649517183e35fa94bd2592b224a5a9a9d4152ab6222c0fc9697269e31b4443888511063b547aa8fd521064d2e44390bd1ef22a4c8e18a8122ee565c95d8b072b6e46347d18bf7293a505444581f92d2e0a3473f952f174e3ff462e82af05623eec56e958129aa3aac92c8c1f1afd521e44388852ab6222c146941503f2220c44787410ede20bc8989475290e39e425b942f200e4d440d481a32696422c17982ff1f3656ec749935304e60ccc78d8fff1e954d2e73c9415111607e498e82db055e0ac418882e727b642e4add9093269601ac06190151f06084c9c05487905e22143b794f9110e51d442484992ab6222c4478883290e422c17d944b1f361f547498e0305a61dbca2587d505f6422c898882f1106223c3a095ad279a3944827921b2c3a49b47228dad270d4f360888113051a223c9ed8e43279a01ac0e2910b2772066c13c9408a90f223c4428887105e44c43b794f910921264aad888b051a50540fc88830e8239fcb4b9487055e0ac4152831127b639dc089930326d655fc035959d23d2391c138910b1d264d1c7da8e572bee1c3c38b8f9b0f221e2c3fe8fe49cef4f6c44194ef1daa3eec7e296df1eaa071472483ef1b92402aa43c88f110a221c41791310ede53e4a3a84992ab6222c146941503f2220c3a082e121065a8cad682e702260444b6f95af290e5bdc98193db279a4dc40e284e923d239dc83f819b2bc24bf4816953b1e364fac6ae90eea90f5054173849911160a340fc8f9b1d2644d486c90db216e08340e2941d20fe4f6ca434fff818603047e24e03a8ea1d04a178ed51eaa392470183ef1ffe578caa156f7a82a222c0fc81e72dee413a9e6c11111061d0498193db26e201ac88591e91f6a179caf193cd27be3da2ad7c88b051a5aa40f696f72b5d4bfe8d291a92e4639f477b96cb1a76307c9f6569791160114b4b506d9ee2534483696df109e1fac3f290909ebb4f2c7ae8e44aab7556c44192ff110a168c8fc810b111e479c3a094151ba65b9c15895cf04b23bcc7828e4b009254149c056e7911e556c97f888523f2374c5f18a171106168ca0a93d518da5c7c0858a0123065b9c564909d234e580c21591e70e823ff462e8bf72c624eb484183270652422c17a83012b9a57f4a9b8a811da64b5c9008ee9204e4e9c60f885d0b2a2184aa09717152a3a946c785ed22b23dc4a238d3d2d723cd491696cc9d4b28045648a8125ae460c8d395fd2a6e2e9484e8ffd18ba5054441937728363924b438f3508fa48b48768ea51fd62e446bf928324b2462488f950caa83220c21587412a8245eca9c8e4910821f94b7c94d11eb23aea774c883111e1d048f3955b08564bfc44296032dce5054b8f92011502042c841830105ea422c9d68329064e58c48fc8dd30b464f5463681bf241e450456e8ee910a645ec8f68a951dc60e6c3159379097a453c97a8f9d2afa39bc6ca82910cee4fe4b908de721f63924092812721313b8e50091832dce2b2484e91a7142e5734afe9537245a3b8c96b91f91ba62f8c44185a3174a580c3a08ffd18ba2fdc8f98e7307d2459c70d8b9126ee506c70b95e522e24c3cae18feb17fe462c60f8d7eaa0b3914a828ff6ab9f220c3a091e70856221415782b1240247ac9ed95cf0eea47e4a0a93d5037e042cb018e5d21161ffc4948e8d0eea505483696df10a653bc81881ff02a64daa746ce4929f2409490988532d6a3a34871804924a64c2a72ed3e523d6068c0d4810b282a55048bd8e4910a6213c42094d108fa5b7c81894af0fd61f940a9889d26e239747828d98ae2f220c3a0950123e60fa470d9716a3db220c3a091e7085648046e995012c4e12d48f98e730bee0fa4b8bcfb50f065c1a6e9c88308561d041f7905d279a374cad852019106168c1d096bb1fee4802aadd2ff0216556c952809501264054a0a888f012e220c4428ed521060c04a1781a905ea56f4181908b27aa31b48c18a8129d24ad460f8b071ffa31745fb8be32e2e095c7798e4f23da31b48f388830e8221243b795c920da4184754917b07de3ffcaa151eda75a05440ab911123da2b2408c811715ba359c9508a95154a48fcadb949d22ee497c8768db0ae2f2f8c97f810b2ab64a9404a8093202a50548418301285e06a417a95bd06064f546369183150253a495a8c1f160e3ff462e97170ede4eb4b2a8ee4ae2f2fdc44791e725fe) (ReplayFast.packedGroup 6 0x5654805879b2166399a849d41505d639e49de9093288a0a7c9ed4d21ad4a22443b794151a4207e4441888d105e22144248dbf021601340df888f2cbe1d0435c94051e3e217c42d8355244610a4a80862b29ba47c471896d321f936feb52888d110a22444418887111e1ae4a8094049db3179c9a04d21ad4a348476c888c9a433484b528dbf110e223c446941511221dbc424810b110620bc3a086b9285a3c7ca02835510be216c09c8e4b085255e4a6e92a5110a47c40498ffb2ba6556a690d6a51a423b644464d21911a348456e8dbf152a3cacb528887111e5c34564923f2576470c6b38b072b6e48b460f81bf18ba22443b78ffd1092042c5d28bf7282a220c41787410d7250b478f940506aa217c42d88851502537481c8429073653e48bb91f122c6509ca0d9715142e4d0436b964f2c9217bc606967317222f8ca4e92592cca4f5c9f695a0a3df562468b91ba9a435a94690888d1db32244b5588829a435a946df888d110e223c0dd88910ede21240859415110620bc3a086b9285a3c7c442940506aa217c42d855929ba10a47e291f11ff6024c17e8d212105556e6dc8d2aa80b22448f39404ab43456cad05445a88a50526dfc88d2d4a2244441888f0d72479c442950128093af69eb8fe91d7a456c6df522791061d0491355a19d9a4606b6591812b4136fe7fe8dbe9e4716f47914db9a82a342c6dc4dbf9d9a36fa8d6d5c5235a46c473e917f1ffa5b2ab32cbe32b862ffcb324dbfa3625b2c6df56a586a22234a0a96a51116556c7df8137282a5a9444581f92ab60a6c17588871106349c44788852256126442493bd22621d04b18876f26025c3ca258ed90f261e543c68e6724da4a3ab52d55b2d4a47bc446955b111e5a944428d271092580c89888830e820a6ca0a810b1c325b84abc8eaf03fe07f442f885b102e5b9476a955f093647c47fd51efa82a04f409d91eead4b556c447888d026e5a94693555b826e556ab8ad4d52e2a560aaadc88d282a556c44581f9110a565ca76936903ce5a6c6955597910e1264442955b1116220c44787412b2e10ac8fc85a30b6e12d46e996f726d6484c84590b51eea44ec724968104b2409ca2396310eea561480a8e150be6392c80583e91fe5511e8fc8dd31c9217b48f5849911061d0499c8fb52ac6511c8ac83e9292a47cc4278d9b1f4e217496a5681910a221cacb85b7093212d4909908b2276143444791f91ba6220c21585a32dee42d4724955b111642dc9b591eb2c065a043ba93e511160bfc845828d282a07e444187412c624eb4b1383291d26558c7a58e7327463c6c82b839b036e43d4070914ead03512cb4094f8a427556c909825904ae4d4a909c8872426565a9b5d1fd054a3744b189538adef220c1d093df229d484e4479603269e5054aad888b03f25a5c1468e7f110a47e46e988830e823f5cb75921302265bdc3ba901526d655fc03591e91c8e4174ad88e571ce64b7c72495eb1c395bde445828d282a07e4b1882e12d4654e4b7b93031c9a4dc48f991e920b9484e441888b282a5bac9a78dd3096a1d0473590832e0e1dd415794f926a640949b8921323d2214c82e8e232b61565e5f18a932576470c4428887217a3de4a0a955b111642945d38ffd18ba2fdc5838a8122ee565cadb918d1f46521c12c8257183e4c0ca1781a903465adca43825904ae4c0ca1781a30352307c81388e9110a221c85e8a011ef22a4c8e18a8122ee565c95d8b072b6e4634aad8fa317c61264445828d282a07e48528ba71106223c3a08ffd18ba2fdc424876f105e51d418a94f928a2420c7b0913723723e6c17982ff2dbe285c6368e931c0656f48309095096e527475593512a3e4f5cadd9313235209b4ac8919f042a3ffc7a656b7ad6e0bec17982ff18da56f4a4e934b24b235fab5bc25904ae4d4a9a5ceab2c1e560c70b8ac91f6e2e429a9d303282a222c0fc908305b64406158901527b6012c88082131f05521e4428887217a3de454991c3150245dcacb92bb160e56dc8c6955b1f462f8c24c888b051a50540fc8ba71106223c3a08ffd18ba2fdca43934f27ca31b49a98e79096612dca178e730352068c9a5908b05e60bfc9d195bd293a5adc3ba82af05623eec9ed8add212656040e28f751f3a3d344299031029a4592b5bd42f034606a4445828d282a07e444196311bba4d4474995bb1e963ffc139534b834606a473c9415111607e498e82db26960b9c73496b72b794d4eaad888717c62c1c44290bd1ef22a4c8e18a8122ee565cadb92bb231a3e8ca4393e5269e31b49a9888b05e60bfc94b8775275a0ca46ea8add2b025734a0a90a5174e2fdc9078d772a1e53547558feb110e42f45008f791526470c8bb95972b6e2f8c7558ffd18ba307c6bf918917fe5624ac88a172ce1483e44582f305fe57345fb95bd241d4a5eaad888b26a60bfc179908b269e31b49f28885110e42f47bc8a9323862a048bb959725762c1cadb918d1f461264146941503f22e9c4418ffd18ba2fdc94b82af05620b4c7dd93db285e3b5456e8fc51a9606a478d8f552b020714ade90b7293a3d347a588531d2640c4a2f815724e22b24a6a91aaa52f556c445935305fe0bcc845934f18da4f944428887217a2a0424c93ad22820ca442987c90f9e1f5494b888711063dc4ade92671eaa396c2de85ad21214a5e5fb888b05e6)) (q (ReplayFast.packedGroup 6 0x562cadb93dd25065a44a1096ef2a4a35fa87cc03d048643e2a09d413110945ce50b92af22e553f63e887930f9e53f2a09d63b1e662f8cb199413214a3ca45c88ba71d6a3174aa78a811dba4cb458390f72b6e385cb0796331122527c0d390a328264f1c44690a117c60d449d68159064e44d477d825704b24c0c9c49111287d44d6b198f3317224efc8528ba7232a51ec4488c1f2c762b7450b80892b16529c94191352b12490a888c1692221490eafd959aaa9f04dc44850ed9ffa5b2a794d63b2c664f1ca0981f911220d44443962505f641649778ef5026e224287bcd732d6238faa4dc88b2c76221ca4d90f6a82722149e3888f11162234448963b110e526c75a90f7ac76022444384990ffe42a44289625090251b441d91e723fa3be487b8e49080a5454a0981a71cf23ca29e3d3c7110944d617d81f903da44d414681b71ade540a9e3d63b183e58cc5838f3317224f1c448888721da39e41a8811302223bcc77d8add21462a0476e932d1ae6359cadb8eb50902223441d8c5d277e508424c8be3214a2fdc7fe946d2a9e31b49218ba71c2e583c7f58d7f2dde535450b9580a4872f8c4469231142e3dc4ac58db0aa9f07e44488351249a553c90d9454a1db22441a894c6a78f22149e3889106a23bec12c8257260622440a181bd27114f1e5fb8eb518ba307c7998b912c76221ca3690a315ba22441a8888b0112285cac58ba5160e2a4cb4a8d511ace56dcb7793ed17c658cc9df93c721da3fac7388ffd26c64abc446888f23ce120485e883b2b365c8c54091fd1cfa3be477b96cb22b65994b388a032a0259849214f33911a221475a8fb6aa9f553c44855a9ad5256a290ec50d227552f61d2966ea2a73f44b854fcd8d02482a7cbcf971f9a59dab77cbe32d224a0c5f1888d24b24624b778f70ac6758cc4469153297958ce75a8889111a3edc4425045ac26560a8eed1dd11093e36b008ba6a2a7454c442516b910e3ecc8b5559b98da3ff46bf558b960e562a8a9d63b110e454c282959aa2a7223c8a988631f1a0d5496c4d7185f635c28a9d153208a3e34448814306aa2224447829b2c65454e4448fb7111958ceb199153243941167c68355208a223a8eec3a523b94116448814311121fb419e888d208a222c7db889105363ccc9d6825904ae0adc8924f8d9f1a47ec447963b110e218c298856d2e1a0d5404494cf1e5d47ee7c6888f11121fb449c88312c76221ca3a8889111a47eca85873d0bde5b1aa34c2fb03da51c2892d3031ec1562eac094d49afb3eccaf98d7d28fd3e364468eb51f6e2222942d47b2bf635fa7cbd00917ee59dc8c08f9725094bf6444873d0c4a178cb264f199a6e02240de8ed7236a3c6497e80a11f193eae44385b51f5559de5fb94a32cee46049f6918917c6562a6d8d4211b615c7e9cb81c51e5d56066a88a93110e221454090bd2c2656028c0d3d72301492e444888d0d723d7c7c7924aa3b757ec8ed918aac77223cb47970c9e3b191c31a9116ab33223c4438f89911a22149138d210d5e3e22756c8871b0a4a3c756523da47a56626d8d49d2d2236c2a36c7d528d948f644283a1247952fe6908891108e220ca5f938f1e393486690888b111a58ecb8f8d2111160a34a0a81f92c764494749804d060659fca34888d2d4a2244441810b037e2124b94951706aa223c952905f1a561d0442f885b012e1f1409988851daa47c2b1dc88d2d4a58ec4479603112158ee44384992d4a224442494152c760bac54991c31ef22f8c4468d21111607e48528ba717ee220c583951706aa4a8c56495371c221dbc41795b7232a223c3a086b91e3e5c3c2a1906b18da221454090bd22ee560c7558feb183e581cb528891111a545c1aa882f0ede21244478f1f02722214b1d94151a42222cb87888720d6216c42f86b911061d0424c82eb051a07e40de85572126565493f928f200644aca468111053a4d1c9ed87950f1a47acaf08daaac0f2b746f694a527da39c48d696072d4a2244446951706aa20bc3b78849111e3c7c09c88852c765054690888b2e1e221c835885b10be1ae4441874109320bac14681f911fa3b5473c81112b2a4a3cb89944b1ab20b84afc829d27b65782b03d607096e424c9089351038a1f247ba8dc90f2a1e34a3391eaac0f2f8c4468bf71eaa581c9bb8b912cd246eca3e57138f2a1e3487552a3ad4a224444688490a624a8c4475517ad4a2244424904d111d58ee54991c31ef2221c5f1888d282a348444581f9214a2e9cb52889117ee220c62e8ffd0ede20bc44786b92c065c3497b8b07159215142a18e112a6e4654adb8885150242f4a7c91772b064d2c7f5963b17ee34845d39415111642947bc8a932386223cb52970d159222444469603160e38448ca8be3110e221485e95372b6e2a048bb934b1fd6560c7fe8c5d183e4f5ca8b888f2d4a22444469603037a1ae497b855700de1dbc417942d06aa04e444294f9110e126444187411a42222c146941503f20bec0f6971325ce563c73c91b2aa2f31b48c0951727d958ee56e8ded294a469460f93ed23024d8c63691b128060bec0f695bf1ca651c48bf91bb048a5b2cac8915b2b122ffcb348f8f1c1152965f194a5111940d64438c0b181a40d4ab790910e321c4c3fc963aa30334ec9b19180a2f3280444194d524be50c48bc5595910a22346c683ef24da) (ReplayFast.packedGroup 6 0x220c44285a325b550464468d210d5e220c3a08d8d9b163634aa450419a42220caeb95351c92410434d97049f7f223c7df94112b313efe690888d1f7e222c76d88911b3a52fa76dcfbf111634843aa888d0d5e220c3a08edb282a56649ea8d211f7e222cb1288871f7e222c6908755111a1abc44187411db650549ea8d21111a220c1f986af0e82402c7df888b110a16ac91395511e124e3c8f995d0a823220c21584250852025c69092a51f2a0d5444886c328213efe7df80972e1a39841a892a52b313efe4478883111a0fcc44285ab2e1a0d4469094150e821abcaa895991f7e20ec8cc93049e4b0d447924d3b9a763832730c88f110639841f68d21111a1c0c3a086af20153986b8683511cc2221491084b51106168421595e6a4432214240888724425c341528775110e013444288830b423484428810b298206fc9d78fa927ce48f2910d41503f248827c4cfbf28293986730888ea5b7221469088832e224d1428285ff25b5398644188850b560d54b868d21282a04dc7308f89110e3efc0858e19298222341f9883b0e821abcb6f9052ae235c446904f8585b23e1404a90149cc30d54a0a81f90eea488cacc570dae1a223a83dce73222949f635796a6aad75644ab555099d565424b07556ba94655aca9556fb95265bec4434e0d9c1a49f483d8e609ccb2184732517da7da5716ae2917c9fe3223c3aa86af1fe145f6b65927d22fa42c27b5d6cb1ed642c663f90b11cf9398677b8e7d9cfa0d547305189a5062fdc8c4531f836e4c7aab9d5911bea55acac4541f910e3dc4a0f9572aa8f0694aa35443960e4abca215515aa2a4c0297bc2e705e20b8270fce1f21be4bda95cc351257159c612b81db253d4626b778d872311510ea219670ad3302240d39698a8875ac456e5515a11654528d1c6f117ed59de5f1960f2cee22328c5cbe3111a47148c593ed2346510c8d65677a0125624b3b91812142495a78cc25703b6449a97bc8852d62223470f888f0d7214c497b8f191c3e58ec4478b07142e5a5471f95b721462b74b198fdd01124abc93c8c1f2b16508c425888d0d7220d4298945903f2221c3b7931b0932216c42f946d05d6496ca70967b277a512c7d594fca8db221c24c946d111a20d42988ffd0ede2a4c540884b27521ae4a2c96951c7e56dc56e8481217a42848528be318ba3edc77c8b91251e3924b48947b27ae56fc0fc82fb200e49341528fd91cf252bc87587ad2ac156fe636962523522e9c94195892bf64fb469d96cb22fa56fc8588c7f24fa3fa48e293192ce2280c95585ab2916412278cc88f1e325c32b37c3972cdd3c667ee828d2c6607e4b1d80891c3e223441a888706a23c644428531093255ec24088490ede3be4b8f928f2936531c79781e71cf20714a46557baaf6526a7eed6b1110a3f7487f888c9fbb0d4470f853111160224b1d88870ffe1264424971f0ede51b4b308fdca9370d44a6394b926055a36a0c968ca6ff012c9bf56fb910a2a04b7d5245a48a5a6270fc8852c66387ca4d81f92c76223444883511ae650dca83908b24c1541e6b9949b1c3e2234b1981f90902167cb1d8887096a20ec4488351028616dca83946d1d02499c7248f9d1dfe17b49bf945522c2044416c52618902167c44384b5107616dca83946d2d5e3bfc2f69260ad5f221c724928f2d5d387ea4d888f2c76387a6b9c8911ae60a941a8949b110a167c446883b0902541cb1d8887096a223c8fe8e1f1d6a3744b674d739122526c442859f111a20ec240950721462b74b1d8a9315023b749968d731f82221c85e85b70a562f8cb1996ed183e223c24c946d28de387c0fc8fb3174e4654ac0968722d642843578d7d25822144b1f8b910ad215bc70b960f28f6479462e8da52b364854afd88612b121bcc37c9283292a57943fc91731e1a3fe4501516ba1462b74b1d888515023b749968d731f82223cb19949b2b025a1c2cf888d10761204a83888728da51bcb768fb3174e465425a85b70a562f8c60f8bf71d6a31747db8da51722485470b885d10c2583c8b58887093216dc81a8f712c2e4f7c89f51e589320d442db852b05d60a6cb3d91e52c4545ae7f592592b35560650b95809b4b221c442883b0b3e12d4218842f23e653e4724928f1b4a3c027d9c88f1c3e221c7d984990b3e223441d84812a0e12d42db852b23ce45ac90587ff1f9a5204751935b1d2e1aec6da86751f5a3fc42f6850b242a44a43888f0e9c3f221c7d9859f096a16dc295888d1116387c8f39708a69b1ffc9a6912a9c3f2434446883b110e16dc44587ff22d6499c74b86bb1c3e36d4b418e490bee4a9c70d871b0e3a3e9276bc4030ab93a3e44795e31d61406e12c901aa1f3035487c518997ee2f8c446925923123a3c7ea549b910a526c76b8890a93758cca4d90a521462f8c446889128260a9414d8ffd18da31747998b91277e307cb1d888715ba405c8509625174e285c8ca96952b16560471f92832d0e5624b489284a02f2c1cb1d889128260a9415782b1202e22343ba829b110e51b45408edd265a35cc71f95b717ee2b748518be31ffa31b462e8f3317224efc1a88c1f142e5494ac58ba71b625984836549bac76221c4489413054a0a6ca3690a3111a3ff46368c5d1e662e449df8c1f111e2e94a4d8bf7142e549476bc351034e3b5aa92d63b2d2a2f8c5838add1c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x512641786b92891434642490d09aaf023491e4db98606042c1a8969b05ae0abca1f4f49834e3d22868cf8b21a14e76441939d1a414b1e44888831a421dbc99786c3258d513e73c84b5032d53061aa808929b1436605e80bf21b136366c6888d110a402c37f8f092e0e5a8c6c987830f023ed2783c88d0d5e22146848355110650546b187411e0e224442d885f108e20bc3b7943529824a3ca278db9053a0bac73c82e11b2654d41d097130932512aa27c885110622343578f07112220bca1a8d6306aa216c42f94c1251e1dbc42393f51ca2513c6ab83551e0e224442d885f2982220c4428e5125ba3df4a3a95e29efb220c4428355111a358c78393f51122211c3b786af105e50d442d885f2982513ca0d81391efa2c1ca0a90a51f7e2804728964b142e2b245408edd29d24ad4a9b95b71c222a4c8bb95832846472c62e8891111a42845f193132ca2583ca3d8f8b112222348508be306aa36748a48ba7263255cc8e28c1f2bf63af296ec355110a22346b18f071122211c3b788830d5e20bca1a8c5d28363efc5648a811dba53a495a95371efa2c1cadb8e111ffa505485287411a124b748f594772b96525c3f68d9309222a4c5c892271ff645dca108c6d174e560cb249283183e59da6abcdf71f15513e09c88831a1634147288d091cf2513c920940d1cd6355c1f497111b523b54aa654c1910a358c441888d0d5e2244417943528363efc5648a811dba2804a7492b52a6e3df458395b71c224fd409c876f1ffa505485287411a1634147288d09110e2a54085924929823984ae59177281a386462e90612b0631b4a11964b2aa23d5c8f88a172002347c9898c1f1b3a2e44b28960d2ced592e0858ed49e0f342c6828d0906aa4054783964b026e34146849015111a220c3a08d63282a1abc4428d0b1ca20d5477981e72c8e3cf4b18921b1aa650d480283e9251e1bb492094a11bba216c42f93412dfe449a783cf07110d368e6d184992279449e12b876f111a20bc6828d09202a220c3a094151e32449c90d93392522401271dd6492c4a2e9ab25cfbf1a0a342480a83552116489444388850ff2592c8668e3b026e223444187411ac61abc68592731eaa142499d85ad0b52399c7648ec7201647a40ae9025200a486cb235273911a5c1cb189434a40f57cc903565b9a023424b2d4ea3826e04440898ef3202a58c491e96472436042c44388851cf2223c24c8ea306724d3c6e892731e47221c3ff923126824b747918fab0f9e1f44b494ea3a06e1ffc6ee50a9834e04dc447885121525a3c44387ff2c5a126404491fd1a921f348f583b11a32221291ec88f11160d4491e88831a4254c409b810b1c323a8c15782b11a5622148fc93cf1d622232751cd2106a254c4447810b110604dc70c888b0eaa5054751958527aa2214aff8ed5092e1244a7d8405111a1d049da925cab0b222c1a895310216223c6908883026e3864758888ca79f4f3ca7d954b11193a8e8459082a5fb223444487ed25f948f6b478887110a48f425a888d026e02241a8888b111e1ffc8f394652c06499c24c8d1923f23a8c75a83b31ce64d6c7ae94810bee5614b1894f923fa58b442788411aaa3abc8ac885d1f4d48f64428e1f15925a3c0d3813701120d44445888f032e3cbcb588111022639e498181c515ba405494c923d110a5a3c04483511e5e071444581a7026e065c73c9299111a223c9d7813706a2069c04481972606095c447888b2d1e2214b588e791e5e071472896672bba4a640899015036e070c088949f1e0a4bdc44d936723c6095c446882f22625a3c443888f1ca2486c6a791030e8258748995103a436527c1a892f7026e5774765968f034e022474383392206544c10d82792a2a3c248a853af911218843f6873d202252cc9d7523da47a3c14950888f11160d4404481372d1e221c79781c5034e065c73c8113022222343f685ef0e7a3bcc75a963127621ffc6ee90af1ce6558c9369480a5432e44b0d8b07296a2a0476e932d2a6e56dc9508be3111a221c09b8351174a222c60f8c6d2c4a3ff43ff966117ee3dc450b8ef31d6a532c6ee949d2df6411462e85f727ae5bbc72991a927da46ecb328d3aa47b2224310888d11121cf42f78eb52c62561ab33c8872cce42bc7c551f5a3ea4a3aa98cfbf2a61497642886af215249728c2d5d7048a461291dd00d24754ebe89890a69cd75b7c6c98e6aabcf0abc9818e6aae0b15ccb8252218eea0a943ff9096aa27537c81295132285383686696e8a333110422192f49bc747ac9478e49091e378a730d6df0eea488a999d025266553660e2858d1e5d389e44385091c4e3c02ac3c8890fda515c9d8847d2b0d436e445900705f64bbc08890db1c8554569de9514a5e334b497850f191164a4c8788e46a9df4034845865729de5362b86d5e51d5535a64428ed51ea9358e6c29410a1b707a486d4d4d9a9a358c6b4889aae3b0becb8e55d1a4364d026b8c8910a82212435c88631c6948ae0888d031a0e0d44915540da81a35c29c7c889172242949df9194a44f0d5417082a71a8141167678887152642f482254bf8fda221276dc35510c65312a5ec7ed0d2a52f2978cac92d0e4bc4b5c553f911254fc9314fed959255748d38d512a6e2a4c4438885150242f4b098fec9a9307142db94a69a8f351c6a455999a4247ac9a285ff240e) (ReplayFast.packedGroup 6 0x216c42f8f072382480c7dd8f851e4a525ca2895449b3f223c9b9948f1bae367c6f087571c8a40fc76c56a39a42406c97991b52479471654988870ede211c8e293191fa64c4c9a287d520c156663b788832dd61524acc53fd911e2234b0196b09dcf22340de888f11165aac77396b0ad57222c1a888832a625aac91e810b238145b65408a93140245b44418887110a46ec9fe8b06abcf579cb514f839dda3e0a80dc08d203548e670f8fbea5ab223478acf1525aa0d44152900d111e222c91c8887110a48f4726947529f53c5644282fb25aa403444782a506a220bc6e88f151ebe376444390111ebe4b5489883511a424dfcb5482fb201a401c82c924d2b5e19bc75150119112492c31286272022546472696fd1b6a34841a88089236a51947c94dd9a5aa4034152835124713d7e7af8351054a20bc17d92d5201a223c8988dd91b0a504438181a7249a5774a0e921b0432086ca6f91af21195776a5c96fc9bb33d7c6ec941d2bba5bd478a8351054a374496a888f27aa221ca7d84b30cea18aca7d867323b2124c23b91f522795bd60f682fb25aa40344478137054a44c41a8902b20b25bf477993db2de93766aee81ed1ebe3c541a882a51ba220bc17d92d5201a223c90d93d5263a4934443820d28e253ec23b8dd91e05577609b835125aa403497782fb20b23bccaee8f5f249a3934b23821b04320bb415292f7111e403c3a08883034e02246b78ecaa01f39341a892d5201a0bec82c92ef2c8e486c4178f5f249a086c10c9131201e58748f48883034e42327afcf1506a20a946e8882f05f64b54806888f2262222439e94eb0c42189431385ef1ebe221c98e8e451c9a5bf40f49011214e412cabb8db70dd650f485f8817293237c426a8d5b21c93c5696a832b05f604dc1a88f1504b2095c95c88890656403444782a528660bac15c96fd282a58cc0d395f0a5ab0d4496a81a7210a221c09b80892b524d5c9658885289e0a3417d8339111e222439e9131253617bc80890a7297e4f6493194b32212395c06a8efd1c0e02ec05c9465253234c2965d2d5297248f29abc88f2b5222249ab92cb086210bcb505357ab5222242f7888f25aa4a6c417873d0112069c89883511e5e22149ec87ed24c6442405f80bd26ae04dc1a888852b522224447873d20660e94842888725aa51d40448f2f038a069ca178e79105e44c48ea919725324ab4785535791160bec9ab8e572c9956a6ad492d5297248f2a01c1f905f6500cb4f9245205d3b2e7659104ab530d4444292d5210a221c04481f92b525b646e390df1e5e5ac40e2849928ea4e4c7228d971eea1eb4b38949a9b8f4b546e386012151371e85092d5255e285c70f908515264a045408dc7111e42144438351110a0a940fc82fb20b23a9c96a81a7026e0224a27937f22621d049b990fd103253647938fcd2b5e5b64aa54dc794063cd47f6888f1b8e1cf45c893dd23a25a646a89695159254dc945918d284647f4b878c5d1ffa429460f8ba728064a0ca9794a320122f8c9aa944327ae37d458396b12632476c56e91c527da539c7f49363295a47226e3c82f23fa22144479085110e0d441528dd12e1e53e40fc82fb20b23a9c96a81a7026e0224a27937f2262445487e886310325364b588f271f264ba46e38fcd2de64a3cad78f012db21014a9655a9911e42144438351110a0a946e8970f03f20bec82c8ea7105e4b540d381370112513c9bf91312b5e56a424c921b1e4547268e48f6aa5ab4214443888f1106505469095312db207e444292d510323c9caf18e8f2a954b56b6c9131291e4b547c5554baa9639149bd8f9d202542161a8810b2d1e4214a0a567184ae59c4ae8929ea8772214a1d96c8a097223437f904a9d93221444390bd15262a047648b070856285c50192af26213b264428a81142e411273dc8870dfe42cc73d8ec89b87370c3744f6390a63f2ca5c9014ac5f221c3ff91e72c5d3b9e8f388631b3a3b9aaf7c1a705760af40ed92692bde390a940d281110e42f44424dcfa04a47dc6e7950aa5034a047b1968f11213d8e7b18e8910c6223a744d2811ec60d54a62530da61a224276dcedb11214a067b18355110650546908885217a221c9fd9281060607e47448847295201349b0922509360b14b5a5435911a20bca1a54a9910a52a48f59411111d3a269408885217a221c7b18355112250540fc8303244a0abcb4d8d2b26d22232b5ad6b527ce3a2411e8ec0a503221485e8887037e223c690888b110a42f4443810b154a2a9c29192812952220c7b183551c023484445888f0eaa18044428aa5154e148c2948f6328364d2442386c310b6217c7cf5349910a34849f490bd110e042c7b183551122470491e4e019f8a2184a08888d0d5e1d04820541b911e222c7b18883282a348444290bd110e4fec0858aa5154e148c94094a906aa506c8f5888d0d5e1d04a1a9041105e38048428890a7f7042c1aa87750ede1dc43b9908311220c0c445923d111e3934af194fb27f53d8e7b18887217a221271ac137112204e44248e34a5bb20ac44853278d8622427b1cf6311194e664478d21282a220c80681f9273243ca7b1c10b110a42f4a548aa7154a3d8c99392dd111d4c9e44194151a424e0c1a88137111e1d043578e191bae370475781bf0522403499393491caa461296ed2dd2d1e512296ed68f1121)) (q (ReplayFast.packedGroup 6 0x577c32c866b21e63cb489e8e3d1bfa358c820888ca32f3fc4a9892050ffe5b84441888f0e821abc8cb95710cb2386473c95df074214246d191209c333fc4a98941503f248141a890072c49577e44786af0eaa1804aef4ff19fe20d4470c923d1a02341c68496e4a40b221c70c8ff1110e0d4491e8d071a1234aa70cc88f0eaa220c1a88ff1026e042c70c87410d5e4814b4d9223055e34aab70c1371106223c3a091e70d5e1d541a894151b0e362cb7087d508fa04dc441888f0e821abc3aa8351282a4884a42810b1c32465c699936d2df24fec81d5485a82a54c40fc92210a0a361c441888f0e82479c3578351290a578c25994a11b1952165f18ff1160e3efc5648ef71ef254dcadb8e11282a54c40fc8a930faa123c23e8505221a48843ff92811106223c3a091e70d5e307c1a886011ffa4284a429571172237a45408e79248245dc9f7900707d234b492f8c5d18da58ac80591a32c055b86443810b1c32465c69992050c564fecb708d2329de39acaf694e324793fc6441888f0e823fc4aac940729f546a68d48eeb22fd4f46215890d27a1579e91e83512bcd3c1e1018f069b7304dc6dc535f9f7e4d7a8abc08d1a12455a963d2c7111d596e683965aa2ff45fcb9191b09f43223c3a38fa0ac07580c6d854919f7e5242b57d6af11093d8eb2e96031ec53fce25a8ff2abdf387caf7527da4fa223aa02d5ad28093d769ad8f5ca3233efc8c855478252551aab3cfbf2acd50ae09b942aa63f069c98f50519f7e4142b55d6ab297555aeab59672aae755ccae151839c3e2b248c191a6a80719ec33e8f6caa470ec4a9152f195924bc2b96d5371c225cb273eca81208945fe8bf8e7c9c3f387c7df4ef79f7e2b248c191a6a2ff45fcb018ef6a86b50d44485429a8522242868d0d1112159764248890ab37580cacd5723ac065c8a7c3cf871121433e86788909f033e044485287a50e22428b4d1691121549eb019526a3bf580c8ef4f47ac063d1a94dd29b11213ae6b018eb8a327580c8c94fdbac063f6a9a7d603269d349eb018d269d6b580c75a4d9d9b3a2242b13d6032c4d586eb01961aa7cb580c9f25577aaee2242a3ad475112150aeb01942aa82f505c4485187ac06461a9d6d60327594cc699888909f97580c7e54f8b9f16224277ad6031de9450eb019142a283580c8a052318a86224278dc54511214586b019160ab5b1ae444852518ede2242b71c85f1121531642d8890ad571dfc448502b8522375a692cd252055580eb0196ab2d1e5052b55d6ab298a580c18183512dc65aac442960326d22232b71d6e31a55531644283512c065aac15782570606080c146804d03ce08eca6293691119531618194c5026e042c92894152b5a3c6ca1756abac065a3c0df96ab111942be4438499109242bc91887ff22d25972b01c8852c0622329e8c88b012e4f44a01545183f2422ca2882db055e4402b01d603110e223ca3a93210e7a17bc3f68f151dce39d4b0596a3110e20bcb01888f26423c5439e81a70ede126409b913110920d447268545247a54a4044949b051a5304a27820303ce156c974948d1b6a3732b05ce451ca2526a78ac7ed0bde3c543b78499111e20bc89894751092220c690960b28324f9ca3f8f8f096e48dcb8353219526580c447923915923f24a5a8f150ede3ff4b518887093231b460f8b0728ea42f44248add11122e447708ee71106280469095310e823de4850932127ce42940fc9537174e4654adb8e17142e4314ab3828d2df64674540928320c65244ad391db27da39c48d48e05174e2a4c56e908b2cf639fc62e8e532b7245d4ae24e058f923814b4690971f3612dc756839b2e22216c42f83ef20393e6e4478f9b1c0a3f4a773d6031dce07f4a4d4ee7ac063c543b788871dce0a6cb3d8f9b1d263c64a4d4ee7ac063b9ca4f81a72d46221c78a8499111e04dc417913110920d4404494b92936066c6a4944f29f248f472882af03ce50740db81c31b920a34b3395ad2436537ca8191af01b23a1a773c257293553e61a888872c0604dc0d3944f1a92066c78a882f0ede53e424c884929024a3c93f888b2bf2422c146967f2935580eb01888ea5ab55d478456a386a25a8c4469131111e04dc96a8351108e3b9c44293fd110650546b190c1286a07e43b7882f229e22349fe882f2262220ca1a90c1111e358c09b81bd06a2221404b842b2aaa1094214924f2bc239e4443928f1eaa5284aa491eb1f6a123c23e910d0bce154ca2d514fa29e0a6c7c482eb110e44ac9de928f212e51dc1d096bb2dd635a4b89933b02224d1475b8e931e31453e44693fd105e4b543b78ee7282a07e48988883286a43044478d63026e06f41a88885108e453c62e888d27fa20bca0a88831dce44c40de888f25aa4dcc0858887022239e43b7941503f2223c6b18883026e0d444428847111a216c42f88191e0e3c9c98193db1c9a578490196bb25b54dce9b9948f2aba189431992cd2a3155760858887111e4ff46b1888525aa211c446948f2aba3fd4acc555da5aa4ff47fe8c6d183e22348509239142e3b9c0858fed159255748d38a811d9e54dc76f918d172250845f19415214a44c48608eaf174e385cb07947b27ae46a44418a932c2650d45009281160e560c941958923b647147f4917ca29f3b54735947707425aecaa8914f07d2116422b8d9f10c6) (ReplayFast.packedGroup 6 0x221473c94a7038a45348278d21055e526a827d3ad204a1264a4d828d209e0764a4685090a0a5a147238e5528c601a421d8dff2771359644792391592348489b81a7012e04dc1a8914d1d92460c5838a811dba577c70895372b6e580e4478351110a22243f68b8f026e34840d3819702260444779934f1ffa31b473c94a7038a3ad462e914d17ee307c4468be30bde1cf4b018e272add44de44291371aca44540fc813705f60a941a892ef20b23bd2876d0ed1d0a3db288ad11511121fb425a8d65111e44dc17d81ed06720a942db8d21247210c421794b9051a22349b485ef0e7a34d4444888f0e7a17bc3f68d0d1a1e344402296c3201a430cb0a8e4f292643c269acd351cae47f48fc8e3d1c4e4a347f98e731c9239446e79029027603cc7175115911e359489b8889111a17bc3f6873d1cea223c446873d05f60ce48fc8e73213644547c78e4d06a24bbc82c90f89c5f351c1664d359112223c446873d0bde44dc69094b91aca12642db8d351c5e22243f6888f289a44748fc8f8e9c5f38bc68a9369051a07b4a34948921863e74727966c9a6b2224447888d0bde0a3469081ed06720a9477e8e471a6a01a4ad593b304ae4f84a72959f06a258c26b2d137111a35941a881371c82487444291f9096a12642db8eb51c5e2e9c8a2888f1a4252e4218842f26b6164473991f31ca2179c8de907d11121fb4b60971b251a40ec71387ab0f5e49d28a2d41d23f2223c44487ed2e3617bca2b91451c4e39d4b5991eb222a18947ae51379a4252e491e541d942e07e491c8d2129724dfc80a813706a24eb41939631214a527c7eb8c5d183e4f5c25a84990b6e3fb4a0e94572bce44dc86682f305fe061c85b9556a83b0d4469094b9202a2f8c60f921b0bde5074aa98b9126065704b7e8e172c1e4f0a83ecd21297239449818351026e07e49bf9015226e58c483e4d65911e48e469094b9255e0d447eb8ac91c822a4ca5a8eb518ba307c90e93d7110a47e425a90bd093216dc487847d111a2f8c7178ba7142e3544a9b8d6517c6223425a90bd17ee48e460f859b0b4a168c2668a0322763cd43fc87fd21225c126b2cd65085610c4217935b140639442f393152b3646f498192f11a5a2b74a1281b72dde527c0fc937f202a5bf479a82f327855bbe8f9888d17ee223c91c8ac911122e3cb8d928d2dde389c9bb91969acb285c2db88851a422234717890f051a223ca5c8e41243a47e425a8eb518ba307c2cb8d650a7e566c933908b2cfe1ff46a88ba71a422f8c446890f255e2a4c85e8bf7111e48e456485092c2e133c92c8a811fda3cd4b098eab140634b43a08ebf24723484a5c849915923dd4a289317236a43ca75fc8891d7e3d0ab3fcf011f3a59fca2888892e3617bc7f08e7520f5499e50b8d51174e34845f1888d08fa243c14692af152642f424c8bf7111e48e45649267227642dc7b884cf2ada49645408fed15ba3cd4b098eab247e465c5018af328624ddc98b87410aa23e0c7e15705a4b2566a79aca9315023fb479a8eaaa28b515c3d187752c61588681292e528ad3906b478d20a43b223444285b726d248747178e410b6e22147179369142e58848a24e41971e3de4720521d942e4874b828b91221a07e4852888526d212d42db8bf720de2fdc91c908b0ffe2e9cb4b8fd523363fb470b506fa72a3dc45f1949c9c832e9c91c8ac9296a3f246909537231e50848ca8d172d0e48fc56e901b236a46f2717c88f26d247e48f38d1926b643b28a2d239159252d4a9b90a51f922e9c8ca8fed23193dd66878f82a43b44344429369096a16dc69095230a12499c780908b29720a347ce967f28a15c16886888526d212d42db8d212e0a548c28492671e02422ca5c828d1f3a59fca285705910a12d42db8eb517ee55bc5f1949ca8a30d449819450aadf1fb42f784992add4436442888f26d212d424c85b71d6a22242f7873d0fda389cab78bf717c65272ab7d56f1ee21f5423e93950a0a4434a2b87f90ffa5c1287ccef328555a16b4290f8a7872fdc17d82ff235256f49e14e858ce619fc74250ed8cea1a0474256219aa25884767536fa2b64dbc876917e9f07222c0228d0d1a423e0c87c908b243959b672c888f0e7a16dc44584b52cda3dd48a28e73211638bc284928f1eba189488b8e4120de222c9498e25236e1aac761875ea0df41bc93153e1810e4f82a34d46911154e867d194212c022e42741d23915922c1cb478e7ca3b7476c44654939112223c39e84310c424d6ca4985e31d0549de564927727424a0c8f795729b1f363c23e8de2a4db223439e8e650d5e22142f787ed2dba542c825926d28ae1bf4a1e847d0b4a166ca4191531e1137f62ff8ff29cfb39f4442523591120bac91a4e3da3ce47cc7f955238ffe548a6efc8890e7a17bc3f691f91cea51fa69ac28d1a6951eeb48947aa0af528c8044eed9dda415c6ef54b79fd652dca3d4fd79fae355a89ed23d111652e48a151a598ba4fb48d291a998da31747fe91a89e5b2224310941f8bde561a74fce9f1b0e507a879cadd232d49fe443849924fd577e549928122254f8e44385b7272a499c7ae8e48a32f57949409592a40b285c9578f349f07222c0fc8f82a2875b846905333a666450a7f8d6e1111e3674a0256e1910a5b847f89205111e479c44191972bc612cc3ff849527c654c43a086af0eaa))) (q (q (ReplayFast.packedGroup 6 0x22345f18fcb21724f048c4953f1a4244dc1aa8fd72a8e12642c984b529d652e414681b7284a044408993031de6079c8618f6320ce52340bb850d263d551e19e95472036044408990f8a17354fc17f833721713f2e8c484b5111e53ac60f913706aa3f2c09b8d2718ba548c9eb91a927da54fc6908bf7293e0ca44448b8f275a1fb439e85ef0eea5b7c7138e751ee249648fc93ad24722b2454994b515023b7499695371fae4ac4b4393ad055e3d1c979568795ba48fcb43969122ee465a9e0d1372312307c1aa8fcb026e349c62e952327ae46a49f68bf7278235d4ade9259247241945f18ac929d62a4ca5a8a811dba4cb4a9b962f174e58b489b8355026e4f9412c953f064e4eb469b9014ac5b2b7491f96871d56285cb099196ac5f53ac447962f2c594f069e08be3231212d491c8ac929d652d45408edd265a54dc60f913706aa3f2c09b8d2718ba548c9eb91a927da54fc6908bf71fae16242c98d871ec20abc15894b925e64c0c8618e4315ba3a849bf8d1b2c5a48fc7b88b8f262e2e9cb4396109ec33f2ca759189096a44dc2c48d870b264f045f18a811dba4cb460f8355247204dc6938c5d2a464f5c8d493ed2a7e34845fb8ac92c623d840888113030e45847798add2282126491f885327764e5c833807122ae4c0c861964703ce3a8490d8f711c924964b079189226e164cb168ba72a7e1264a7584b50b12361c6908fd7034e223c91c8ac9296a2a0476e932d2a6e548c1aa81371a4e0a34a7b96290e264c5c96490712d0e47a470b92e5283a2e3a7b0c137226e0d54b188fcb29d6462425a85891b0e164c69093c117c62a0476e932d183e48e46938c5d2a464f5c8d493ed152654fc5fb8ac91ec239a492c960f21922b7424c962d247e2e9c50b8fed2c26385c75591971eea2e3a958c775111e4c5c9bb92b12c864a328c4d13706aa34848c48e79298d462691c8ac929d652d45408edd265a54dc58395b7183e44dc1aa8fcb026e349c62e952327ae46a49f68be32312348489b8355026e526c5f19239159253ac54994b515023b749969537160e56dc60f913706aa3f2c09b8d2718ba548c9eb91a927da54fc6908bf727624294a2b8d851b12520450b8ba72d6239f4b098add1d565292a2bd13706aa3f2c09b8d270bde1fb4812945708fa307c62e952327ae46a49f68bf71ee2496489b8355247204dc6938be3159253ac54994b515023b749969537160e56dc85e95b5174e45dc9a553b18bde1fb4812945708fa4ec4447873d17c62e3c7138e751e5a3dc47398ba724b2373c70b91a0a9374eb4157949aa3132e4450b95b51cfa2e9c8c44e69911e39a4ade901f1abe222416b873d0bde4034ac35189ad224622a91d1372a464b147bf94eb226e48e4446953f06aa3484b16949d15ba406c8da92f2a93b2b24a5a8a811dba4cb4a9b8be3247e285ca4e52c5aa46285c4479239159253aca5a8d512a6e56dc70884b5226e218442e90bd2a7e2fdc73e9423258a2e9c3ff8e9e9d4344dc2c484b52a7e141475095e72dd1361e6c38d851b125abab16d53f1f96126425a9137111e218442e890d2c5952765d38ac91f922fdc7f696fb231a3e8ca4e8feb266a5c3274fc88d17c63a7ca4e5523aa7e48e4a7590bd1a422c1ca91941f280653acada5403974e285c962ca8115922a4ca5a95372b6e2fdc73e96132c9234b45f192c4ab6b3f2c3ff8d21034e54fc89b8355293656d415782571cf21264a019626a83f2c1c91c8ac9296a54dcadb8e112846285c74152c5a58a3faaa91d32d15023b72b16d4eb280658b44209522a9d75a3c690514d9112223c0d381371d6a042c8a6965b011e40549d694eb204a223439e941eaa47548c8fc85b7093212d444791e70ffe346489d935d07663e9c35d95a527c61a6438591eb2ba954fe69094b924793f2e4428d2129720ce489b8355054a3f2c12b888d293612d4a9f828d1ba24da469c8339111e44dc1aa82a51f9622346908257293654fc17d886110ba52e409b9193275a58c47ed81f92df934e669c8d03027616dc8ef95a3275a47f42848f011f3a369c6d08e9d271648ea8fed1fd054a374419c888f1f96223417d8257276654e46e7888903f25bf2a9fcd21297248f27edc88d111e3f2c9d988890bde1cf47ed86210fda373ca9f92630ea6198c932847d0cc251747058deb0b665b6a89bcd21111e44dc09b8ec906a244f49a78eb9111a4ecc12c9303247a50fc84d971ca27b48e45648a811dba469c76f9137160e348489e8b8f1dc2285c044968f1d063fb4b01513da47234845648a811dba469c76f8885226e0d447648137034e2c1c446913d03f2285ca4d828d01125a3c7418fed03ce513c6a48e9109325234a1190ed0a122e9cacd4f759eea4c5aacdd137160e48e45648a811dba469c442932d2a6e56dc5f1888d1d6a31745fb8c1f1d5652dcacd9259231255bc5c84ec99d923484a5c923c9d93223c91c8ac91a4244dc0d38097026e0d448a68ec923062c1c0cb8e7915023b74aef8e112a6e56dca11811302223bcc9a78885294e071475a8c5d17ee307c6b28d210406526a6b2cd651cae50c44468be32ca23484157949aaca3458456e949b051a12640f3948d0a123dc4a4e8a172df646ecb28950924b2566a6b2d1371a4235940f3949a9acb35944478d21226e0d4409b8097034e065c08981111de6) (ReplayFast.packedGroup 6 0x513c3f6888d0e7a17bc71391370d5e363c7e5835125b250540d38885026e513ca5381c5032e044c44685ef25d61fb480a80611bc658826c7cd8f0932221496c87ed111e223439e85ef1c4e44dc357941523d24b3c80588391e124e54a6887fd1cf5363eb108d8b1e1258c4a854d8b9b16363ab53d2d90112505296ccfcb25b25a9c0898d051a0604dc1a8943ead4f4b64441835102265a9c6b591f7226d35ae96c811306a2220cb53888f226e4b64441835102264cbc72588850fda04dc7228d6b1ad24e442639167111935ae89b92d9111e220c99795e302260a943ba8351110a220c1d3888f0e8e1fb409b91371daa4edc7b3847d10a25c42b53c8850fda04dc23b9390a5b3223c89b92d911064cbcb538d6b1e5e39e4085953103f25b7496c8f2f021654c40fc8e791ad65a9c44287ed111e125423b91dd1ac644dc72491eb0bf23a6cb3d88510f995b76af196dd054a4054726947f2292223c4419137265e578c4468d6324fa1bdcb8856dd911e220c89b932f2bc6042ca988e79110a0e9c3a387ed111a358c2f796dd1e0e4c0c726947f1f1e49f48a491ff0caa0a4472491eb1f3a384c42892b726895b7644791372dba22341a88e9911064cbcaf18747110a1fb47d08d3320f2459c1f487570ea216a46c68fd12e162272797d2d906a2221444183a70fda04dc79784771daa3d9a797d6a725b20d4489b888f265e221444183a70e8e1fb409b95e31e5e0a9480a8e4d248251fc7c78d6923fe3b547e393b71fde536a797d2d9226e47de1a8888f1d32220c99795e3026e47da9c8c885074e3b547b34d6bad4e4b641a89137111e4cbc4428883074e1fb4aba8d6b096e39e492095e32722393444590151b26420ab53d2d9111e44dc1a887751d32220c99787732bc604dc8fbc88d111e58c4a8591f70dd60fa4b5352d986a222342f7888f0e7a44dc357813725b2018496790152c614b660448fcb026e22143f681a7111a17bcb1092d909323f2c79781c5034e221409b944f25d622346f193ad111a223c39e91370d5e069c44290251b9e412c8fb928f233244ecb6b934c9de704444468ef32419588691c8161215658826f1d13710a21264447932f0e7a1abc44287ed026e48e43ba829b054a4054a7a8e4d1bc63b1c23b815d1c8a3e3c8128dcf2a7236ccb374de3a26e214424c88850fda47746f1927b1dad3f2e4468885096a1fb47e5888f0e7a44dc3578edf121a580487e86352aea18bc430885d2dba57cc28585090a0e3cc47a895d71b96402aaf9c88f0e7a44dc3578edf121a580487e8627110a57cc0978eb5096a49b48128fcb0c6a1fb497a90eb0b463b1c4418e65264958064478edf10ba3ad489b9601111622149b487ed096a5b747e581f905223c4487391372c02222c76f83551f9607e4926821528d1439e9368885096a44dc2c4858d21ce3c0424c88510f0a1e3c98454b7a96e525276fceb5111e48e45648a811dba469c89b9601111622149b48a93217a444ca9b8edf0fda12d4b6e8be3174e1cf43578fcb142e3fb48c693a1278a40ac89b888f110a1fb47e5873d0d5e10bc88b913717c6223c91c8a17110a42f4b008ba70856280c445936911064abc79a8a811fda3ad45648edd234e3b7c54991132a6e46349d094b7292a1fb43578fcb0e4e3c7472b96e926764f4278ec88f226e5b7444287ed278a3c44b008be32472285c85e8ba70856280c445936911064abc79a8a811fda3ad45648edd234e3b7c54991132a6e46349d094b7292a3f2c393842f086212d478e9137111e1d443ab96dd264644dc44788850e4e1d443ab842f08621fb425a96dd0bde1cf4b64948309aa38b432a53238ff24c8a78ecf1d110a5804445936903f2160c8a38f9d20253c76b6490e6a22f445c78e8f8f08ee3d9c2c28d82a05740ac6e08dd7259a18d43128f1125ea43ac99d85a308ee220c5018e45255e3cd4a5b949511160bec1528e4d1f9607e489b93cb080a0d4498090db21965b529e2c88f0b4a4f12b64d137111e221423b87570fda17bc35796c92a161e1437a92f8a92b3f2c60f8c5d2929399644287ed096a44dc4478e652dba17bc39e86af1f9647a4967922f201620e437e90b32876166ca418fd10ff2397cb85864525a952569eb91a9292a4fb2af9d1372be647e27e5c88f226e22147e58ddf111947e644791f928fd3f2ea0a8e4d1f9604bc1a891bd1a0a342c15791609f9757cc89b5495a26e52547e5888f17222e3c39e8eab1f1a1dd4157935b121a3dfc2c4858d0b2a221489b849910a24f9ca1e93b729824e5a9adc88f226e580439e86af09324d6c8fc8884a6b7222c89b888f265e4d6c6e090bf1f1e576472694509d5744dc75592391592285c73e4fcb9f9644dcb128ba69f97385c7e5960ea92b5254b12888aa92b476ca4a90a52b12442c89b94b926fe40547c68b91250658945d3510bad3a220aa4aca9324724a04b4e888314064812b4ec88f247a44dc9f481370d5e16dc42895592d3a1dd4a4a8259297201ac8858d630dda4d14b7591eaa92b0abc3ba913710a2589424c901528a2392ca4a8dfd11095a76447874103f20d4409b91370d5e58c4b4e88852dd654d42d18e0d21693f2e89b90a52c4a222a91ed531297248f2a60d4b923793e364478351026e44dcb00888b2d3a58c49364eabad223aac7c68b90a26f221489b8d212982)) (q (ReplayFast.packedGroup 6 0xbf408590d506aa4a9484190872d1543564478d21264e494478b9415110643546bd8f1b219e452a93bcadd183e285c7df8ffd282a280454995312e1e49dc62e936322fe5b2c8ad9441203255928bbcc1f27da3efc5648d21111e4c9c50b8f2b1ffa505444194d5250645dc56e9281025206f46b6888f1a424bb4993941511064d7c1aa97011af63c6c867914a9adb221ca9890a52e1e562462e936322fe5b2c8ad94412aca35b4b7194c5110a45b45148d1d2dc212646908883111a50d49fa914320c135b66909383111945de447941522ee2a4c17e8d6d1a42223c99392511e2e4354a068d9d273a18a47c5540d9526452ca0a5177983e4fb45409176a0b32e9c6908ff11119546e540951aa0a3505485294a323b62f8cac45329a73a18a4994551b9e565354a8d9050a5cf0bf46b69414a6bf042c17e941526be07e49734d6d86aa35b49af92a503f20254049810b20b25032766d14b282945de7fe941522ee3b348bf96cb22b63174b878d21111e4c9c4458dbd26be3cfc1aa93989b7b223c6b68dbca2ef307c9408a0122ee3caca6a8a171f7e2b24a0a9593237655cca20949129a536f69288d211e2e36f4441888f2d56433a78bd6e11e2d42beb7090af112145b6b70916d11214e76b70939d11214b1eb7092c69ae35b846b85429adc250a2868d6e121a15976b70965c9db75b8476d518badc2462ab3bd6e12ced5016b7094049f2f5b847cb524badc2492c4484f87adc23e1a867d6e1219d48a6b709228ae035b84b804dbdadc236f26bdd6e11af545a6b709168a6535b849945037adc240dc448529badc24a6ab55d6e12d554bb6b7092ec9b3b5b846ce50d3adc2434a9c1d6e1270555deb709576a9635b84a588890a8eb5b84a3a52d7adc24fd2a16d6e12859505eb709416a61b5b849865331adc24cc294ad6e125294136b70904ca0435b848104f8badc23e2a993d6e1264d48c6b7092309e375b8478d55adadc256b296ed6e125b94946b709250a7ff5b849ff4d41adc235044484f1fadc23c7a86bd6e121ad4356b7090d4adc75b84b7154c5adc253126b6d6e11ad93cfea98810b282a0bf479f4dbb827204a42ad4df791064cec442928f096e37da795ca17111e3efc5648f2b1f7e2b246dd96e111064b5c8e58a29144e4eac8f58d211f7e2b249288f17282a221454090e1217a34b4b09849925da51d454994c906aa5c0478d8553219e51ac8a59710a9935b8409481c7021612649288d21299202d405b944b11164d7c30092869b772b74870923e9e572a5479592811b7634b2a25d6e124a2348478b941503f2512c9738d58a4935b840858d211e2e50548268ff127fe0d5444592492609450e2a9946aa5af3efc5648a0115024b5ab70d6e1111945e6a6a903d22f15b86b70888b228644dcb478886adc35b8489b888726d22212b70d137110e5b84a0a8351229a2212b70c351026e44dc44396e125d6355c0fc8db8adc3223489b88871a425b84085888b06063e540498095202a420a89bd137240a22347e5968f2dc13f2e4468885240a3f2c4449137111653b49b4826904ca3e5404a8093285548169028a1724722b247e48fcb172252d49788f792a6e463c4449531214a3fb4a1090a09fdb48e47f65205a40a3f2c97888892a6207e41a89006a40b4814978953103da0bec152888d228634941a881112c35481650b923915923f247e58b91296a4bc47bc9537231e2224a9890a51fda5084850d137111a2f8c8509143174e48147e58b9128f6307c9028fcb17224a0cac4969123b64fb47388eb523514bc6540888d25e244dcb1293e924794bc69028fcb17224bc45d3928311164e3c91c8ac9152652d450b8d512a6e584cb1292811a5a5ae49ee8889214a528c8048351026e2c1ca4a829b230d52565f19494a5e322145409625226e4fa491e962517c648147e58b9124722b2454994b5142e3544a9b92812c264bc4b4893bf284222345838351296e549c89b888f23ce481c89b888f0ffe3e42b12ca172c4a349a804d0091119349e91c8ac9296a3544a9b95b71a4e022491e4d2786a2222c7e58889026e2e4490293dd214a2e9c94194a3277e508460f888d17c6415cac491db27da39c469391a8ac4b022491e9625226d4816442888d217a48e49028a171502411456e8e83142e2a04767888f24722b248228add247e3f2c4449501111607e489b88510e821abc1a890bd096a4da4b758a932df64644af2927126ee4c5c8f585f92d0a4fcc8cc8d8c9d072c1c7419050a40b220c501968f15262a049025501942e44dc44796e12a023a0caac8e3ca08b44dc82292d9011248f4b125045837a2a041a88a171f96222491c8ac9111607e4822888f1f96222444591370d5e4da46e8969ca08b2c1c82283030216470479292249ba30d44446888f0e82221425a812f226e0a9419d8dd1266548f609b83511f962224b47923d26fe52e480a93ad064e07e489b934f1d7235bc17d8ef504ba4c0c91595c1221d4b6689b96e111194fa69f48b069f973f2c1a892d9282a069c44281372d4e065c089888d0bde223c39e91370d5e1fb4b1092d91f96223c442941506a204dcb5392eb1b1e069ca5381c5289e1fb40cb8113111a1cf42f78e27226e1abc6c581671e123bcca855621ac42018496790152c61363e7e592d9282a069c09b94a7038a223c1a892eb110a) (q (ReplayFast.packedGroup 6 0x4ffc60f86390c7e221c04495ad034e5974a34828d18da12647fe8ded1e9a36cc8dd80bd1c9255acac88e872c723e5a9f7cfbf21a6223c6b880891e2e4fbc14b8f051cf2596a782cfbf1cea221c4468089034e3c146a4813920793c169f788851e0a39344428d191cea1a5434792991c92434c68c863f2b5a55dab2dd65b27e1393668c90d311160914a344f059f7e02248698d190c7e39d44438e4b2b5a069c0fe81f924d2222c6a486950d1e4a64abb8e48a7df3efc044888f1ae23c5c86988851cea221c72581a727de07f40fc8f0524d2222c7268d49289e42ba9f7cfbf1cea221c24c888f1ae2434c68c86390c8a190c31f8e4b111a0224ad68e1f034e59749f78e7927fe4a6c94a92512aea41ac09c8d49294e42ac6d9927b1c9239b46e48dc29a33494468c8fbf24a2434c72c8885111e3e3c310888d0e7a35c473a8887011256b470f81a7027248c478d8d49294e45a414b85ef25361fb4704942d2156591432a910906aa0e7c94480d91dfa02fc05d92f71f16474c1418d4d1c0e4cc268cd65d111a56b49ff90d6a2d3221c8b483b31a3139669288fbf111e4a6c44685ef1f1e188486980892b5a069c4428e091d0e3bf472c94bc9f1f3efc4478e75110e434c44680892cba222c0fc92fd209a12647c7925101a602fc05e963c9f1f3efc9188f1b1f1e069c94d8e871c122212826c88d2b5a597494a53ef9f7e35c4b2d90bb27dd4bf67df888f1ae2223404481a7294e04e4ad6965d252939d67df8089021606fc4478d711f8940f6ad6965d252937b670f8ac915ba37b2869c885142e434c81e888f111222342f793ff0e7a56b4b2e87ed1cea4bf47c59294a1a7223c869904d111a35447df8e1f11124a6c2f793ff06aa221c39e80892b5a069cb2e88850fda39d494a81391f163524a2790ab25fa389c6c54d51911e434c444888d0bde221c39e95ad2cba354444294752d7a3c6c94a4d5198ba223c6b88b071c3e2b248698a93296a35446b395b7171e2b7491f94d527ba3f247709421183e50e48dd90772a5640249eb8df523b64fb49b78fbf140635c4583888d255e387c564928115ba2a0474a8be32c0937d65c78be31be94136447888d2cba4132869cfbf111e35c4044810b037e3f12725c88d1f7e223c0898e4b011256b40d3965d21a64c3409c9294a1a74ffcad690d31b02434278bcfbf034e04cc08881969c6b56b471a4fc59f7e56b40d3819f1f8a0d5471a4d2182724c32ad6c88f2b5a22326b8cd71111952f63f6888d27fe1cf46f894bd2aee39227a2cfbf06920cbc7a24fbf942e3efc56492511a423c5ca0a8a0111063b3c9768b0725024a944438a932a6207e45409037264e4d1474985f91dee56e4b3a4ef7a5da3b3c5838fbf1a422b2477b92a51ef254dcadb88871e5638eca0a9531214a50bc5c89037174e4a0ca518e11284658d49c1835518da307c98c95a7231556e6adc9061047a364ca385327a5da4a047678b071f7e34845648ef714024a947bc95372b6e221c7958a93150238eca0a9531214a50bc5c89037174e4a0ca518e11284658d4442888f27065314b718355264e307c50b88830fa61f54719931326322234ad393ff25ae1d048ed8139234a1e343ca87932c72595c94783a11cce43a473c8ed4a06f3b3c69092a5110e180481b542fa85e39e408994f5254a54c469093831e0e223aa7ad269110622141d392a5110e1fb4aba8d211d9e3c5c92894f5111e1d1c997932728ea578c6f7933b1c8a220c44283a7254a221c6908ecf1e2e4944a7a87ed111e1d1c99794752bc637bc2d4849927065314b7194152a6207e4993862729ae43f47ce82910ea23f446ac4e459c8a505cb708f80a82f3e2ca0b8db521965c4478f94b11d8e4772a17cd21285e04e496b888ca85f22143f68883074e4a944438d211d9e3c5c92894f5111e1d1c9979383298a5b8c1aa92ed285e3b547b3847708fa578c9ba93b7225e34746fb971120025c2c22c84571e3e4b74a1453839a424e0c4464f2ba54a2a4c9769281160e285c7958fbf159245e2952cd21254a4e0c44652a59a42505495281f911163fc444652a586aa4bb40858883110a4a9404a951b24d23b54049941529fe34ac04b888f298a5b8c9288d21111a358c7f893ff0e8247c4924888b26725544b5d92230bce0fa49208d3f26c1546e4478d21111a3c1c7f8888aa5db223c9768d209d9f223c69088831d9e2e44a8d8ecf172234844478883258e4b9c7c38ecca58f0beca0a81f91d9e2e4444788830e8e3484997932724a23c5c44392c709320d5444294752bc63f9cb5690831d9e2e44690888f264e220c9978887282a4b1c1aa888528ea578c7f396ad05f607e43a382c328e208546a092d31c9a39e47228f8f29ae43f47ce82912e31420e9809083263a3f8c9818e4d1c8a3e3cb2994d6aa37222ca9892e71f0d594e87e8f9d2ca55ab617d941503f20a9c0f493011fc651c2767cd21111e3b3c9768b069d9f3efc5648ef71d9e54dc60f96ad282a3b84a8d917720b24a0c8ca8d211fe222328cac88b214a4654adb8e1720a258d4b3c4ecf942e2a047675635a94640228bbd0591e563efc5648ef722ee58d4690888f264e4944a0a92e72296367499456359ef254c4a9b95b71c2e414494196352acd45de5f18c1f27da223c6909415110645dc81e94311ef6345c7d792ed24ee) (ReplayFast.packedGroup 5 0x4478fbf1f8a35c4b584fc5911e3f1444495ad2cba392c31386251f164a544464e4b9f8a2224446873d1c96395cad688850fda4ffa7e2c88d1c9635c47e28add1c3e2b245839431280a46ec50b96faa80b56b4b2e940502724a52a02cfbf1c96501444593610112069c6a48d71294e2b7470f8ac928623b447e294b51f822c1cadb918d1f462e9c4428a811dba4cb491f94d52c925644ab595b303f2350c5f19573183e49446908e79214a31b417d970f28d207b49c790d90422085c94d80b0a14b5974ad6888b214a415c810835524a259dc8c58c5d26320bacb8782b50e7a4d34abb927ea80b50144464d43911a50147df8e1f1c9650c46a18d71160e2234ad681a72cba3c6c7df888d1c960224ad68e1f034e59740779251252a348409c81131a8a351c030929b260642ec44481db05d60afa78dd29502723c6c6a288852536492c60f938e9a8735c47e25361910e4d840df810b009a350c7d453ff91124ffc2f7964c9c973efc4478d711c96042c76d8e351e91392e4468e4b280a223a725cfbf1c96434ca1682eb1cea222c0fc92351dfa3c5c09a92692176076c8448fbf110e0224b2e9301045608b424c8ddb1b7601c40664f179e2e0d5444695ad2cba408278bcfbf1c96434ca16888f1ae202240d394a70386222c0fc8e7505d63c5c7a28fbf1cea392c869942d111e35c404481a71e2e529c0e1888b03f20bac45782831dda57bc8474f459e8a3bb4af790889ddb3efc70f81a71dd950b6447942d1a5e2232a02d5ad2cba4a5409c94049a5f56b4b2e940502724a52a02cfbf1ae23f144438089034e3524ad6965d204250143ff83551a5e57d2a16cfbf1116434c0fc888d27fe0224ad681a72cba223c6b888851f8a221ca168e7921ae39d44478d71160e2234869888b1f8a307c121823d2a5e4e3a86bd25121ae434c44581f928d1435e86b9229027212646a494a7051a3d3402295f9216e4a3c8458e5528c14e3e7df8c5d174e222c9c790a51722387c5648a811dba469c442932d1ace56dc70b8add247e5354941905727ae528c5f18a172b125bec8ed91bb27da4c64b02936ea85b3efc447888d01124944690cfbf27fe56b40d3965d21ae3484a164fc59f7e022408581bf1f8939d6869888d1cea346497e888d2b5a59749f7835520414bf697e86390c5e1a3c442888f2b5a4944a5e52fda5fa413409c92511f7e221444793ff18ba18e432188870112069ca168df10f4e0d54710944f1f7e2e9c4478d71160e387c5648a93296a4a045408edd2226359cadb8add247e50b4a6296e3213e5354b24972d038a222c12281f92536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000000000008000004000000000000800049000000820100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000000000008000004000000000000800049000000820100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000000000008000004000000000000800049000000820100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 59, 84, 87, 90, 107, 158, 183, 229, 231, 234] 0x4a000000000008000004000000000000800049000000820100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
