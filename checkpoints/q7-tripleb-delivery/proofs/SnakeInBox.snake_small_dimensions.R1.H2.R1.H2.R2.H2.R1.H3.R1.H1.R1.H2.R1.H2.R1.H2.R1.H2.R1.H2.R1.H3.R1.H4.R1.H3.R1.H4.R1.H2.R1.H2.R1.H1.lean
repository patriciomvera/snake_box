import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ca1d432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x112a23)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1298a2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e003fe)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1b43582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc05792f0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0x1a22c448889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf85e925a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10fe18268)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce39471863)) (.fork (leaf 0xd219c32849) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xf05d9256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16629c51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121df)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xecdd2254)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61d439863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd2d9e33a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2644a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf025c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3345688d)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x111e1c436)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21c434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbc5712e0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf45e1258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xea1cc32835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12581a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10d613266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcb58f240)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x13225c4a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x108159) (leaf 0x101dfc260)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043c871) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe65c5250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11762744c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb155b2b4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11e88c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12e8ac)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110e1a432)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb956b236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc78881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1338b6)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe45c1380)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17e2ec578ab)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13683c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x109145) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10960b414)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f88e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe25bd24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11d80a)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12d82a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10e615266)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x102dfe3fa)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122894)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1318b2)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xde1ac3184b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc157b2f4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf95eb25a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc71873)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x110619430)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xff5f73ec)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc568ab)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x10c163) (leaf 0x11562326a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ce19c31847) (leaf 0x139842))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102145) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ee39c71867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e434859) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f88f)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1358ba)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xbd5732e4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10de14266)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21bc35867) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121812)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c678c7)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11862926c)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb255d2b8)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c437831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c336)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16626c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfb5ef25c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11161b434)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239452865)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba56d236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023fc60881)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12c8a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ce12266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x111197) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043e879) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1288a0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x116e2626c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023f4768bd)) (.fork (leaf 0x19a2b44888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12b826)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f821) (leaf 0x154878))) (.fork (.fork (leaf 0x10915d) (leaf 0x109e0c416)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xe21b43582d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x102a03) (leaf 0x148689510))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe2dbe37a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f636c5d89b)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0xde1b435863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbf57723a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21dc39857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10aa13) (leaf 0x134838)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9611421803) (leaf 0xce595242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff3fc)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc838e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe95cb252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x122814)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x131832)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c71867)) (.fork (leaf 0xda1ac3184b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x340580a012223846010) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110619268)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xd219c32829) (leaf 0x13a844))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2444788b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x104151) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x124818)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10ae0e264)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x10a163) (leaf 0x114e22442)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1181df)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c53867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4581300)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfbdf03de)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43b859) (leaf 0x146685286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe05b9370)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2bc4f88f)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13583a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbcd722e2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x20238460881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12589a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10d613424)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10216d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcbd9031e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe65c5388)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3946a8c5)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x117e2826c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeb5cf252)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c437869) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xd618c2582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x16625c49883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b268)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023fc70881)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d439835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10c611266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21b43282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x110197) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1005f93f0)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043f841) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1368bc)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x19a2344580d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeedd63aa)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3345686d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x109e0c264)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc658523e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f82e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe2dbe24e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10e615428)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1035ff260)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1a233c668cb)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea5cd252)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23a473869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105603262)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xde1ac3182b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e80c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x13625449883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12e82c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63cc69873)) (.fork (leaf 0xee1cc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12689c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110e1a268)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639471863)) (.fork (leaf 0xe21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc7e881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c678af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19222424809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf825e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2ec568ab)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x115623444)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d5254)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x103145) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x11f80e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e434839) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12789e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11361f26a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d21e434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbdd742e6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x85)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xf21d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x10de14426)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x121892)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x102dfe260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x20220438841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe75c7250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a8a4)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd259d338)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1941a825)) (.fork (leaf 0x13e26c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c638a7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef3dc)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21a432829) (leaf 0x126645274))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xbbd702de)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023e460881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf3de0258)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1d439835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x107147) (leaf 0xd9dac248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ce12422)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1942682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117197) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1308b0)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe5dc4250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba354668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11762726c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44680d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10a60d264)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe35bf24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394568a5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x114621440)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xde1b43584b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbfd782ee)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf7de825a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1348b8)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e00260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2460d4f999e9230627a3cf47166d3e5e7a38b349f2b3d1c5994f939e8e2cc27c8cf47165d3cc67988b289f1f3cc45934f8d9e622c927c5cf3116453e267988b209e6b3cd45854f879e6a2c227c2cf35160d3e0e79a8b049f033cd45814f7f9e662ab27becf3315553dee7998aa89ef33ccc5534f779e7e2a2a79ccf3914f53dd679c8a789e773cec5364f2f9e7629aa7a1ca5d1e863cbc5274f739e86292a7b8c93b0ad13dbe49d85669edb24dc2ac4f6b92720ab27b4c93900a93d9e47e86e710d13d9604383b301e13d8e16484569ec31d9c3b783ab07093d7e30c89d70c2d3d762c389170d3d3d6e1948f009eb3121c7abc5bf0c2d3d564a2847d05520bf27a9c61d0b62181a7a8c5990b36255a7a7c6d310f21bd27a6cc33186a3d2e37482ab12893d2660a8f0f182d3cae7838f258ea61d5c4ab4f278f8e0e641c54df581e237d407b4f3595fe3c345804f31963a170c58f4f2d961a26345874f2996722cec79bc1690bb624fa7a3cb2b1e2a2cb279ec0e315ad3d167a28ae715ae3cf47a28f411e662b9c7a38a9d155a2afc7a28ae9158e2b4279ecab1130a2aca7a3cad7152625dc54a4f459e8a3d1c7998aaf1e822a8479e8a911e722a0479b8f291e5a3cc479a8f271e4a37346e58a109e4b3c9450f4f279e4e28b279acf35146d3cc67988a449e5b3cb452a4f299e52299279bcf3714e53d1e7998f411e7e3ce479d8ac3158a2ac45598aad153a2a7c5498a8d14f629b47a38f2f1e5629345278a49147a3a6c51d4f4794ba03a452b4f45958e2b527a1cf4314723c2451d4f439e5628f2799caa31e262a927a0cf3f1e7a2a3a79fcf3f1e823ccc7978f2b14be298452c8a4d149e292451e8e9914753d0679d8a6e9e7f3ce453e4f3d9e7a3cec79b8a709e7b3ce453f4f3b94ce3c445344f3994ea3c2c53b4f379e523ccc5314f299e5a3ca45294f2d9e623cb45214f319e6a3cc451a4f359e6a3cdc6e58dc9141d3cde7928a1c9e6b3c9c5154f339e523cbc5284f299e5a3ca45204f2d9e623cb45194f319e623ccc6e48dc714193cce7928a1a9e633c9c5144f2f9e523cac51f4f299e5a3ca45184f2d9e5a3cbc6e38dc514153cbe7928a189e5b3c9c5134f2b9e5228bc7958f2d1b8637045034f2d9e4a2852795cf2714453ca67948f2b1b8a370c5044f2b9e4a285a794ca251e4f24e45104f25926a284a791c009139e002a790c009139a002a78fc0091396002a78ec0091392002a78dc0091382002a78cc009135a002a78bc00512ce001a78ac00512ca001a789c00512c6001a788c00512c2001a787c00112be000a786c00112ba000a785c00112b6000a784c00112b2000a783c93b126e254a782c939126a2542781c9371276253a780c9351272253277fc00b1266002277ec00b1262002277dc00b125e002277cc00b125a002277bc00b1256002277ac00b12520022779c00b124e0022778c92300153bbe490800a9ddb24740054eeb9236002a774c90700153b9e482800a9dcb240c0054ee3915e002a770c81700153b7e40a800a9dbb1bcc0034edb8de2001a76cc6ef000d3b5e37680069dab1bac0034ed38d82002a768c5d1000d3b3e2e780069d9b17340034ecb8b96001a764c5c9000d3b1e2e380069d8b17140034ec38b42000a760c59f00053afe2bd80069d7b15e40034ebb8aee001a75cc575000d3ade2b980069d6b15c40034eb38a9a000a758c54b00053abe2a480029d5b151c0014eab8a8a000a754c541000d3a9e29f80069d4b14f40034ea38a76001a750c539000d3a7e29b80069d3b14d40034e9b8a26000a74cc51100053a5e003850f00093a56003850d00093a4e003850b00093a46003850900093a3e003850700093a36003850500093a2e001850300013a26001850100013a1e00184ff00013a1600184fd00013a0e00184fb00013a0600184f9000139fe00484f7001539f600484f5001539ee00484f3001539e600484f1001539de00484ef001539d600484ed001539ce00484eb001539c600484e9001539be27280089cdb138c0044e6b89b20022734c4d70011399e26a80089ccb134c0044e63891e0022730c48d0011397e24580089cbb0f040044e5b877e002272cc2c10009395e15f80049cab0af40024e5385760012728c2b90009393e15b80049c9b0ad40024e4b85660012724c2b10009391e14380009c8b0a140004e4385060002720c281000138fe13f80009c7b09f40004e3b84f6000271cc277001138de13a80089c6b09cc0044e3382b60012718c159000938be0ab80049c5b05540024e2b82a60012714c1510009389e0a780049c4b05340024e2382960012710c1490009387e08f80009c3b04740004e1b8236000270cc1190001385e08b80009c2b04540004e1381320012708c0970009383e04a80049c1b024c0024e0b81220012704c08f0009381e04680049c0b022c0024e0380d60002700c067000937fe03280049bfb018c0024dfb80c200126fcc05f000937de02e80049beb016c0024df380b200126f8c02d000137be01580009bdb00a40004deb804e00026f4c0250001379e0028023000d37960028021000d378e002801f000d3786002801d000d377e002801b000d37760028019000d376e00080170005376600080150005375e00080130005375600080110005374e000800f00053746000800d0005) (ReplayFast.packedGroup 6 0x251279acf090a293fbe09c8fef127d3cc63b487651e053d1e07a897501f53cb6643831f191144d689a8f2d1e8e3cc47c38b1b1e6a3dfc7be8f451e7e3d047998afb15d62bf45588ac71e7a2ac45758a83017e24f279eca8b153e3cf45588aeb01c22a4a79ecaad15362aac5608ad11e7a2b8a7becf7d15762b1c5674f7f958e3dfc5688ae51e8a2bf2796d125168944d65ac8b57226a2d1c7968b48a26b3e1c58b8f8f1f2e3cee8928b429f0f3e1c79d8f3915ca44d47bf8ad29e772be479c8adf15ae2bdc576898715d53ce689a8ac7159d44de7bd8ab6a26b3dec7be8abc9ef73dec89a91371e723cec8998f42a26f3ca45445135a2422a62899ca57213e2962898cc071e323022897cc411e2e310a896cc4f225a313c16e8c50a25b251437e8c50a25734241dc8d06a25344a44a48d65112e358a894cd6308ca3592848d0911b1e43bc6c65091a122252a7bbcdaf1e4236c2893cdb71e4636e27bfcf7d15823dfc8908f4115393df67be91271e523dda893d12115353ca6541893d00ea2a12892cb39224a2ce479489430bc22cea892c93f02da2cea891c20b1281448654980891529447e6408c95192e321c6448c7b137631c288ecf131e09446e15282d7051144664a5876721b9445e36a8792a22b16fc30a51138da21ca2888c7ed0fd6255a887cd4b08623532886c7491e0d442e4a385570f82441a884c5c30112082a754c6131d8a3aa47835107928e44044ff8790a20b252441a89f3106d440e87e8663201d44063c48946a1ff06f44aa4ec58c1e3b1430950fd8cce19ac7e550fb928242d487cc07f1e0943de66b8cd90f7e251a87ac1bb02fd43ce4a588cd13fe23527adc3251eb543c610a89409ec711f47b150ef896643b68708948a1d712844a550e9928a3e8c78280471fe9439e1a88e4d06ad4396301893ea1c7013417e4f379e6e17844a150e191ce12d44a550df8392072c78050dd91c6206c46b50db81720e2286cc95504be085c10850d7927e058c49f8131034a061a86ac219026207da869c145041543460e5806ca19f08640e4812503ed43364a2873110c21842865c94908c60f2c20350c98842108c78250c7814e02ac78050c587ba0f6c78050c388ba119c4aa50c18ea21d6c78350bf928e1b5c3f1876711c642ea85ec23b048626ac34f50bb8f16251a85cc831129142de10c8212a16b082c1088e252167086c78250b1914e183a857cd4b10fa3532856cfbd06a642ae3dd87c11e0d42a67de8790a14f18b44ab50a583e225c40fa50a388aa26e422750a18fe21ffc4ab509f80a614cc4a2509d85460d9c1a9501f8992407a7d4cfa9089d426e7d4844ca13318fc31e8956a12f388c7824ff78efa3fda84ac6ff1e05424e6ca84d11b2d42466c68d8f11d6251a847c61713a61852846c87f1106255a845c031127942261808944a07b200c81e508796e62e22842cbbd043e2efa841c5d51fb1420640087dca0ff1b2c3c8507d9286175c34e507b87a611f422650798f26251a83bc8ab20c93b067578ec11e0541d61e48ffea0e71b9c4539006a0e30f4c23f844ca0df08ec4a1506d896e07d2835c43712a941a62ee90678b5a168a81ec6bd2079419622689c308a13d662428f58a0c735dc78e8d78a0c3269411d505f8b5a3c0a82ecd4b1a9a22244458f06a0b709ac07d50599e0e415e3688792a0ab25cc07a505391a227b446b5051995632fa827cd131e363452821cd992085413636b8948a0972004824c3270709411e1e9849aa08b1224157501ba036368a821d01b1b41410643b887512ad40fe40683b512893f862ea85c11fc140f64888924a07723ec47a8956a0530f148145039894a268c24d5037928608f44d08ffaa06b1b5c4a35033922623ec35d8924a06321ac502886ea0173aec8058f06a05f16cc783502d839a1282805d00b1db61c7a815c6430b4540a64a584c71ffd402e75d900aa04f175c357861f0c2d409630f862312ad408e6a584251a99408639d89d70e71407e0e684a6a03b1c844fd871ea037367478f8d9ea033193c3268f02a02f1a5c4f6869ca02b26f41c35013912a226c4a483c9089d404630789e50c21403e3a0874312ad403649f860113ca17fa7ffc94b039a3ffa805ced91e0d402676e8f06a00f251439989fb0e61401644a889b1fce2522801c6d711c620c2800c23d12853efe7df89469fff12c42514ffd9f9a3d9a7fdc23912853fe635a86969fef1dec7814ff5928a3fcc4d983009fe70c144a24ff19e3e136a7f7c13b0b7225227f6c3c9079e3d9c4a54feb893e252a7f4c6f70d961c827f3c3c308a53f9616582c51e013f8e49f851d0c4218227f0cf0d0c9616ac2d14fdf91d2233a7eec6370c7a3ef27edc9430492075411f4fd98b82183a7ebc5d51f753f5648588e11132247a7e9cf231222228c47d89249fa319847e54fcf8e6a27dc39c4fcd905220ac7814fcb8e8a1cfc7834fc991fa252a7e3c3d31f8b131c24d4fbd8f563ef27e1c7e50fbe255a7e0c333066a3c027dfcfa50f1e3ef63d78f069f77170441585a29f7318644f186129f6f03fc0808f049f6b26a432f4fb38992126a7d8c6d510f220ca7d7c75f0ec63c0a7d6c49b1f570cbc1968f009f530f3c41389489f4f1cdc4a24fa5928e1e2c76c878e9f470c2c1888f049f4336fc6e74f499e9230827cfcf49183d3e767a48c1c9f37)) (q (ReplayFast.packedGroup 6 0x3e5c7c78f851f0e2c6293acf9316a949ce7c98b529f4336a47d0501b9b36406a848cd8b212149c66c49090a2d7361c8b5526f9b0a45aa831cd6120c544ae6af9062a26735748994f739ab63dca797cd051e5d3dd66818f74a09f3404827912b1a19413e8278d18a4db3314935ccb124d33284933cc8b22a331d47a6d12d18bd3e0e6188f829f1730bc7c54f8d985a3e32897cc291f2944b67cc912d225e309c7a68c36a25f44bc622512da25a314a7a4cbf71e913e7e5fa8f9e9f3b2fcc7ce513197de3e6a7ccd2651f3244c45f6915117f944c68988c0aa4cb2f5c931cbc124c32eac92fcb9524bb2e1c92dcb711f032d747c4d12516953e465789120a24b44a48928f911f122c445778f80a24b449459e512995b23dde55a8ac89ef329247bc5127948e3de27d0cfa1224e3ddc6da5127a24e36f27d0cfa122523ddc6d95129a24e36ea831d0631aea44a46b55063a0c635fa899d1331ae644a46b45133a0c635f27b9cf731ae244a46b34f73a0c635ea797cf2f22563442797d04f1a393dd67ba912b1a1d3dd68278d1a9e533ca48958d0a9e53413c68b4f839f063ca47a68c3e9e5344bc6264f83a25a316a7c5cf8b1f063d3461e4f83a25e312a7c5d12d18b13e367c68f8b1e9a30ea7c5d12f18913e368968c569f2b3e547c68f4d18713e368978c469f2b44b462a4f499e923e548a88c049f2b44c46094f9f9f3e3e548a88c029f2b44c46084f9d9f3a3e548a88c009f2b44c46074f9b9f363e548a88bfe9f2b44c46064f939f263e547c28b151f193e4e8928b40a24344847c98f8b1f062c4a890d125167d3de67bc91211e523dd47978f732265496679c893ca4af0f3c4108948a4ab35b48a18d6ea4a71eb43d490a71f7944e625884bb227142d685a89409f5b252c2648faca1a33c2c04090d0a4a33c340b781430241452e66b8cd921ee452a927cf0f0e061b8c362524d9286059c7a0524b928e238c8af52499e16154c2a75117928e1ecc88b51158c3a445289fc32b075644fa923cf0b00e201b28a2c9430d6a451288dcf0f2235491678683c702560482921cf0b013a020403652419286245c8a2523f8096013484f90b1128948f6790825709c148ee05c81db04c605d412150679e1a419a91ccf0b010a01b291bcf0b21a1437686e894aa16f250409f90b6a0973c6c3da8818a07b3c8c81e5073a0e6251281fd03f20953fb61e18feca0673c8c8194f539ea624fa91ac94b06623eca7a7cf171e9d3eee7868fba9faf3c347eb4fc79f8e252a919c94320de265c11f5231927e060c4c48184a45f155c789866b0f7a15f2916c4a31295415682a80f89fc320ac7f05021a042251280bd017128548ae789809aa453128c4a552278936252a912c4a51295488e78c86c2a443182449f521f9e1e1b1290ecf1d1161486e41989489e3f3c7c48452199e2e1bd290bc7311289485679084e0a427036449e52118d32250a907c695128548363c88946a4171e344a34fd38ffe3f4a7b8c0891ee148267878288a40f022449d85649edf02247b752058f1e251a901cf110a85480678d88189f9f3f3c4a251ff8e7625128fec733128947ee39a8944a3f3101c4a451f79e1a04828facf150ba547ce785806ca3e3034c49e51ef81ba24f28f6c0d5127947ae06b893ca3d3036c49e51e79e1200ba8f2cf170585478e2078948a3c310144a451df881625228eec4091291476e2068948a3b33c540ae51d7831224fa8eac183127d474e7888068a3a305fc49f51cf830a24fa8e6c187127d472e78685a2a393083c4a051c7842225028e2c20d1281470e78c8278a383084c4a051bf85fe25128dec835129146ee41b8948a373181449f51b78c0e24fa8dac601127d46ce41c8948a3633c8448f51af860e25128d6c2fd128946ae468894aa35323544a551a79e4624928d2c8cd1295468e34d8942a34320bc4a4519f91ae252a8cec8d31295466e467894aa33312744a55197847e250a8cac2411285464e785854ea3231a744a1518f8d2e250a8c6c6931285462e79184e6a26f109c2158954a1c3252444a90e121713ce601f851f127d3e167c28f3915ea2bb4575810712793ce679c893d158e2b2c89b8ab1014a2aca8c4c1c7230f098c121518592861a544f48698a307060449f518185ae0b7c780517f816e02d4780517d87321f8c1c4517b922e0e128bcc26b009603c28bbcb6d0c4a2dba801d003129145d61e68f00a2e73c2437d852f0a2945c630e8f56a2df3ee476286211e0d45b63da87bd12ad44ce8998a5aa12342446c9516ba122364279ccf3915c13ca67948a86a243448454b516982ca05ac7ad51679282021c1359122a2cb251c36b87ef0f15458e23183c3089d45860f9898f03ed457e4a3839922bb1b5c3c9515b990e0c4c644515999ae1ec466c51579bea3c128aac63303763c1c8a9cf171e0945465fd8f3317f1453e5e68ba91761453664387471911452e3db8956a2930e144bf838ea28f1ad434951458b0e1a4a8a1c48711522512889cfcb22263c1a8a0c8e111ba255a89fc38b136a0e1289ec7ad0f52255a7e2cfc5129544ee49e80dd12d6036289cc8d30ec2251a7a1c48502c6116279ec5190e413cce35c826912853d064a1824b20dd3cfe0f381e51e0140e681c894a9e8b3fbc8524ea7927e3fbc12881809d433a84753871e9efb1ec44a34f7f8606) (q (ReplayFast.packedGroup 6 0x4f7e30f8612a7bb351494e937d27b735446a990231a7a34fa9ecc6c9243d3e1e5638f869ef33ce48f65127a24e3ce47bc53d798ca31ea9eacb6d0c762dba9e9cb6d035a2dba900ccd706da3362929d2532402255a9e8cd311a7d4f3e3898fa6a79b021c07853cb928e1b6449a8292a7933d2c1ad53c7826e07ba9e2c4b1094d4f0e1d593c181f2439c7db50ab99ae42ac66c53bf9d6e3ad49024eb99d7e3ae490253bd826e476a9ddd0791d7642ea9dcc6cb243d4ede16d82d51e014ed60ed81dd1e014ece0e881d31e014ec603d922aa75f25148fd89f51f4d4eb65b6862b16dd4eae67d92cd19f94ea661186d918494dee20f937aa74f1b5c41d53a59f6e47aa8e5c5a523954e0e94792c3252233cc9498f7527054e8e4e88726a0af1eec82b53a18b6a21ec8d0539f8b6e24fa9cec5551e054e6e01c8f04a733472c78153979e0e3ef436e87a6a72b333c671539380de47ca9c8ce911d1a3a7c754535f85b24d7a9c7cf0b1e014e360b88ffaa717013c9735389928a3f2c78386dd23fd4e1e8da8ea3236d4e168ec8f04a7074a5c693937d1a6a4e066a18d50a6ff0eb48a4537da25644cc80d926f1f2e410c7c2537b883a25529bcc38b136e0e1a9bbcb9b17614dd639189ef0e49464e2aa9192a6e714c483953718aae1e529b7c5191e054db67878f02a6d742e476691b2a6d3145c79a50598dae3a963908ea50e513efe4a38fbf1f7a155c82c53679f7a3c1c368920ca6cb118c8515363928e1b5c47990baa6c3158c8c9535f82e21214226535d88ee116c22b535b92921b5c2db90e0a1db12ec8765359a2ce4d549abc5c310d14d564a084cf028e459a9a9c0b904c603c29a8c9470aae4c329a7c74f0e96255a984c94925f24c229a6c94711e645929a5c6a520f94d2691384c912814d1e05480ad1e014d168a18450a21b4434334866d26894436332866d0cde19a48868956a68b1d347835343a39226448e353419e064ca479a533f83c60784965533d8d4a175c34f533b927e47544c591d6a673193c98e931920314cde0ba81771eb54cd64a584c920714cce2f3816723194cc6471894b21de07348755211a31a279c908532f83b2075c965532d927e11a409b932d02d6460a996c93f08d204dc14693252305385e91b90df1e02385c0f7532b9282086409f92f0a65317942f18f02a64f179c227532582ca3c02991c3ab01460e42990c8a10c46184a98fc26104854c762ef85dd1e054c6e7dc86230c3e40ea98cc5191e6948de19480a9246d4c5e094815f23ed4c564a0821b00fe4722989c9470aaa23cc9865311929223cc36b921aa61f1774833530d928e1b5c960530b9e0e3f2c36f91fea61325248d991bb0da616d478353078fc21f9c8205305903a207c78153038d9a487a980c46125d54bb640e92eca5ff132426891a4a5fb092405781c704854bee78090df24a14be643c887b1e0d4bde2ae9248a5eb1b3492752f39e66098490852f1928247044bc90f0a5df0b3c05692d0a5db1b3c92752eb889e266422b5175879645d2974c6b10d46405a973c033015a05848f352e5854e4822971c94b0992489c970c1e303c23c0296fc6b10d42484296ec14323ed4b6e49f846f026e47444c99182a5b306940d48f04a5af02e41d58390a46f02140389236a5ab24fc128812923054b4e40d8fa908c22522968c03502e6479a967c57f23254b363f78946a5970b841718f00a5931f8c4a352c79046209478152c590461b8490f52c399ca332c6568cb6a583251c3f190baa57f250c2eb86a523454af64a185e50b1646327eac5fd0bd6468a7b1c46107863d8a790c7e71e421ab47ea52bb9a5e3502794cd2319fe3ca295cccdb19d9499e9338ccca56f32cc66652b59966331a959cc8d19454ac68968c76a55f318463b512f98c231f2898d131225d49765e18bd8a4cb2f0c5ef525ba4b62eb27cdcb9717593e665cb8bb29f033e045c45125a24a2d927cacb4d16c9498e8928b5ea4d32d345af526da4d649b466e526ba4ce49ac6645267a4ce49a465a5267a2a2499c65251519e9a45446474f4da25a3d3463c512da25a498c7ca8f99185544b68968c62a4c7498c7cd926517e1498e930926317b5498692f92611789497e92d925f175d496e92d925d1731496e7c0925b171543664d184af128212ac86c4f819f123e045ba4f89a24a3e245b051259f2244945a74fe59ba63744784804d1fca00ba956c3b9101d455631581b322a94aae4a185e50d6a160c349502b8bc6207c78685c10b5e40aa834cf0d104a193483452a98d7e15ba953c9010ad94a9648c856aa5470ef41ce52a1877a0a6294fc48900ad424626f83229eef137c0e0512989ba11ca890c4dd05293e1e7c38adb224244a45794f919f0e3e447bb8adca0c7418c8485271a0c649c2895d12b24e14a766a48d56a537351c6ab52999a92355294bcd471aa94a566948d3aa52734a469c529199ee3cba947ccd519d14a366698ce8a5173354673528999a6339a943ccab19814a166418c98a507321464c5281990a326a93fcf8318d93d265f28f48a4fb2f9c7a4527b97722f3a93ccbbb17a149de5c88ba2a26b44d45c04f7ba26a2dfa7c3cf871ef62ae27c3cab515993e866d38fa09f0b36947d04f8f9b4e36aa7cbcda51b5549d693a8b689e7749d45b35135a4ea44d45b54f939f262d4293ad2751e76) (ReplayFast.packedGroup 6 0x549616e86fd1289548e8648e0d83de38340fa543397622f1a7c8c93d158e3e4288fd11f2865548601c81a903154ec67db93b0a1670864859551f8b7e229ca8ec61113d21852a8dc9490b6642e2a8cc7710eea3c0aa8bc943122e3c0c80c8589231944de0818105226e3eda9f1c45f27c5545640d92f910e1544e4a28f7f13624222a88c8fd21b9543e1ea92e4aa1b3c0486391e6aa1717648b955099282133c86955078252062aa82c0b329f93fe67fc8942a0d7352c6a6910f20d551d65de9475177d540e49f824b23a954061b58ff0a9ff06d40dc8954a9fb020c8f954fb813a027c78054c588723c1444494c4a9f3338c6a88cf31a863dd4a7bd48d1a6953d604394e4a9e724fc0b294cea9e31a9c44891b0a9df162c2c48f02a9db536496054eb81e225ec07954e98b8647daa73c6251f7153961ab89b106a9538e095812d2435425e8e68dfd212d4f2637293c8a9ab53544a454e19e960aa443989e310d9537e0438356a9bb011c82a54db9292238c40d94d4a77f251c9df9248a9b301d449e54cf927e11a4a6754d7a1123fcc8a18f4b10d1535690d89df2365534e3e092f929a33c441b38f04a99f00f48c154cd8bae24faa65c7bb1e0d532601d943aa0ff251c3f1907ea98f021c4a054c59e223c1aa61d49912813b1e7638614a983251c36788e320f152fe372921ea97b239446c54bb8ff641caa5cc823296547064a091c112e64722a5bc129296b09440f754b38dfe4c0aa54cf33295225028f8c6ab23e200ec49e54b184d62502a57c8a71ecd52b62eb8ff8a9571bfc90f54a9810e448aa53c81b11fa2362a52c1011279528ea4f8df521ce3c12a50c945229a3242752c7291d4a3b6c783549f81fe01f407b53df8d664f7aa4ec94b03be3ecaa4dcb6d16de06cc0dd8f04a9330ecc9c1c08706a138a68c18e2923a950a60f78e2b03e53e06081810512a9498e72c8f04a67b1ad499e4f919d363e429f3c4b127cd4df62c185df1ed714b498c5401928a229c7ec9401200d3da682a837528753fe62c38ff8a08b3c54783529fa53e41147b48dd51ed551369639302a7bb522489a921ea4ab25144508743275d4a7694e925527b94a764a492551a8a4a74a26937ca24f509c5ad893d224e2b1c9319087283a3e029d5d255275650a464b8ca919224e0aa4bd25526f94a469d592909e5350a49d58f289ee749547b9504fa756413a939d42724e544c69d49130a25b509c9d49425225a31f27c6d3a91f194986a13942524c22f7a7c5d3a91f1549fe9d4927e9e77509c79d4f93a84e3e4a892d425284e449293ad42724e93d36a1393a9284a3d32958d425284e4ea4958525ba84e509492d525fa84e509492f526ba84a4ea4a13926aa2a35094a1393a922a2328aa4ad425284e498aa49d425284e49845ec5491a84e50947c04f89a84e50947c44f91a84e50947c84f87a84e50947c352779ef649da933d42727525094933512ba4aa44aa831d25520c549c692a9270a26749548995295a8524a52949d42925253dd69d58f749e5f4eac67c8f2ea91f50a4692548da852349aa45c93d01460e4c90954898db2251aa43c4cb08f60ebc137918aa90b24f4080803923dd520e0a291f6a9033c047ad947f854e0d426fed1831bfa47328a3d147128551f679b8167127d51ee4a38f0328ca1b2c85d547982ea05dc7805477a10a2f2aa3ac66d0cd23c1aa39c3a7070951c678392f90dbe21baa37c93f0496059c8c1546d91521132a35d1e912d2484aa34c6e32771519e90589ef240951963b5876d1e054fae47193eaa8c7028c07b5461927e48844ef90e4a5b724fc01e825125b5517e24281730899517649e8395006a47b2a2dc9450a62229c90b545986c20da44aa5457859a0b44780502d9296132481654559282133c0a391c4a8a73fbc2db81f6a8a3206c97c91baa89f250c0b88261232951368578d50a8971b5478354499286098c0509196a88f5094a138f8922ee421aa22c44f138e1142a21c25123d95106186830f12a950fe3fd87dca87b01d485d543b927a47ac4b891e8a87301cc10d81f6a86f04dc01e846f031550d64a1918f2346160c80c543398e6251464a8c972863456c63d8c5d18c950be6488c9322b6317495753dba4aa35149ed929d24e244cca11d01b24de410ca1151358dee1bec7815233815e09249195421859e50b61ca9015a02a0e227bdd4271ef650b45ad942b284244d2a16cf3b226950ae9e98b46a853347c92b8d20a84f2c347f78b0ea84b449c49e53a9a752251aa11cdad1f4150867c99274a6cf4d9c4a3541f8b0a14ac98c541da2ee2d22a0dc93f0066118ca0cc1372305505e4a385570f824402a0ac0432116479aa09c39f072150464a28fa71d8a3f2aa07c6c70db6487a74dcaed020e2baa756cead1d363c0aa06c5810b0a3c0aa05c04d281300cc8f354078b5646d276bcedb1dae482aa02c94302e240de1339036a807225ca01500d927e22542db900ca80711944a454018dc63c0a9ffc61d0b7e18429fed09924054e4e03c9392a7f712f425484a6a7f3165c2ca8956a7ef059c9fac463089d4fce16c93f1874e45229f7c6df1e9d4fb67188f04a707329c65e8ccf27054fae40d91aaa7474e8c39453e9862e3c129f3c4c7094d3d4e49f861d0b623d4c4e89220a7cb01dc9c953e388b625529c6c94304c24e329f0c61d1e0d)))) (q (q (ReplayFast.packedGroup 6 0x4bc9285655928a121416c91acaca742cc87856519f22593e5589545156559365ce8bb12bf5592e29888070e79575e04395d6ac93523c63f54ab8ee252aa9dec94908c64ef2b23c0a307155916780808506a1590e1e48327278959064e290eaac7f190c3228f02ab270f24ac9563d928e0e241c287ef065641e2b1dc9470fc641e2a0fc701283d58e62348450ac6f21bc4fc8870ac6b3fbc09b90b8ac6705bc0b98fc0ac630e84b17c393071158b60b581651f8141161b387bb208958ae49f80391bee4742b14cf39007a1c9a9c1c4cf2705589e15484cf293158964a186472309588e7ce8bc717b9588670d9122ac3f24f4a1d91ef0fd250f2b0ed60b1e0949160a29244a09f49d48279427275250949368cf09f3b49d47ce5131a4ea44c27cfd2751f3d49f693a927c9e9349d47a44f4da4ea3d32958d2752561454693a9150a74b24f471493a4ac3358644a3561b928e5364b0cc8e92175585ea8481db128141168228f04ac2b0a749045613816e012c8f35527810e549ab08c46308a5583e0a3841aac1b08241009160ac170d6c7048350ac13252c47487612355581e16c848520c9447e640911e9fbf252c3b38fdeac0b252c48b87732349580e0ec832f0106491ab00d1591985444e7e591130a3a4dd2afacebb0f0a1e04752554b8a52552a9c6c5bf0c4e185aa27c943289e25f49c655f9abf22804afa55ff96da19045b755fd8a621ad476255fba10a2f1aaeac5d72baa4c9aafcc7870f0a4682afbc7050a5e485aafac7870f0a42e2af9c869140221aaaf8cd4b1a9a222ca624f2d990e322479693e8abdf238ca5351b78c32185c84f91432359488691089d1236d57b6a248940abd73a4474a9366abd33fbc40d9002abcf1a8c3548956abcb14a43108612a67b245c323933cabc701cc06f55e19282098caefd1c71c4a448aaeec47d0835576e10c81f4abb3245c80c94a6aa6f01cca9b55d784c6448aaeac469127d574e4129066aba3087410b8954aa7701eca9d55cf8abe4922ae6c941043205048e04f7f928a46bc4b78f7eab9740648c655c98d421abc8d150c1990e4304644513b927a03fc89d55c7a5e2086487d55c5810e0eac1a8527597d6535c5f45295a52a49d4ae18b62a4eb49d45bd55c396da2dbc4ce8b5aab83327c1958c9ca98b352ca628d4cab7f4b1c9cc55bd929216dc36b95bba342280485c55b9a8fa4c9c4a155b7848e02e40b39188ab6b07241eb9482ab67267c0f655b1927e3ce412891d6a5934b2439455af87220e5c1c98954ab5b1c049b455ab82d6502aad4c949243627c48dd5075a0ea252a702c57f0b063c0a707c1ab034e2552705ce0b1c1e381491555a7875637d2ad2cb491f2a24fc5bb8b7927a6568e5ad9268ab43219469e5001928602bc125906192864184800559f8d963cc490f559d9c2241be66f8ce122b2330c95a50c792860924863906eab3724fc30e85b3236d56666f48f00ab2f250c12480af20dd56560579420a897252447192f928a2536c2d9944aa80b250c05c9404a32b250c83789812329564e4a584b12a5149e693c8ba9176956464a488e52171563e3f187670fb9563612481d50485562e6ea8ddb1eb60a941d38350ab13245c8374f8d864a51caa46cc870eb23222a03d409127e3c248f38f031e72501a8abcf5b0756439c8ab50bda17a483a948d29129193cbe797948ca5273cbc9494f9d9f3a3e3279dcf3b16f54a5693a8b7ca91b523494a5587a91a34da7c1d04f19b633c27c5cf8b27523e0c63755859f1631aaa47cf8b18d1413e827948e9eeb33d47ba555181765542ac1c947215618c4316914aa9af095449e4ff59fea535a985d30b12895536747954caa470fc41fa9522a76337949d851e9927a0404a7d91e8a89b3a24a265451a8a2252298fc249015e05c498f541f8bb2507aa1bc251286d502e04f940aa88724f428c851b288624faa34c6f728d156061d382c707194fae9f5894aaaff1b2c4a3534ba696250a9a4c647129619249a452dfa5be250a962c777258955f63228555259d4ba69748942aaf7252c471881b119d4bd640e92f4a5a30b4c9685301859e4c027d8cfb1129154fe025953ea9731deca5c550b8a32542aa62c43b2989519ea338946aaf3077405d8329247148469088942aaef19142ae8551259d4bb63b292eca1df43bc45b90ea9edb53647b65575a91224d41484f95a4e63e52ab9c07b01ed55c61318940aadf23f48cf556d91d24672ab5c3d507ae3c02ab4c6472335559e05991f2aacb252c8629198aac74314904556191c6252aaafc137127d55760b3893eaab7252c3b088fd27d55566230844eaaaf33cc7ba55558a62183aaa6d54d1291554e02791e6aaa302f4780554f8ec2252aaa6d2f90b6a486aaa5c6210c29552602680f8aa8f0eb41c85545816224f2aa1c0f712da03e2aa0d291252554fe04f8161281154c6a98953312a954f67c49491210e4f4c5ad553b81ee25bc07d4e059c0a381c0f9513b927a01cc89d553999be3846a478cef209d4d0e9a189409c1f383c70981f29c17382c70881f2a7c318849f055379bca378c6ee90b3276154d647791b0aa67321ca958c88aa633224643831b2a5f45344a2552d990e26ec644552b8e8e0c744a252b9a5723ca284ac701212954a64a59199137e48a28fdc945100214c48fd552784c603daa35d46b1279) (ReplayFast.packedGroup 6 0x5eae8bf94fca92f325494496ef2a8232ec94b8ccf292d5ea60f8898903e55e9e8438b9caf4b4d0c87390b2af471ad4aaa57a1a10e3e6a713ce27239152366438c89291a1d544ab579f9c225e7666f904399ae33649009044a2d745ac821579b98ce31ea822c7c120895e667cd9688af2f332cbcacc912dea32dabc9c1fd03fe0d42a17d42f2de95c4e4719712af231f041b7578fa5f221babc6c945053e0c2c7f9578b96da2dbca4d8f132e0d5e2663d93aaa92f53e4a4b5787999654e287cc35b06ae0a7c87c578597ba3e72931d087173a2ec2b05c35b2c16498abc1c2a506a1508eaab929729ee350c6a8913328455e060439178aeff12e44aa577d854a4822bbdc4bd095643aabbcd2932eef3dd4bbad29729ee4e069c09496aee710e421d8f04a06f250c05c9036aee31b4490c576f8dae238c9dd576d9a9621f46a6576b9e6652a44a0899f010e4712bb4c0a328415d9e196950eaecb14a430957639dba41e2bb0ccb9199632b4837575f80fa550a968c04b013e4b4279ace051e0614b479a575d8afe4bda881c1e125b943f687e91029e533ca47804fe5806a3f92babd0552eae53aabadc08729d55d66799918caeaf39bc7c05755806a479aba9c0a104924622ad6c5232b595d46702974aae9f3c0cba6c5632af95d2e35a914713d6463a959d2f71e054ac69588f4d25665d268ad8c5cada75b4c4a45747872e4852ba2c39712a95d0e25f84ab24515d062da883aae7f4abc959573d8d9652fab9dd08d0f724862b8ac7af28cd58be1cf962eadf35be44a45569929623a4ab44fc39f865c52b9ccfb720a93fee5de96ab177d469e35b91a6aae3250cb5195711ff549d693a926b1986456495c5737a65643eab9ac8f5233d5cce0e38940a3ef04bc8fb55d7abae25029a7cc87269e32229ecc6db27b15cc619383952645478e8f18948ae5f45c4783852522dd5cb605c91509f670c9c7d951018dae4402765c9491e0e4be47659104ae332d6cb8c572bab4e5ca687390b4ae335254b8c57278a5e3cd2b92c25b04855c8e40587f920815c864248fa6ae3f4804782971d99ae0d9c66c571b83ae5c02af7c7612bdd5c66843941d2d4d50be639894518ce31eca1757179012469ab8ad0a10fb9534666b8cd92402534485556b5827a5ad2b89c6d721755a2e4a486d52d155c4636786e3243d5c3e315951eae1b0db4782570b89a2132486e57098d9e42eab83c62b0c663c1a763cecf1d8d5c1609495b4ae071b3c96256a9977a5aa45df5701825247dab7fc32720715bf67898f06adf705048ec56f9826e54f2b6ecf5b070951ce195876728e53ae67d28eb91e0d5ba6b748f06a117422cb6e56f7a5624aca94eccd706c63362936c881110e255aa13cedd1daa21baa12c9451f4e27548ff53a9a11a4862794cfab223549be9379042a09f12a42568954aa7b43b447191f89f230c9c9f9564fac9e3e42b53d6a72c9e54f2ae0d5c12d4e593c8275275ab82593cb5392751e524ea4a12942724da33b2849d09325394f6e84993daa757570484993aaa24f593cb539126a88f5a9cb279446a92f424ca4b52b3ab824aca896d6a72c9e49d48965261ac9e5a9c9305287ab824a1a828d5c120a14496b279124a563593cb5392b0a4b7593cb53925aa4bf593cb53925ea4d75704b53964f24ea49aaa4ad64f2929524eb2796a729255246b2796a729213e26b278f889f0f593c7c35087ad4e421a93bd6a724ed3deeb538f7b17222e92933d5c12d4e593c93a9266a037424c80d5043a126410ab7ad5c1194d5bceb538b8eade35a9c5c656efab8232a2b76d09f20a95bae87684b123355ba64a286df261627547d356e7928a201c2939388adcb251440396e38a5a485ab70c94b095212f491256df84be25527e8c6e710e5440e8818fd1201d5b7602091e6adb7252c91289a723315b661c38983071d58de2df887b2c6d5b5e09591f6adab00dcb0956d3826e12c48fc56d184be0424ab956cf827a47dab66d17f070945461d590489e9b5a9cae0964f1e9a4accb579150a847424c9389422ad9742145d356c9ac7e4d2ab63cf1912a95b164718946ad8716bcac856c18a424da2932d2651f395afe4a588e52ad15af62379182ad7743b41fc86d723655ae61d8918aad6f1b5cb1d56b5824647dab59c94b0ece55b2b58c4cf12815abe638952d18e5424e8498940ad5b2edc8a756ab84522502b54c22d04563c1296ec12b25b95a9e5c196a317095a9623492eaa8ef25045d48bb528ed5a8e0e78940a3bf252c19384c92c83252cb209226a3c7478c4c791dead43170c978569fa1664582b4ecdff1e0959961ca9664ad370a9478054358d6a50d2b4cc4c92c855a5ea859018ad2b45d422756938fa21f1483c5691a9ee350ab47c7030e0a3c0ab46cfc320f15a2e4a4887923654c960b59324ad1349748985441859251044aa8477235d5a1e7828fa300760baab42c945114e1b7c38296838a5e3e9ab40c94910f25352b3fc13d1e0959f636f8fa6acf70e9cb3cc35912f20d6ab3bcbbd044e2efab3acb93210a2e6ca195673896207d2b38c26302ce092c0508242acdf04dcb35566d879212c49de566b84a250e2a27c1cf13da513ab34cfef2435599e1d680a3071159961d6966381460e32b30d64f15ae3a6c7c4565fa8061142b2ec3c92601596e7819519243d59662649166acaf)) (q (ReplayFast.packedGroup 6 0x3174935977524ce6242c2cc0a3088a111ca04988eb12333847ba57439372120423b81cd04a21b5c05195ab075a623cba188e329da62442559859092656bc10b825f03ee470c0bc9892ae870eb44dc95ab0146120423b81cd04a21b5cba198892c5a609cc4395652b5e53b4c2c821704be6232c44c1cd0dae428c9b2940308ce6224a7690ed1f0a48b4c458fc0b1130734ba18f8104a2622487696b7261a57e47f781f729165742c49c17b214562460e694b72f523f0410b821d2b5d623e0e683dd218a3f04c13588d83ee05e48e1588b82525c6c10190a4b1130734a5b8fc12db55fe6bfc90c0b10f26e487688e31f0a5594223940aa487078c921546b8a523e9abb3c47d128a11ec23a89c7128224f43f186d7127e09440e6970530e253b41939237203e4b2cbb393471e0205acc2c946ab10b428c9b2940308d24e84752588387ba4314c40cfab29f94dc63d79370a71325147e593890a524ebac3fcecf1e0d61f64a181671f154e669949398b0b312bcc2c546ba3de51ac79c8379209a113ac3dc1652e0152ce98294b31e0561e6a698f1121f1619e94998669d9b500c2348463236642e47668ea4b0ef3c644ab55f5a80611a4b5d887b2be961d640e973cae0b0594b82580da0a25bccc0654df8992537ac39cf03260a16bc85c5871a1da238ca94586f928a1b9c3fd902b30dd4e9687393a4b0df57dc781586d8d9e52fac35d33512813e1687688e323313f4647e8fd09f2f3e5c7c258698b7e21aab94c26b010e0eacb9458679eea5dd2c32c6270c52255ac31cf8724d1618663f985f992a5bcac2ecfc11f89616e01e839523d961662558f80a9ff0db41b194fe9c4f4adcace58579282615c8598e271e09615e72c9855853e0d4ac29d02b30a55f8e5c98b9b1f325f8ac29d2ed29dd61466688ce2a7b74adc95a8cdf1f063dd49ed584f875661360439542b09745fc8bc584996da06dc5b75847a25e5f1cb7a914d18e64abab65c5893061497e5c9925f2d125b2ca49537bada24deac22c7e32c76610e4ec920cb08306c48e1583f9bca01ec85a57c9af922db2c1ecb6d2e0e2dba824c3a720914a1e2928612a53f427c7a5929eab3f1bfc745959e9f17250c0ea9596a4fb49f47c54f499e923e2a93fd27d24fd3e3e7a4927ea037406c7c74f97a0363e5ab77d6ef250d60eeb778cbcade75bbc65d4f3b9e765bca94ad2952de53e7e5f18f9eade32de4b78583989a22502c1bc9470fc64eeaa20d4411289503637c940cabb31dccaec55c7ab8e25028dbcf5f236d6016c028940aea35d444a15835a9ae0362c01d803128d5f2e0e497caae275c4c4a3577baef6252aba5d74b128555c63239570ae232074b88576faede251aba1d74312955966b2c8940ace3077cb3856bba8065aeab4cc1cd2d3157ae74b95eaabf357e44a4504d88d2500c231904d203957deafb8944a67b161c99e554d9d2655329d8cde327614f767448e8b27b95136742944ca63f071c98f5131a4ae0f7a881c3d122053f9604f8fe4acdb59b44a45603813a580a9bec6fb26f95936b268940aec35d844a3525da4ba44c2c19c433086a3edabacc0f126a65d62c18c7e3287d60be7c09462a9bb0404a6e538d8d5e4e32c16c8851e3d60ae79980f0b053148c9b4582780e2490ac12d09f020e4152936d26d1a99608e14d9208b043535c125920eb03f020407856d585a25b52c0ec93f02be4b52a49d49322615b560b096d4af5b5eb46a5581b91023532a11d54119c6508a8d3c8ff234d60661939646b02f3ccc131918cb02b2f1c932564d97525932c09c5c32ed53e7680c95eea4c349847ce581181724622c07c7450a521cf29e3c4b1278d60369448ccf2a82338caab97759a7a252469590af2ee94e0694b9380ae2f1af4b8b5087a10e3e6292ed25b210a4972c05c52b0c1d411607f810120895b1e94e96c72295473e8e68969239d5696ad296f0a45f48bc80756f599265bd29edcd312b0e4f6ac04d30d269a591ac03cf3328c5601626283272b8a0a9c1d580872cb207840f1917f22f25202bd9c3b32f6553fea7f8f04b003021cbad909f3001600e2ab87c128cd60064a2835129463d2c78a8fcb1f4d485623684ad072e096490a57ff8466463296ec15f25b95ff67c18d30aff723a44a5564192960c9cb2057f99e2a3cb2bf3d7e722615fde6a58d4d20ba10ec21c911cafeb4cec8eb97f39fde42e2886cbbd221a2efa881c15f2205598e1d59662afe30eaca6f57ef84d603c2bf6c94b03be5902bf5c08704d653aaafdd5fb1281591e1d59646afd3561c6a157e7af424972a50d6f52a5a52827a0c943015e3d02bf2cc7b2f8d5f8e4a09085178d5036400940d2b1d5f8666b8cd92fbf0d8c1b58954af132514638914d2f115af649f803d2d795bfe4a584c52dfd5f768bf9150afb72f847cf57d99e163cd2bebcd4b10fa3532beac36d208959ce09b9672a8ff13147808fab28fd5f4e5bb96f0afa30cf48e456459eb65912be7c4ab094d5ece19797b2af9b01f41b68352af9704a4a4157c9a2aa2dbabe3cc912de95f16782807303d95f0e1358f64a85b0b1ca16564f9f264a54b798ba12d5a2e74b2797c1a4d2421abdfc1d703b23c02bdece071c265392bddc32727e15ee679c803d0e415ede65b8ccaaf6b0c2c8f257b381060d42bd8c99f23895ebe4a081c90286459abd6d7731a99) (q (ReplayFast.packedGroup 6 0x5b32ae3c16f1e01554e09a90a4a5df013c97758b7b16e2502c3ac3a7072156360b882672b1962dec5b82d9316252240e696991292238c44a94ed30ea495c720849707ba124480193471fde16dc0f783a7246e0e4486280d102e6554ac3ac2d9090a61d4b19844cb0eb5a644a4889511c60734c5b87e305b262c4a448485089a115ca2f816f05ce536cc3a887b09920e9c91b8f012ede479471d944b0df25954b3c8f11032e066472995c6b0eb225447187e3122e529c327864d212a1c84c3a85191f3962de16c97bab16b0f2422b58b38c8e1a94c5458b18ece0cac9f858af905251a2c56d19d140a466aab9c0ff2ae562ae051826b010e0eaca5158a9a41e276c8d158a7978e3e7ac30d48f30c15e2663f8cc32f1138367068f04b14b00f41ca91eab013332c6339808b1470e4c1cf838ab143252c48b96b2b13f24f456396609e830b8c7a0589d992a5bbac4dccad2569626636b96d2af13251462e914d18ca3254b779788b0cf34ac62e9847245a60ecbb08ccf251e4b0cc3358978dae1c82c4ac3c926c951aea358944a91724fc12894ceb1170b54bbe522d928a31c48a6973eb11b0b3cb98588787260e8c1c556c799b20dacb635889819203e2afac0712be951be49f8463026e51bac49c3952b01499e8558cdea9fb3d6ca7e5775928a31cc8ad97e4aa533ef4318913caffb424c95a97fcadf3238cb7c541984a25062a8ec3ab01460e2ab4ad421059e02a405696949c730b841e5844eb01331ecbca55d5859e57527d0c90d0d4e468aba3c4b92e8d406e80d8fa0ae233c4431981bea08b01f407c571b922e42027a0c2e11e81621649f976712920f2423196d2a8270e4ca09546b9f9651aa922c1e124895f7687688e92db552dea92844eaecf5d9ca5b844507ba0f6cbee4e179d3a1c9ac3cc32730f148e69659347247152dea5b9767127a0c9c70b893f04a2058c21f932f310a580c9654e1787564522c42c93f310a4c5a7a0c9431e7e3d02a5bd767296e11141ee83db2fb94dce4a2880726e55c864a286e7100e516a930cba924c152de49e94b712825d9c19397212286112421f8e1707560b8419382e325c6206c9f9894509924cc4b8d909f0a6214a4bad92f912e660640518fd106ae457c8229054ae374cfc49f961f2e360c9c26493f3128a5494b88933120566064051980922be15549948e392e1a401ca0887991e666002b8dc251246e4b2cb8d81290b8650e48e691552a395c861d591489c2f0c9c26493310dae4eec9669818ae1b3d2c37395c49c7338144a293291e0657f4b608fcb2dd152de49e89412ece0c9c49f9705246e4b2ca8797dcb0f30eaca6f4f29a69a6062b8ac5572e2947969dd8ea520f157d617097ab25955d9ebb3893d2bea111449f96032a7e4312840c58721015a164a28fcb2616149c7e755f5927a5d9c24289450df224fc0b187e30dae25040e692f509920c9c91b98712072407c965971320f2206cafa844eb0df337c7ba58858252063c8e65883911a21d48d956a5859e5a92bced79d1ee94bd60949250aecf450c49f893d12825d9c479961f25ea26e4bb3893f127a250447987e30dae6114989936326a25364c41832729b2621488d816b02ca4d1c78081e324714bd64a29853128a4bd437c902b26264d449948f0330de56b4297968509920c9cafe8ec51e66028c1d59800a9ff028caa3580b8d6a602ab0fc94302ce4002b42c9451f965a147835883ab56620c0f190c4b1070f741ed95ab29f6620ac42c8f30fc61b5cc42961f0b5e4252b0fd0a326ca500cafc5767928224f449f97672c3e24fc49e82511282073436b976709920c9c99894ed21aa48dc1d394ff103609440e686d709924cc4a7690d50fc65dbcb5b91e509223ca412886d730f13ca6851816b02ca3ca2a7fc3a7137212042648327266248dc0e6977b205a4cd4b5b84af07b60f74223843d218a53fc9a3807f282a3c141b390f8ac3f587c40d987d122e251497a86f904a2073436b84c9064e4cc4a7690d5246e1f8cbb796b71d9a52dc2488e3902d605942248f0124120a7419380a30756537ca42970ca96f206c4a29699064e61f40e682512286407ca5b81ef07b611142238e17268e3fbc78494092b52406484f887b11b23f2cb904e39b0fa245c12881cd21aa48dc19384c9089e0df41c192cb1e1a04a4b8d940d03ee07ec10094a2ac3f251437c86d709920c9c99894ed246e24fcc3e81cd04a21f8c8a1977b205a4cd49dd84af07b60f742228447087a43149a38033281247b4918961f213e0e4c1ba8e611c725c3c4aa8fcb1cde47ecc005743ab0a31fac3cd4032d7658d497c943930f1479612881cd21aa206c47184c90dae52dc0f797a91fde04dcb1a821b2b52500c43e94d325f23c44859829f23ca0bbc87c84971f5605ac85154ff927e5394873836d1e0a53fcc2cc03924615d9e49f893d30fa45645a48f93252a3dec5c98b9f24f2250484297671ab22d6c5b19143195a616449f893d2e862502c2cc94518e2453437c92f50ff61b9c5d490732042516cafb8ac7176a427c39f8ad72cc22f2c74d967101465bc48938bd32cea3e6cbed97852d1249f4ac28c67250a447c63d90512de65f1c9458cb719a2338cc2c9529122e3e72a94cba9229a42140e68b930fc61b5c6c19529158e32b449f8251169243b425894ed277634acc2d983d2526) (ReplayFast.packedGroup 6 0x462a890d3e10c3561b640e986cb17f24f4c5f9121303e252c48b89ed2252581c1e681731eb56316b2898c4a253391c92b894b06560b64242894911c64fac44a86d7128253541949839109a571c22897af24b3391c19495c7074e0b6424293471eb66424898804f23ce4b9c1f09259225254aa890d8bf05b21214a2f844d02de3d6a8dcc621237143c63bf8783274562fe49e981f1296245c16c93f09d4b1b5c47198971d4a1464963951ab03f0c9c49e981f0792252444a981f07ba0f6c1e48949317e1f1c3eb82d9074e63ac36b872124b2580cae396132189607e49e82d9090a1134c0f96033179607eb1998b9311542663d69098b17f0b64c5c8327209202d405b90c5311662f2817cfef25f55a2ea018456ab7b23ccade51bb92924be48dd968b205d62e616c98b89ca3252444a85b7200562e624298b90766014472898bf1c820ecc02884851282021c13597c301e6607c8bf8e1b1c3e43c40d18dff216562de4a58647122e3f7aadec949112a56f2c5cd8b912794bc61d38051010e09ac8bf80fcb17362fcc5c83ed07d60f3497883a7128242145d48e4124ae62dc6c0894b090a4c7c91b9909268e2f4c8ba95c718ba013c973941523ce39445a390b31f264a547bd927b1f1e4484c5d8b93214a2e7cb518bb521e62f2c47e97db1986523cc879651318a59d4bc293cb0b0e1ad490853cb890a0e9c7288c5d079a39049a383ef1a5a0f9c6a583c31a7a0fb4675838d195a4f2c14b8d592122508c66b929d20865c7c19d98cf0e8a04fc8ec8309035e0c82890c7670eda1dac195931d071a62ccc87c0d1321d62e649e894125e262fcc5c89492e16390489097af32114486c5b92f1317e62e44a5894911c6495ca4494d521ba2504426970b1c8255d489083e12f5e44c2c5cd8b73162252ab66c19123b14bc6c5f8e41316e252c48b92f1079a581c0b98f5b2d994bc649e98b7129627b44a4948929b6245cc5f98b127d660e442692f1014650b2978ce412aea44841f097af22615ae626696b8a00b0e9c242934727e250b480a83291eb60e64ae3804f23ce40147aa925920395e96abd970b2d464d0ac5dc94b0c8e640647498ac9c1742cc7058f04b17f2504c5f98e1127962fec5b894b317e6404c5d893d316e62c44a558bbb1ee24f44a098b7129662fc32396572d460e9c2429237317601240278f01051642ccbd292f0b177595c2428e51235a38ec9a395c71e02114ca0a83fb07ee62eabd2c3fb07ee4292c5dd0b321494bc62298199032e4bc2c80d8b7129662fcb519901128252244a494db2a22206c44a887d20063fbcc5d98b7127a62c44a558bbb1ee5c2c49e9251074e121491b98bb235a38ecc5e58bb874e01240278f5b1e0262ecbd298b91c762644bc9819100fe4e12c5fc485317e2504c82931f127964164a099052cae24f491b990b051a641ac85c941316e6404c8598a9127a535cc8284853192115c4a598ad11d248dc87683a707e60fecc6e87e31296587484d97c4b19324f44a0923731915f1647e90f2b1bb0fec1f987e3246e0e9c97f909b890a426cc6e98bd009206340cb828b21664764be256578392595ab0ed8dd317a581c024818d032e38ec71f828b21664764b0e58c9b1924fc2c88c0732455643e06681ecb21b3c0486f9656b21762dc4a598b11279642691b9907a5de3c02c82d8b73202252ca44894929b6238cabd881b2352212cae9946526be4aaac81c949112a16b44129002b20362dc4a58485122e517c226816f1eb64fc449e58ff84d62502c7ed0b302265742c7dc17108b163d63f698f4a1331ea47de851d213155b64a586472ad963e6708979719bd63de9be98af2031508e632911f19025bcc9408ccf2dde4a3ca11551192961d84a8858f5921a237c8d84f3d8e023cf2c79c0cb285163c63ae9370b1df5ef478258ed9e0a3e8c0248308b1d74d1c1ca8390ac23058cb08574f9e3e255ac21cfbf1f7a610a7d7cfaf2e9d571e0b995c6b1bb52242428457317a500c71d98dcb1d30b94174943ab1cf18e489e58b7864e62dac72d0c508b1638ea1597d2b1c3014413598c0b1bf356489958d78eb2255ac5bc93d316e0f7472098d700a253ecbe18940a133426487258b7b16e4cd44a058dda35a0c2437c87470e51636e0ec9246a1c301cc8f758d98b161624a59537f85b24dfac6bc93d31ae0b64bdd552b871245f41cb901d0e3e11c4a9590889c1701cc70558d7b1ae0f74720934705b212141d398d91e6625040e684c9246e4cac8628173009e505472890fab1b36364c6b83c9064e5224c5b925721c2161c4a083270792252444a87e324ae4c7c264923726624314a8d91e51e121f5c37f8ec124216366c6b83dd1c824d1c16c839525de3f041d383909d8342e476090bab1af62dc1939335128143864a4889531a616b487098d5a05a2502c69c9fd0ed23cc484a8f3c9fd707342648feab1a3546c8f258cf86720cec8d6563982c658e2c66d4d723d9632e352963f241d50ce5cd94332f09632671f98bcb18f11a47a158c59f2a45dcbe958b99bce62e2ac6c0a12b1939467248e51061154ee07f953aaaa70864aa951cb8b7a472ac61ce491ca23dfac60c3b32eb562fe79b844cb17b1214a2f95c7089962ee85b90fb3173394c87c581bb036352aa89c0490622544ac0fc17302de3c048bf981eb16f62dc49e56cd875a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3abacd09f0a5e4064bac58318eba60c26fcd1af1bf246b2cdfc0872b4d66f6226899508ad66ee2d495a8a613252440d88e5261166e6189921cac43206cab74e1f9c3e5882cdbd6a33072230491358cbb196250acdad06f1ee95c66b8c97c0a12342444a559b3815a4312cd8c5c10c2966bec56894ab35b5494cc559abb356058ca928485089966ae37c8944b353250c98e98caa86b50d44a153998b7616a49cc59a78e8a480acd2c3b901460e2a7becf7d19b151462d99450b347058c49f59a18c8e23948d453ed9bfa4fb2ccfc2d9128966769da9186b3373edc1128f80b333463c4f5918cb32f5a8c32390d5128151769a3945d1e01594eb298940b32b4b1c4a551ab8c8e23948d5593991c664e2cc9c46107924baaab1d5631e015fb64a583272fd940264a283a71ea947f676a8edb23f9546ea8d9009236566462d68fd6b31f058c228598d9bb637547d584c906a1662ea01844eabc302e41d583271282098cae29879010e37d472695e11e096626be991772b49661e0b385e7128556e6adc844eaf832d6c49f8b4722ee5f02cc2c6cd297d592e453964ab3073d2c3738354b3030d0466b597f820a0e9407b597d928242cc78290a51c424702cbdc64d1f7565e64a18647257d65de0a094a2a6876514bc24ea5928e1f8c4a488e3112a5adcbb78ea49f6b02247da9342b2eb338470859739282021c9a154bd8c8e52f2cb8cf7f2112011c0268f0505363c02cb7d8b9128965b645d9144b2d73c147d182a11efd65a618a95d0a8535364a145859b0b23c12cb3d09f242d65967e68f031fee493a92cd18124b15fd6a0197f4b2c7179c2295961a0b23c1a822c0ff2089657e04191f2ac231214b08595b91ca656acaecf1d12ad656e3b994a6b2b3250c9949144b2af1abc35b913cad1b44f4b46594f890a653acaac2512166382c09890a4a197252409b90caaa6b224ca9a59538df2563a977c76725de252a9d8c9172db55aaeb5593b0a9331324a4c51138df2444aca8d09f0a623d52ca7d8b92c2224faca6c93f08c604dc96c8163239d652e7ad9382b2934324b7dcf0521665beaca3cfef29ae3ce42fc9182b28b59449398b632fa65932ca1c4cf246e5c14a405941a806400ac9fc2a7270564f619580a3072a6322c8ad133322964ee0b184631c7164e64a589170ece466a7a9c93f0bae3d4a979c941027e08648e491c52d464bcac9bc1e3304d64d691b9705259556d691b95b5259564ce3589016b263213469e57f5927e06a401c97f49d6f3ad475b9466b25f11fc1e98454b0ef1edcbef87bf30ed5b1eb638cd6b25b058c23c992b88ba1142c94c3ab1eb645229cec5af27395e2663895852f11649ea928726b24b48dcc865923afb62f4cba98940aebf03fcbaf54939752524a936d26d1a95648640385610f4d5fbe04097eea39f473c49f591fa4ae0f248d5591d80e252d2b09cf012596584ac8dcad71d365252c8cc57f242164368ba990cb22f31749165915a4e249bc7cb51bf928a46fc4dc8ff2a627251c3b49312b2270e6449e53038dc64c0aa4dd49b22ee24fa84dc941027e459ab0ed8391282021c8735605929623f4b0258dd86ae0ee490b5419a83224faa0dc93f04a2506aba7c74311423e9a8a0d1412e9d63263b383ab071551264a18249038e512292fcac7127a2b5c74d925eaf332e4c4a08ba9210a5e62a9ac7e52a69641eaa280af202d40bea3c9752a8c31474a3058b985b262e2aded5bd129157a644a9896b213252c4719908ad9b01c48f758eda0324bfac5ec6f930615df625b8ff0b17324f4c5c89412efa48dc1e595c71386121422858b9928262e4c4592373179635e3aa98d6af4b554c705574788be094cba354b5826e52d2a95c0c3018e04d40f658f7a9b24832c84d2c723355f164a58fcd2f894bbe19b87671fd5399e09790a4a7d30c7c9f44e69886a39a473384331f6e64447824e4ba112392c8d656558542106ac5fc09f23cd5a064a486d52d015df6bbe893d31c22502848d01923355df649e89492efa4244c5f89412caa4464c1c92ef054a5ebcc8452efaefa252c97792572caa1d9cc7b5655a12224f40519420b1ef2524bbe894b11c662fc8cd96a312820e9c84884850dae2254c7b900329b6544cb2a952b1fde21f485997a500fe63b4995813f2d994bbe848977d127a252cc5c92ef128248dcaf4588b864a622aaf4c94910362254af49003064a40baaf4c949112a57a2c2dc93d04a2616aa95c30b2a555df6bbe893cb21741449445905a18a4cd2bbed0912efa0f6c1ee9384aefb4244c5c83a7064e0e541c8977d015262f29c2c3a7064e63aa8ecc9490b5a207c85c58cf913e579aa11cfb11e0d4246848893cabd32524bbe95e925f5401685983192ba14966ad58f00a123252444a90910fc61b5c79e98bf24b240141d3832707b60f749a383912c06571c862961301924bc44a05259929662c492c50059292225484887e30dae3cf4c5f900531720c9cbbe9603317940164a598b124b3252c4a486d7223255eca6d881b1092567c80c50919292225436b98bf090a5eec9f8894b06560c9419488e32b8e424492b919f128260e492c93f1064a0f5c802525988a25ebc92c5091a7e20c9419498bcb1eb1aa4c7a53cba68e0e1a882c9490b6621ec882552b853e46bac69d8d323c944a63ae88ed0f5a5adac0fc4c30776) (ReplayFast.packedGroup 6 0xb7ca2f5899a9126262bd4c4cf2c8953f61eb844caf7b14c44538fd8a94f535c1189016a067228c8194f459002654ab7fc94b07a65bfa87cc3a721f140ce40590329d830ea48c550b9927e04cc0d291cead4f252ca329568a0133d2c414959eb33f667c8045719aca25c62a23d4472d4e24facafc2a925a947ce4a38e8d1d263ef43b0920aa49b42144a05139896244e44a54e2f909221148034e3792921b5c44a8e37203964de1ee83db268e64dc8a88e2f326e49348f983dd07b64d1c1e489490dae238c2488499092a125c92b87e30dfe1be43eb8945075a5a4c98693bb29b2657c92c893f2b7a2254a8d90b91d823c447a288d9294e5ef4b0e997cb26f0f7424b92cb326e25028f9d1f31e1243141ee83db268e1264a7e51f39e1201c48624e2f87ba0f6c9a38e2f25963d82717d2371281493624b849907ba0f6c9a3924d0792252471792cd2e2653648f98085128149361ee83db268e125c92683dd07b64d1c7b0524d9c5e0f741ed8f011e120e5496693470792252436b924d259a0f244a486d711c64eec8af839507ba0f6c9a3849924ae38dcbd48f39259a1b5c9dd94792a1a38d480998d09c6b24fc96686d70496090c0cf8ecd1e721b5c8c195031c523fbc71a90b92b523ec438d871d08a221ecbb38e61277655d478382971eee5c42bd4c9431e720f244a492cd2e26536436b88e32776457c1ee83db1e023c241ca93470922126424a849724ae24fc99294091d9a5ea49e4902b1d5a5cf4a2694691e96530c4a253c9a59a0f244a486d711c64eec92b915f127e3b344a18f392e2653641ca83dd07b64d1c2488499092e5ea481585550c8e3c0c9e488e3289a51a442489450756236416c917aa793486c1d5994722f65892926d5e90e421c9c49f940311224c94019940908a212641ee83db268e24fc92683c912924b34b8994d90dae238c9dd915f072a0e5c92b98830922125424b97a92a9a40ac2aa86471f963c0c4a2944d05ee11dc240917b2792236447d98769c5f0eac1c84e379292225428e944aaf5324fc4a497a91d4e48c471b8e2f2b52065422892f92ece3984b8895752542070a97fcf030a564d02927d3f312895d661dc82f9200d55fe84f853104c603c2a5dd4bb12893cee79d8b6d252a3e4c5a48b4713362dbaca2c9470fde0e6ab46d68d128d634ec698946a133426449f5971b2e22512b94d72912814e161639384b087610c4a35873b0e62522b65c7632d954f9e0e693e6a8bb517449e5491a9226512b09d5c72c254d0ea489342a8d73a3ca3554fd9ba253f2a06c6f92a4a0e12cd2c7fb334965062319940ac3b23f4b0e574fae9e2512981c81d2605661640e9984b1930cacc6458b3b166250ac5ec75d31793fae7f5894ab14b629449e58c78592631aa89d5131289620ec418948a7434e844a45715ae2a251a7d0cfa11285469e45291a6ae7b1d7cb9e56b7ad6e251aa41c3d903c2520acccd9991285414e829894ab2f7178ccbd58f5913263d2894d129128d595e1e69656a7170b6c9c558a9b152250ac57c76b315d609e0e59826ab570b7cad5574d8ec65d32acfce852b3d3df67be8cd6aadf55bc4a54eeb9bc23774a4d52d5899e0d4a8a7cf3923d9671613599beb1db245c7fb98ecad6760e426496b2a5c713342608e0eb38724f417099c3246e40bac22d845128d670e17182e106fe670c4a592e3218a48dc49e59c3b386250c16c8945338a20a4415914f0efa3fdc99491732a164b5449e514fb386250cce28829229e0b6417182e106fa0e0ca928eeaa7db476c9f691cc9dd7250c48b918529ae206c4a48a05105620a492b8945114e437cb4c919d1dd619744a388db281a563c3f887ff010e55fc2eb86a3204a579cbac900f111e5d3c41f921caaff021c8768949127e118c09b93bd2df207d472a90b31bfa569c7999332a29f193c8a759c585b22514ce2877b2afe493ace2d9c50ece251ace2d9c51279453e99482d9128a40648b9950b25aa24f2ce2c2d9128a229cce18943122e0b8c170837d06fe0e0ca9299c5229e40648c292ff30423c2c96599c113ce27a449f8fd32ae2437cc9a92f530f6170c09e886f1ece21a477391fb0e821d0c76987450e7e1f9c7768eeb0fba62b439696990c22251c9df8eca9da7255c769961d0c223edc84f853120a96706c108f0b25963a1c4a18917229e406497f82d9128a229c1be837f0706545c8a28f332eb6021cce0909f200e1feca51813d2ed547ee8fd8fa7213e021c9e055719e961b9cae25821a29e3c0c78692372595453e16c89453386250c2f291732a164b5649f8f3905c20de41c1923728864b2c99294d9217e4b542318948b38b670c4a1891705b225141bf844b088667147a586e72b8a4bfc3279019265245cca858f39246e4b5496559c58886112c16c8945114e670c4a189171ab22f4c167914d18ba31c4171837d06f20dfc1c199c50bca45cca8595f7158e3ce449f8b490ff62004b288f9319862b5cad292951d365a9c5d08f7b173a49e45db914f1f1e5f6c942948f18fe3254b7798212ae25f8cbcc988f326a5064bc28c671b02619ac10c087127e4bfcc1093a4b38b250c48b82e3338a3c2c8ba90c512925b1484859c59e063c3491b92cab3870b644a287d5338662bc4a359c3928624f4a778f0d246e4b2ace0c6e331da5c32ae4d5c9128542864a2900f2142)) (q (ReplayFast.packedGroup 6 0x23f4d2c89492a8a4c3ccbd89412c060c9cc1c88bf1e1a021c49f9783128a16a445a83ab2596251c8be99f7281a1b5c9dd87cf26154c3e4a488c1116a281498785ad109656a2d2cc3c9064e2504c1c9a54b4af39548fc5a55839a4f12bc1d5ab2f0568864a0808704d6426c7038fb734423c12d29cf3304c24842d28d8b9128d48d63b39234b49f37946ee8249216601cc0e39160a20323cc8805a4d8b0e245c7a25a4b8172551480b5191a34627748c85a4988c6058c22a5a47a806118439453099292239440d93091e0e27c4aa659d5b3aa485aa50c9450df24e22891d12312795dd6bba94a12f8d69169b591e4b4873ce428c8ea6b4833c2c965522592960c9c91253038df21dec9815a3f8bce1152957cddb1ba6375c4a590c533d55bd6be396f52d5e4abad1ec39529fd5e0e1d997829df75a8c79990fab0b724f4038985a9dfb4df4c818f029dff3bfc77e8efb1df2187caf39222a4331b4c90c87bb128d4c2e4a28fcb1f9e229c294930ab37721eccdd5a3b9292238cc4157ab9bb2375cbd55a3987ba5c02d1bc25121a968d68ba9364b143252cc5b8a05314168ce7e6894ab463549416c9720a62325242d79310a20b252444a9104b45f551405c918cb45b0eac07b5a2b843e2502d14ccd70f6e3362d13c94b0ec255b2d12c4633131688e639894525024a14ba4948e9fd712c47f5592b88ee64aa869c941098e434ad10c04501f942ee4a390bb3109687e137918ab43b040401c80dea46748cc4a15a1ba766491ad0cce3b2b8942eea4490ba9f53058c7d4846310362522d0bc395058e599ad0ac3ab064a0e12902c947220e4814a4496f8b427193c96755e381fe578ad08c767128d683e4a1901932b168364a282a505ae46b2d05cb5b22ee67d2932d4772fb559a6861895508aa39848e75183929238a48c194d32cd159d65c9927316b62d8ccc496752f0a49945e98f9b2ce25f02d04c7af3241681e84f82fb200d681623a847b12a962661e49898b4070ee440094eab40311fcab582a708355c66b8c8f9aa5431f8cbb74e07928201fc70391c6a8bf495cc1c849520a5575ec1c95d6a73f67c40fb56c3ad862522b45c9492d1666f49cf95baa5076634970512795ae24f474d9126abef251437388a72bed52f640d94bca5034a0494196af18fd592e373964ab3ff67fca2f92a11bb25efabc1cf011f565e0a950c485254166361d98087054a6632934d65124d167fe6e98ddb2f7d67f619395c4a92f523c9428c7f20a2525acfdc9490da621e48de59f9835a186aafdd5fb2f095ece7a586e32f662512cfbd2cb2291568e7c395a2b3eb2d8cbe951bda37a25229ccce831d0e3a2c3269398ad435a8480854ada95a250aaa1c81b2c095cce4a390790fde5cca89bd1372a8567ce193970cb3e3536485f577da4ae206ca4e55bbab762522b8dc6f92e3539e673c95d12ef9465e0e38249232d67be1d59526b3db097cc1754a78716621cba2544da89a34b2a66d54504a25334a53507d92861ad483e59eb92964b847d959e9928e1d7483c4e13976a2f2abf2c94518e24534bf24e079c0e384c1ab59e796da2dbc317863512ad67964a4931330e544862eb9120b3c7427c7f959e191c6251a9ead5ff27a9677e98e95beb01b3174a47980cb3bb1f943ef9024b01b34ac4a28c71229a31fc942980cac7312141649638a08f411c4a559db90f616fc81859d9b07213248d459d79f66252a7d8c5271f61675674f91feb3a711f4ce9507b85b241eace9c2d908996176c2e894aa62f050c98b59d189026742a8ccf03212a5462ce8c4c32315673e4a5864d2c0946f68d989e1237967362db860aa8eb496c8429264b01b3254c0655db826a576a8a9ce2303155af649f81372d7959deb3b915328e94f7641486e327b9672e87684b1335d639e8a18454a45360e447e9228b0470a2cc114fdd9fba639ab0ac28b2c29672635a90250c2d5b3e09396ceb38f450ccde5137a26e10a42168f80a74b2dbc5b68bbd177e3fec3369154a36b16dc8da56599282050cb2c4f67ad123fec7b34fe788c23f9ac33c7672af55f8e4a4828d21953b2e2679480a77f4eec83c87b91e0d62b6193937e9ecb1ad47998f6512813bb66f28de7128a0b247d182a108fa3dfa823c4c5208d3b4e05c8f60a3f724f444a86d70ece47ecc89832b27e60e544a2901d0a323f84a3251fb8ece0cacb23893c9dcf1464af458b588c262d2b5fc94b10365afa7b3d47512823c44b3b8f04a5eb43b425889470ece66baab8ce81212a4c62ce0d525263143967488e8d127e4f8428e90e4b04314943108fb8b0d3222cc34569d9c625a72950d18108995bf60e690a4a7ab4f54b7e949aa467075491954c3875e3e02c19d8331f01596e78186e12cb53f16b5186471f89663e8d994d52806663c49f53c9927e058ca455711a806428aa8cd51933093dde7e69604b213252c3b59908aaeb0b8c845553f85c654fabb3c479090625527d8c7451f9d412616c9048adaf3c048ba96d6b1a30694099818aaca7250404396529c6b252c3b39908abdb211c69e58978fc6625ab99d20b29b247b2c63d8b9318e24fa9dcd13527715146a288f06a247028ca1d57b1af62448aa86d6a32a1960c6c18893d12865ccc12495ecaa1b12648d258318e0a245c2c59831128d4c662ef9318a36b24fc98e91b4a7df3f2c9f78f06a8bf) (q (ReplayFast.packedGroup 6 0x3e6a7cad44717395946b288f94a4e759449394f879f0e3e52a67c895299d39c67388e78b4033764d005475a66e61d2a48d49128e9596692b9658b3e71324cf94f779eee252a9dfd3bf128d596eb47965aa7733a2c9dc56c9ad92250a97fce0525fd4986a489260ad971be4b6551958bae1abc351869ea57720ac95d5101a202251acddc81f337568f61639a3cb4730594d1c5621ac42252a7d9cfb31295465e8cb8942af671b94bd95543aa86252ac9cd93912956686cd0894aa9e323c4a785593ab26252ac84ce89321155c67419570b0cf619c4a551aba356252a9f3c3c527cd65cec1c9972a8d73a34a3555cf8ec6573ad03d143340d5eae19497aaa73320949cc531783924c5aabac0b72ae9543692b950caeb3450cbac586d8ebe61b2b1ac6f90fc63cc4840598997a6594493992952d766624b1a54cf8b6e4be436b88f3107567362eb93e13399661637f8771330950fe37c943eac6b58d4a6751b5927e1a948da4ffb96c63fecbe957eb87565faa7a0cf41128646542eb965124e64a545e98ac71dfa3d044a189172b493bf6c5996bb1dfa6624a6755a5814650828cad1952ca256928cacb491f264a547a08bd32c6a3d248ca97daa4cb49e493252d3b16e251aa67cf49232a5f6a7a0d5951e82533c0b882cf25a5533ea6797c116b63ceca678167217a4cf456b8f8724e6682cb1a8ba128ee648c93e57c196b63cec5a38f93341658d485e933d15ae3e1cbe0967724fa59347cf50bda892250279fd7db1e9149969328f489e833d04aca8947122e64f4c4695689e8351244a05195974251daa67c93f049600f4050839502ce533c0f591eca1b70b3c86d564792822ea4842927aae5b3e1c9395669864a4c8ab3bcba1173a5ab2affc941175242147094ffb9ff63bacaff96769dfb2ea44a08f7b210a49eab1acf7b174249e2b5dcad71d364492824cfb701bd61f687684b120a5668ec5c99a2a6af206ccec513fa27e4d5cc3e832b0ec224f4aefc0a3075625042648087267e577ca51587d8ece0eac195914912794d5e9ab89431e66232c463987d1c6e4632c3ed35712861db43b59328a6af098c4a0513fa27e51949ab88cb118e4aacadb8940a27f2504195876b0eda1d9c4ff88c926ae44fcc3e8f0d118e232c71b90492f7a24f4b4c894902c640cc91b86d7259664dccfb9883089e662c80f839f0752119cb5d9635095621dc77e96691e324442bdec5e32f7941264a290490172178c8a357bd8d6a5ef2c3ed35730fa24f289fc93d0ece0cac89f8f0d0756580ccfb513fa6ae232c463876d0ed65194784913f2e5a1d9c89f946526ae591c8ca572dae5a24f4057824b02ce0b847a08f3f263a38dc85e572d8ece5cb489f5195a9ae3c240b3972d232a0b8479f56478bf617a433d893d015e41248b98944a27f1d9c3b588cb118e1db44a1931d075624f4051946526ae0cac8249149227e591c4a2952532261464af48949241e41342fe98992039483e71b920eaecf4fecbb35357a6ae3c343b3978322a24b2cb01893caf07028c49e57cf897a5f3a9abd46526ae251449f876d226a146449e988d342257a44a4969912814d5e3b3935712794886910893e9ffb450c23f8ffcacb30f0c7f68ec99d923f4295dc5c1295d3dce4a2900f12ae22748ff516b8bae179c9b2893ea0d317048345063839a554a77fc6af1dfd3ab6af48ead2e25447e1ca82cf07115e6645395e522e23c1ac79cfb7018a63cab3ad9c71fb14d5e19393f29dfb64dc1939699203e3bf4255893f1c1e058cad8904d239d449e7f78163035a17c423191ceb0f7276c2bf8e0526525ef2719ce3321495d9ebb393e308a9462e241918ab4231fbc3f19819127962b6d2b93eca0df4adc8374e37928e38dcc5685890b163f3449e8767342225144a084c92a8a0c9ccf999c32d322524c3d864d31b161ee48b8f61326e61eab6bd3252dad62b6d088945128e55148a898af12824cfc17184c933e60c9c6758cad315a229c0438e372d322524857881b1ab2449cb01893ca24f4b2c8629127094e56f40f4893f23925c149ab512798e22514167914d18ba2ea45ad8f3b1ef62504842927b17262e7c5da8bcb24fe4a1482896991a560b849658f0d1c0a2b5c893893d158e3e1c74d902f2cea2f4c63297db2f3256149169847223e32e495b983b19a23394837928f2aae4a4c70894f71a624a646a28d512266418c7cb916b1ee6353c69f92bb1a7a64d449f8b4722ee49d2c56c941315a55148a8933f2cb24b2cb01893cb15b25040438e372a8a161c2c4858b1f9a24f4c5696592f06580c78083ab22f15e0e4a084c90b16245c787832d07b6406425390ed11b21d9c4a358ad839a250282dc04520b568464a39a11127a62b42c4858b1f9a62b43b989172f061b5c47196b71f3a1e74a55578392825a644a45a11aa8a38dc4a090490b1616247e6893d2092245c264832733fa68447a589472b3e64dc80c987aaf9762bc781587b91b243b480f4e379c6e24f2be1c0512f85696614f8e5306a538deaa28e371282696447e88bf307267f47a5969931b2252271bc8fd2c0625040e688bf140a60e419383ab33fa3d2cb4c98ad2a3a38dccfb915112922514c89893f02ca0f74c3d97cb2a4a5dbc45385c333b651aca384e37864e250445f9699315a5474a108949128a644c4a3976f1c6d4c3e19398aab4b3) (ReplayFast.packedGroup 6 0x41bc95b8cd119ca4a3c7ba929329ee424c6988e5d1986531c1d592b501f203c47c181011e6657948215a7199863d9466795e5251e410c6719292b48f319c639942f18f632dcc1d8cd1251e4a4c6718ce5248f45646618ccaad9b250c4a58917228a3a6c56b8bd318e650bc65b8cd120db41b48ac894119c642147ba8ba9256241ba836ccb71292330c9618ccb1eea5d1cbf08cde9cbb252c48b96cb1eed4b4e82a89409caf252414791e31cae0baa8f6d4c701e15d2e4a185872e9556266eb8dd302ca68d28e3cf33238d42e649f8463217162664a2847d3131431e24299bcab4b3194ad2552182c65482b0dc93d1d362b1c56b8bd3127e45dc5a38ba924b95a8671896a11e095ae64a4881d2435396e231816b28893d4e49f86a51ea5381ec898388abc325040ef95e104c60eac7034e019ba64b849284ef598ce44bab69c4632da54ee64a288290dc63a244a3913f2771441e4a18647269541be83789469ebb62e49c5893ead0725144539682ac1f11fcb0752c58d9a4b12cc3d34728413cde79b9987127d5a86b4e8df701f154be16c847d08ad3cb6796952ea6a762749a996eea67b5944d058b48b2472d6cc9153d5a7aa5e828cbcce3199e55e6c2f96f326a75abc63d5475875a5372c7dd83930f937d60438df4aaa3059c1238242a6bf4d7cadb893ea6bf24f4a24935f2aa20b6405c98fb28ea428ac7dc93d31f6098c0439353017267bcbf6894705b251cc9af9551074e0e5c06280cb2af248ec7ad8f012c2a115c227848108ee08dcc17999b27f6465ac7dd35f2aa2428c49e8393072e4d7caa898fb0bae1ad4c1099132fda251c16c80b928e60e9c99b822f046a08dc1c2917b267a507cd2684572d3248dc8a1848108ee51e48b895d11e1e0a94c45961522c2465cb5090192912536484f8f5d220e46fc77a8fbd1c0259e48e197deaaa30e9c16c83cb079a554472d957928f245d4b5c804d2c36479c064893cad735fb41e583cd2aa2251c16c94732d72396cabc947922ea69b480a83a7127a4d7c22884810792071cba392fd0492431c12d92132b1247b496998bb349a37a472e969f053e46fa9ecd09527b23c0a72dce5b049224f272dc3cb079a554416c8e5b28ea071c8c34e5b838e098c72d52d387960f34aa890610792495c9af82d925a6693c228923708ee45d483689552ba269b409a898f07d213047f883651e09396e1e583cd2aa2396c49e80cf019a090cb6694789cb7031449e56b987960f34aa89353074e0b647ad839133de45d4abc80c51279586e0438263009a03f29a9c3a7010e01349a958fb85b21214c7d535f8172117c22d97ed074e0b649af99ef04c6586c220933728ea5ae472d894728e65a64ae8893d232f071c1249197018a45848bd98baac37098c97e893cb4e71ad42eb972eb02334f49c0535f927a09249af9810a93b13241938356afdb252c26497eca6bf270c9af83a705b2110499b9475293a644cd39961b266e02140ee92471279586ea3c82a5311658544a38df929120fec1fb9473127a071c8598249214a586c0fc5a7388c624fc1d382d9266e0e14a3a991313865274a3e8531114e4f7c88a9a7308c21be4453940313860b64c458947291251ccd2391e50e861d0446f88db207669c2d39d479246e24f2d38d03d12ad69be0a0841ab4db05dca0a50f5927e118c87a5a6ba46e3c02aa4c0b72a916516bd3941d1f294a8e89e8f1ea08f1d9c4a5913f0656411ab66c93d04925b32838d2cb20e14bc696593f6a80b252c0e69592aeff12dcbbf56d592920f0c8f15355a3365a8c9aa56f1ade209ac4a056f1ade25b544a08947280a62e449f8329064a571c24282d9064e252c195891713da419422696b908a264b44a4846711c64faca2f99732f5e57448bf92f11cb64052b6ada691282251ca0298b9127e0ca419295c7090a0b64193894b0392437cb78917f24b24bc4b6a8917202a419422684511cb644c423383e325466512d34c941010e4d544cf9454ade3251ca0298b9127e0ca4192832b2de24e2c49e56f192823c04c8697af2e162522bffd6a31e665ffab28d6512fa65bc4ae19268b4cf43b447290eaac4b38dcb125a65ad12526cbd05a63a10e588cbc290851f3d6986be9942b1f0d697e3f987e10fb93e6ebd0942b1f3569761358087014603f2d2dc8451096185a9d3c895274d482e4a388f3241554a63d698652a51434e0f090d2b0171794c0556e39d022514b4796e2a36b24fc44a91b4a957206cb7f57838172090ac4cc2a907664602802d7db344565a6cb49004a41f45b49f050e39cf251da8c0c9452302438c78055e9a4d25e82d0fc3b7343d46d628c91b4a94325143fd94a09f3f2e9cbd0564db316104cb2f54bd914e1b9c39e506d92aa574483657b5851e5ed277cc94117524214779cbb1314d3bd612481c70d4a19dcce597a4a90704a4a414ef792263bdc77a8ef31df240eca5e5677af7e564a977c767129612c49774f879f0e5f4cb7895c330c5648eb968b632de2682c85ecb4930c54a067ca97a722ee2d22932d27724c93cfe7cc8e7924f251dc79f5125ae5a4492b79cc972de560ee64b983aaddf325cb775585ab0a4a02be0d5851901523ea479280ab4b523c640578597925e1279dcf3b173d3bf679d8ba09ef73cec7bd5295a52a2e7a73cd29517413e6694a8f7aa88f511c7cc4f9ba88e)))) (q (q (ReplayFast.packedGroup 6 0x421c6f555dbadea32da7fecb6334c13b26d2488a71f9a3b247fe507f8c8e252a9e6c26b27993fe65d48ff9128165a67ca942b2f4d49460949250a92f438c79f97db292d4b2609891ceb2b7191c48b995a9df35e9c77c585d92960f4cc2e58cd976237aabbcc2d9218d3d0e16c8f42a5875f1cc1d528fae865bcaabccc652af13fe6bd38ff8aec35e9c8434ef397363bca9dbd3b727e155e6be09578ad2b1184b4a542f92965194c5d54f9a52e53e26f8c76d3175465ebe09196a7eb0f249fa535386561f7448b83271295424e4a5881b33413da6cde9257331d4c267478e931d2e4c226fdc07b01fe03eac1fc9411bba60fa82dcde11bbe3edc051905a9fd73fac4a552c58dee4b126f9cdf3014624f26f9c93f1be637fc8eb899523a137fe6fb8dff20a937ce6f98dfb20a937be49f8f01264a506ab3bd677129551864a490c92da965165ad9923292a6512950d0f3227e23628a9c13122a55e3e1e483d32f1e2522bf3c94117524214bf35915a69e2524b4c8940ac4b58944a156f3b0be50c4b795433a10a50ca8d1d1772f4e468aa7cd4f93229468e5e9894117523fe65d88deba10a588ad31cb9334c541be8378e109f7f1d747df561bac3625029a7c17712863cdc9a7894b122e37ac7fc893d1282468c7998ded281f0eacbad4deb82d605dc4a1894b1e6e4d3c78490191bd6208c3bd86ff281e566c9508946ab3724fc44a959b27c251847834deb82d624fc0bb89431296245c0b98f37269e3fe44a08f092032191c4a4893d1bd637b46f786ff1ed2424c1d980ff294a5eb45e98b5b168e2b5cc3191771f26682cbd38b9334c642145d497a12d12319c74d8ac7225a34b473c94772fb63cfcac297c126a636046f888291ab2251cc57973d18e650bc66192b130765d847aa8ccf1a7a4a3c9619778a12705dc4a1894b1e12251480c98af128d4d3e0bb89431296245c0b5893f1bde37b46f58df11baa374c7848dd129ae1a9449e934f2d46406433a877b1282251c849894b20321dec411894711c6414ca6b86cf2e663ba433a86a30d52245ccf888950dfe563ca5c98cd28ba4b241ba8eef1e96403cc6b91bea127252437f86cb2b1e5d1c1dc9093201262bc8d68ff308ee1204cb4916129b201cca76907f21da576c7d193e921e1424e4a598af12894d3e0bb893d1bda3c2479b934f128e250c4a58917228a64e4c8488252a2e3ccc4a083ab2eb54d3e9a7909312894d3e4a38f091bde05ac49f817702e63cdc8498c71195a2d1c6f683ab1ab2252c4a18917228a4d3c7bb8e871d122504a8b808730554d3e4a1894b122e451449e92d302021d9ccd788db114e2f4c3528b931f26682c5cd917716b62b1c9349a631cf251dcbed925f18ce5f0463d96f31a5a2524932958526a63a6c56b86a30d52360466194c7199e03c49478f331fa657949a790432f8e338c4a08ba9196e4a4c84296f727b5438649e80ff21c1424e65689471a5a2524849817717a605ac5a38f93127e05ccd058e7912861a945c994772fb649945cd917716b62b1c9349a632b0a252c48b8f37228a497c63397c126a624f46f78ded1be237546e98dd11cba31cca179a4718f632dcc1d8cd11ab25ddc22b846108b60ecc62e8b4716b6250c5e9893f22ee1a945c9893d158e252c48b914524be3e4cd058b9b24d2698c73c94772fb6319cbe092652b0a4d4c4a38767335e236c35186a925a662644a480ff02025eb40818c6718e631eca17983b195a32dc66889471a5a691c6c08d3d270253dcb668f23291a5cfc83792b719ca3dd2bbbccad196e34b44a48e9b15ae36041e18e571a7a330c4a08ba907664114961908529ba4ac4bd6906f2eed397679b81731bde37b40bb89431cba3d940b5893f1292229caf2894b122e2f4c3528b93168e3e4cd058b9b22ee2d6c563926934c639e4a3b97db228a497c63397c1195a54b4c2f8cc3199e24f41d99045128e34b4932958526a63a6c56b8d8122e24b4c855810112822ea467197ad34e2421489697c7196e332c66f8f7529ee604449e8e9b15ae2b1c3528b931b0231747a68d592ff960466ac8f63302139760bb8943128e3c2472e4e57a4ae5812849c17717a605ac5a38f93127e05ccd058e7912861a945c994772fb649945cd917716b649a4d3195851296245c79b914524be319cbe09353127a37bc6f68deb1be23c248a18447088235644a38cad2126252c4a387671286245cabd50939a5a424c72b9a472a5a0be4c2f92d302023974d384e579286252c48b91451cae11f469e848108ee34b44a4894b22862f4c7c99a0b1cf2250c3528b9328ee5f6c5cd917716b62b1c9349a63122e451492f8c672f8224f474d8ad71b02040407f81032f5a4e04a7b984722b6617cb668e5d19863d9466795e51282410c8428ce317523dd48968cdf2eea5edac23cbd31f26682c73c89430d4a2e4ca3b97db173645dc5ad8ac724d2698c4a58917228a497c63397c1127a3a6c56b8c5d308e44bc65b983b19a241b472e8cc31eca4b0c66595e52f3941b6639906c9caf0ecc96950939a5a32b44a38d5922863e4cd058e790d4a2e4ca3b97db24ca2e6c8bb8b5b24d2698cac2925f18ce5f049a9893d1b0225146388c7b2de6424c4a5893d072a25244a38767127a245ca1d8e571f6e672c91e8949127a04d48ed8e5f306639b473791eca1273174c8b98471972) (ReplayFast.packedGroup 6 0x2d1c2319a4931a2495ccec94a2aecf028c1d58947020609acc0c832722a264dc8c58397018a4cfc17092432b8e5d9ab59d677122e67ec3528941010e191c4a398a12d6661cc71b92f2b3f724f4cfd97692cee4b74cfd8d59127a24fc4a38cad2a7e2504bf58ceb215e206c56b972d1f322d247c38e7924f2058c9e9808704d6638469e8bd318ba3e3c85c8d811c560cac7ad91ab21c6050cc1c989f2fb6459c70f8ff91c2a4eac231933b349138ae49e967712824b74cfd8e2b217236045e98ad72e5a3e645a48f871cf249e462e8f8f1ab224fc05183ab128e1b5c656975f010e09acd168ceb103623940b18e9b31c2330ca8e92e322f63c9c06580c92a4a2b1c7ca96ad2fb6603466b8cd92216475a85cc93f01460eac4a386d72ebe021c1359a2d103623940b198e1128a44fcc0c84c9261e61e41939a11281a600c92580cb019242e48ebcecd230538ae49e80a30756251c4a0808704d668b4b3b88e5127e058c323935731ba528ca8e813f034a032c06491c51c56475acfdd2dd127e250449e98e12cee245c323894730ce1d9c40d88e5128a250449e86f926a25adc3f186d7326e3b34ce192eaa5bb24fc4a48463127a058c85c8941128e61ccbf5953f25c60ca47ad917525ba385422a933b8326473a971c26b010e028ccbf9a2d127e058c85c951d31560e5c06580c925c64ceac39c941127a59dc48b864731425acc987586198ba2514638914d30c1691e7ae8f5b27e5449e893861a9f6320047d851138fc6444a7ffcac732355b8e447921cacef59dcb718941129613241e48ffeadc756f44a353d5a7aa5a22a4ecc652fc964fe1dc993eabbf252c99f91deacef59dc4a35371921e4dc2b3bc93d2cee62344a55677927a59dc4a0894b064e577c95792372595577e1d59148acef59dc4a486d711e6577c49f81630fc62504a4e894510021be4b719a4733862502d23da4724ae5534c3999fab48f1f8c4a286f90b0e20049a9894b099240e2c39c7e30dae23cc3e993baadc71f8ca4e89450df2577c2c3880126a659dc4a489410dae23cc49f8163129624f495799c32dc6495c1ed954d268e67ecc399143087a691c9738033032648c2d23c3db128a1be426487e312921b5c47990c525c20214d239417330561ce1ed894925da1f8c40085870df21f743b499c326a6132436b88f3127a597cc398f09218a4b8404283ab21ce6882b71c949128a4bb43f188010b0e1be43ee87693386252c36b88f302c6662ca3695bb30e616bccf996e2b3f767ec8a19684a93b59dc4a486d711e624fc0b18485293a549437f87012cbe6792a4ec94b12821f8cb3b893f127a0e9c24289490dae23cc0b18f5d05b25de4cfd90c5282e0214a4e59fb92921b5c479965f33f64e84cb05677927e118c4a583c932764bac1719676abbf24fc4a5893d064e028c1d5894109926134135808723164c3c87395df027e4c8cc9691c5072e666aa41c163290641c2d34c4cf128a667c15483a7009e5912c7fd8ff34d1638e9398b6331c65254cb498cca24316fc890518b899a462ab3ed67d128938461d3938b2c8953e61ff91ceb3ff43dcd1499fea75731c46328c7b1986523cb24932f20a2333c6958cc3251a55049d58d2b12924fc4c5b976d29f1612e04383ab3095499e9338e109ecf3d9cc8b567d9f9659f478358c7872a598acffd8652b054d5666b8cd927e262dcbea54f9a08653e2997cc71128a5d0c99758dd864e0cacc5d5983928a660cc6e5805828e6014c55832b26a95dd66338c7b2ee95bde8a696f6b4572efcd158bbcaf7f379c6f28f2cb16f3a3474790c09f533a5474b90c0a7e337746ef8f2cb3bf251c7de97769c2f385c49f99df3172251acefc93d27b6385c49f909f12825fac4a589450a4e14b4cef91fb128d677e49e97eb128e252c32393eb103616dc4728647315e533c9d395771096677a70bc93d27b6385c16c93f112960b647d498b7128d4fc6b7893f09c2f427c4a0893d2fd614c44a2532fa29a617a794c47f07866922c71d8e32ca167ee226965f20ca495ccfd53db927a4f6c79480a3265d3a7e74f8e16a65f4cbc8a84f299e525efc9ed893d1e52058cad599feaf7f24fcc5c8946b3ff67fc1ed97be9e53251c4a2893d25da14bc8158f289ed3645c95a4f299e623ca478153718fce53c274ece9f1d3a1c7ac93d52522f9668ecb48bb0a7b724f484f894712824f6ccd189450a4e5fac49e53db928224f484f93db1f22251429897eab3471214c5c99a3127e3e4436b87e3324d4f6e4a0894711e64f6c976931326e2251c9ed893d348e25029b8c93f236a56f498283c9299e48d49a85a478992427cbf58327348e6934913923721894f6e4a08947127a427c4a293db128a251c3f186d711e61d749b892f91ed14f6e9ed98c7326e24f4c5c893f0fc61b5c47984c9090a3ecc19392af05b239729edd8b9127e668c9ed58c7b3461b5c47997112742631a7b4d8b9127e668c242989505b23da2c63d8b9127e668c3f186d7246a631ccd5971123c9397692b8e5d331e021497c941729c9649e74f8e9d324e58e438f5927ac72649cb2f5307a60e53c482057778aaa1d8ca334f29928e15549898f28b48f0b8c9735609929623f4b045607b346581a9eccf3127b1397686292cb25cd4c464a4881f26214f6ec4a936524ae62da8e1c223238560ae369883aa10f)) (q (ReplayFast.packedGroup 6 0x4a62928d5871a8953dea7b9298a7b753dc6a2527999a23392946cccf251949ee6678ce4a4ef49dc93d4f999f3249e27bdcf7b24f144ae6c0912aa4e33604938526f9b0249bacb3cd83225537ee6c192709ce3360c9375983922e252accec97b333955cea9d9572a9cb5394cc1578fa4ae5e3ace6c6a5339962066e89880aa531ea4a944e759cea39c2760c4cd1d8164cec998942b0973754c255777aeee251ab69d6d31291395e1e48e56a36b3a048da5191a322250ad36c2df34d95ec6bd88940b43f1334d0f50d3a1a62502a23cf95288d66eecdd8948b473075cd1c59099d0a6422ab8c58b2ae14a3e947932e9f2b59447ca5573aae637ec1dc9966a387069c127825d021e470ad2ec3ab34b95f4eaef9150a17b42f47fc5125a24a5f4ac15d2f930563c1ac02d05125154f9ec8983951dcd527662e949cb2671a84c9956c3a58e5b0ac3fc945100e401a9c3d221270e61fa96fd50f128e4b7c4a586472ab54b7e96f953f1282623c96f93e7300a543c4a092df27b64f9ca9f816301461b9c928946d1f820eac8a4940d0ff6431c90b5805a18e25129f3d2df128254fc13580a32a1e0b644a293db0dce49449658fc10102490c9f388a7200d4f9e1dc8807334a46ae06280f6a5bf251ca8792df1296191caad52df928e250449f96992b7959dea9286f92db15f9663297e5196d4876446921cb19753bcc65525183c249427a1c2e134294166cc59058aa1f543c4a0826102e24bf449e599d87560e14a8e82e101966672760c26d1d81543ea878f430b6e59dc40d88e525be25044a395bd23f64e9c42691ab064e4f9a7a1c9471e8624fc0b1950f25be2504b3b893d300a5faca41893d2cee250496f950f2fd611fc48689170dae058c40d88e50d4219e470b99d307ae0f54d349a47315e5c8c90d91bd2622663ca0195252596651cbec59d382c611fc22a977928062514b9191bca907520c8158e051e1e62bc4a29a6907ae674aa41c93d2cee250496f950f127e5fac23f86d71e86206c47286b52056405c2f29465290664dc1eb83d5235669a442698af331e69049945483927e11fc81585e528ca058c40d84552ef2500c4a291bd315e213499491ab1e16520ab91c851108e5c8c80357ebafd609ac043804b28aa0eac1eb841532955156a2a808704d6028cd1683ab290e058c267847f08aa119c22e913733360a8cb075805927e24f4a8786d71e86058cb3b881b11ca250496f84cf08fe191c950884d10c6217c90d91bd1fde16bca0191cf034a601422a992f07ae0f5420a96a734d23844784852d2f520ee48034f43927e3ca496f550fa5be25241e18941028e133c23f893d2a1e05bc0b98f5b1e86115cd009924aa1f11fc83282e105c66492d00da0107e6543a7a1c1731292250449e82e132494b7eb3b893d25be3d0c48b97689e87251c7a196772d6662cc2ef85dd0d4a4b7c4a0864711d262e4a179465099238dc9dc82cf3352664cabe8555129216dc0e68fb49e87251c96f893d2cee5acc49f84691e865da27a7c6df0e7e3d3a96fc9472cee5acc96f98b9128a62bc9838fe11c094c1eb3b96b325be1a94323907cac8f3decb2352df928e4b7c4a288a7169259dc9838f5d11ca1b5cb288cad229a31c4881881b3476553469590af1ab2243448999fb19d63e4c49f816318ba34f44a0893d17a6330c13580a30756462ca4b84c9117a67cc8a8933f26b1525e6c0949719ae3364900929d2e3a53448a5836b25b23c6486192c8a5bf67ec49e96f127e5440e49f8941127a64ec8814f5d927e250449e89493276440e49f816328366492983d307128d38061ee8e00a60f4c1cb3b96b322062514c578f5d205638127aed67722062514c5793070dae206c7ae9a3b0c8e5acc47292a111f623d449f816325be4444a78900f12ae1fe47178df131c138be36b9677103624f4c9b8e171c5e3f3ccd691bca20767ecc6e93f312793d76b3b96b3260e3d744a298af220640ac7025103acee191ccfd8f5d128a440cb598df1315e63827aec93d12820b647ae994f07966492983c9472cee5acc98399fb1292440c6f898af127a24fc32393fb13b63814453853126523eec2e09126a7f759dc32396b333f6252498391031be262bcc705103b1ba24fc2318163128259dc49e84c9227e64dc881921527ea6924c9d933f090662149a393fb094e628c70794f8b1c34ca48a35307927a25044a4894505b23d74ca783cb324967ee49f96b32cee191c49e89170b0e4b7ccfd89471036161c48b864731421d9c7a186d7326e3bdca018463335646f4d2f9306b3f724f4b3b96b3127e252423189471e87161c48b864731423d14c9b8f4312895ace49e96b32ed259dcb59893d0146251c4a0808704d668b4cbf97eb33f656f4bb398e11a5a206c8fd91ab30720674bd858e195ae24f4b3b99fb1282021c13596b3014668b408383ab128e63844a296bb34c265fcade97671b02416cbaf97ad1ab263d48a68c5d195a5fac84f8ceb18e25cb469e8bd31986662448993fd292d5aee56b972d158e5aea9fed0f73452410c28e874527f9662649e967712825acc043826b014668b4cbf98e1128a67ec1d589472b7a5d9c6c0905b2ebe5eb46ac914d11d25fac6758c7115ae5cb474d8d3d0c8e2f4cc6e951d0196032456399892d764a14d308ba921c65f6cbc498e32b86066c0d08ff9313e) (q (ReplayFast.packedGroup 6 0x5e1c9e851bda7b646f2c3fd28d24e261fa8ded18b218e34f481191bc9c5f4f6c86353d1afd24a6c89593d120354b26665953926b33cbc8c55497a51a49ba81ec8fb2079431eac390c6a3175fa494d912b1f2e4f469378fb5a51a637c7da93d0a18f44ac94690c6b3f74eec8dd5103aaae3d76b48928ca60f5ad47825809a72a49ecd3298089f6b42bc6964f7b9e763deacc9cefd1ef55e16a158efc9ffb3ff477e56fb826a378c6ef90c92df53e7ebb08deb9bd63e7cbc256a9af7e4fc4b545729928207342649728a34f1ff48d356ef86ce42cad00d557272a49ecd329a00abef25143fd95f6af5331c44a2979b2f51576e77a95daadcb5b94bca56adad5a5804b7759a9b3ce1ef4c1e577598e25dd2cfcd9f90c1d45c68118d3d27a1445688a89d322e15ace7de862d2a51543e7c48ba9128244947fc949117aa543c5ad5a019dea576c66557a9a29a4b0a708d14d2f8d44b6b4891df1a55524e8a69794b3474494cd15633972658ca930d2612926319c89656fb9bbe378cb7d542ba4e650ac99e4ffdb2465cb47fe58df9aa6637a938cd5124e137ee6a88dfaa51b3544c6f57c198ce5f02cb3cd5932cd44ae6ac912ab13b627494656efadde4a32828d05125194a26c4e9288b0775bbc944528bb13a4a2ab56d6ef25153e567ca96acaf4f5e9cb5656f5adea60eac97d6f519715f1ebe38cb89ceb495c2275087922e0e128a7d14f12794ac695896f6a5034a048435633a50258cabe2d7c5129548e61939238b4c74a04d315483a906252ab9bc47d2e6d69a6d34894aae6b5cd44a54ffb9ff625027b5c7011ed53e6e7cd9718b103375cc404e7b9cf639d2c25cdd3309546d674291b49c03376c7005281a24a4a0294cd27d2531583e9329298a1ff63fc5ad5709928e23ccb84584996da2dbcc2490fea6230504bb5519798ce465aca2d94526215c0e3819702a41f187c311920ea24b449499e4f299e5224fa978c1db03ba4bc2a8ac5bf114e3a4c74799db2a2a60e4b86599b8b4e65eaa23c6af12ad5caec4299bc9d97612c1d580871d955b4683596d104be5cac07b53d3a3ce3ee2d31da6327a6511aa2ac94b28aa46929fbd3f7264e405a89bc481343d652e4a588fd1036238c3b09052a4a335649285455940646728aec94711c64572d20c2a91bf15b761d396dcafb30bcc22959479f2a2ec2b72cff927ad4e963eb87cd2615421e8439177274a2d24b72598f928a229c6a6905d107e51aa988cbb12bf546f68578948ae2f244cb8b5723b1722d22d23d5ad1e0d5cde8a19636a62b37744a08de5262a2644b9b4ec189063b02d34c64f0ef24692ce9ccc32729385ea9286f90709520e1e496daafd7252423591f923b639542178f04a2af5ec409f9156af8b4064be2584d9282133c98a56fb9bce1894b7d546192921184a30596bb2d62512b2ad0c92caa3c12a23cb93168e511cc265a2bb456588ac26d24d2c453f7666593f12f293fd665695c0ae57352c6a6910f2f5a10dc085972aa80f501caab516fa13e45ba9f4d3e91fe945ee9929364aecf0f2cbb35a2786561d84b135767851a622a8f3c6b70d5e452ab9ac8db2e693fa6879958aa05340a44a556f3b0be5bccbdf93f12d52588ab95c10d12a957a65ad95e89eaf42accff8f56b4cb2e4c900971d345669928bfc9411e661ad41d5808722fe5caaae3c805234d57a649f8b4722ee57a29e5d2cb28895dd6bba8cb6a1e760e426490f2af97229c7ec97caa7ff229c9ff5563a58e4a8294ed29d20d544ce13180b9337d49466999251215e561c89959d79a664942b19c9412c66421ca0e9446adef31c4b7b89449f5f42bca7b56339bd6250299ed27326795b9e77e94769d9332b4c30587fa4de3e5aa4ec2db1eb55d7e1d5975eaeeb5dd4a4e57b5853e5ed2b72d4472c45581e62e926ab23f5f8478e914a9ea33d44783542ba85659427fdcba921c63fec7094f6b8b0a3daaa2bc39528ae0e42a03d04327294b7e69e9690acbb4ad47c157d3afa6543c4a3875d2cba250496f9699129159764a589173175426649f9099111e44f2a3ac0a328e950aea1599f4ae9b332cc5b9794a24b3e1ca159124afa74b7c4a4950f2fa6251cba6965d127e3ca423194070c8e23f43b088e9323e581c9759a49128a54948a186e72dca61fcd048ec92dcd501eb2e893f02c64b7c4a489411296577c9fa565dafa6543c4a3974d25be2524c5c89450dce5974a03864726fa3f34c5796092c663ebaa03d65d064e252a7d7d37d06660cd440386a52e9a3ebc98e8f0d1f824b2c9a390652026681ca03565daa1e251cc5c89452fa65d344a092df12925974323937d1f9a5a64b04565daa1e251cc5c89450dce1a94be9974d12824b7c4a4894b07925974b6d99d7255e577c0f1914925d60d3ca0183f72412558c9e588a7268e571c3f7987f213e3fa48f3523985c24cfc91c4fe99e723fa498e9406afa7028cbe9976712824b7c4a483291e865e04c8657d3aa1e0d24bb3d7672fa6543c4a588fd128e689c05183ab22f5426649f90990b623f74910576792824b7c4a482e305c26492be9c3272fa64b7c4a480a31282621c1d5976730995f4e96f89491282028cbe950c7a4de3e5aa06d29b29ee408c69e53db9a624f6a94ccc71128a453494257e598ba5f92899d12b1aa23e5c899926eab8349ac67095c09f07337c7c15587ab0e) (ReplayFast.packedGroup 6 0x53fc9d88477072646ac254904f22f63e04127982330823c12894d5e1199561061109840ad5f4a3cb57985eadd34a4cb745371928e1d743f19617201a250cbe986b70d5e27a4815998526e244a498998f10dae23cc9b194ef2a324254cf4968d29b246d4c1487b10f5654a47de889f10ea2234bdc8f150b7e16d48fa91a10c2a5aac74c9897339a0b24c5a9589310a0b94147828d23d23c12ba4d2c32e925bd2944d289286260eac0fc481303d585e4a286f9201a250c4539617295641d44a48f330d6a5d04ad356e18b16542aad3c9470792021c264900d12865f4c35a8f33014667f4c3c83ab064e503cad396e132fe393494f9801293e0dc4bc85741928e13244a288a70df244fc47483ab014661e41939803300141d6b0b8945114e1be44a387e30dae23cc1d584c9201a250c35a8f33014661e419394173001589605195a6a957585c264900d128652ac4a49625122e41d2b12d61729565894c8a9740ac4b5894b0b94ab12923ccc04390d307a63eac7f55625ac2e52ac4a4962508c6251c1e980870992251437c8f33201a250ccbb83ab3406670ccfe947f1bda105c22c5625ac2e52ac4a4900d128624fc352962520515d061e984c9338667f420b844ca957251c3f18f33201a250c04390d30992251445386f913d240aca55931330a61b5c47992ed1e063c24c1491730a5e3eaca3f94e50772505c7e7930b25f21c64ba05617a01a250c35a8f332976427ca075977922e38dcac7547f9e6640344a1808721a6131c35a8fab28fe078c04e9976a76b26548e859efac5a4fd2924d00d12861ad4c839420a2df3a4474680ff2a764154799916eadd34a5cc3796e8a34f24548d356e9ad22659cb745497a256525a9ead395252e5cbeaab912b2d22525ea4b8f96a3fb64547f256e9a51a39c47cb53499286161c352934920f95b969eb8cc32dc965de0438f3332ee52a281fd00d1286013404f8f64acb72514afb93052cb55786bcd9765abb65d24bca558186561d9cac05407a80e555aa4ecf331d51539e0c5909f29cd415e82b8946a6f34de4a4e9014ab0742acac19764a357490c04091aab3bf1f8ca1fc77329de50fab92c2452e49447e1dc87fb223d5706bfb928ca787427c29893c2afdb549437c9014a06f4f5c964c945229a642cc30939525913d9e7b396012a7159c61ca82cf25ad55661679558a01b25048069671206e24fc4a089472fda56f281bc93f128240dc4a3935f2b7940de81b893f1fc24034ae08e370c8e175c4a081df015e25149dc88a71ea6542c781894711d244fc2aa919328ce3adc7e599df064e1324af0903f0d6a4a1ca9296e8b3bf251445386e733be1e5c2949006a07f25144538531207e47f4b97500dab822504057894b0c8e403416c93d50496251cc5093f31f1a0ca491d9258aacf5934abfc84d23654f568068941127e251c9af95bca01b2504adb95c11296191c4a398a119d640344a298af229a31749ea88e918e240dc5ad9647128202bc49f8b4722ee3f84ade8f9333ea5b9c93f92852afe252c49f8fe10d4a251c47486471036559c8da91fb2d4e3adc7818691249155fe696957f128202bccf785d7114e252c9be97a328ca216c4329052b3df67bc9da82630756021ca4381050206585c73582e3333939ae4a084cf288a41949f1841708324b5473591c4aaff34f474d82630756021cabf91331fc2175c4a38945315e229c47486470d6a4df470297cb28ca464c2aa95770b22519c8fe9798a2672b5c899949f30c65eb477c987f158e543a8f2d2cd128e1b5c474934d23ca1554b61599d9eb66672806c9472b82252c32380af314250829eac94b128e23a44a295c10c8e250405790370ec223f4aad9609335e4f544a492570d221a3c806824b02ce4bc48c3500d914e251c474893f1ea65794a8599df1f995b0e37d96c32269559e49f881b2ace40327b3d53932ea335c7b38cd8aacf1474a6753b582ee02bc99b99ef1e86021ca8e9479276a0314ab34f67ae3a4ad43dd8f66ab8351244a058b7b16e570296bd33725ad5cbe9f0972f211e3ccc88452919c6247427a8d3f91ea15b96a038e8f1fb949ee661939524f64804b8e8ccb29365b92cbfc08732fd453ea6c914ea4f332b44a392b724f2555c948959d231561fe6389649195a251c99793d730fd46e62db8947112a1f8c36b91b930854a1e31092869f7f3efc4a34fdd998632b44a3939524f63f7482158efa1ce63ba92dcad71d36496a874d0af25193bb677690e8b0ff61fcc5b9796a80f32b4abc93d72e9b32b44a3939524f65d348555263b0c63e7ac56c94908c604dcc5693bca37346e449f5947a67a2d6ca4a9946a83b2b5cc918b5b3236651eca3941d24c546e628e91b89f7f1f8c7df4f7f88fa0aa47bf58f191e61f8c36b98f0b0ff5ab4661979730fe4fc4a03506b8fc61bfc36591e4af2f330c961989d30fe555c93d8cad2f2d3c6e9368f1b20d561feaa0987ea06f05c4be990369d4b251c3b39903212a3a92923d851248e49e2cd6cf8726ed64064a587673201480e28e9202afd75facc195783848e059cbc153d58d0e55b2d00d175264a5b3ac04ccad30114186a3c9060b0ff5a44a7b987eb1f36994b5498f8a03755e48289541252e44ac80d926f251a6804b4856a9af7e3ea4b5493d4a593555cbca92c8b1c3414466593952a8254e4c3791bc9be3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c9dd944aadb35b64c46832701723de489f92bd1292238c36b963f1f162254ac6947d03aa0924b3b8945075a4dfc805917d29da3a9485f8f110c423a743eb8eaf103656ec7dc88d928a63cccc1c961d2bae389487d500b91c61b5c1d6937f22fa5a4c80590beacef59dc966901cadb33a4c95e894911c63e2c44a8e971d1e51427bcd13f257a2524471988d2c7e3e2c44a8327049202e47bc881b26253de636b88951ef25b62b1fc32705c22504cccd827205d3e2e49f95b7128151f6a3e85d71f154af6b4c8940a853251cbfc8f2d0f5e4eec90690ed28513de6a768f79312d50168a1844ca15b3edc02392d29de725048428ba917265cb494a95ff1de55f36ba98940b0bf4534c2f54fd88fa53f291dc24924762502b88c8953042512abe9d7d31279498e7c38b5b22ee498aaaec8952aba5c42894d1292a71553670c8ded1eb55ece0e397a49de73e1c7795313b2266916d228946b2eb251c3f19a44b137626ccba53d59292238c44a9a4592921b5cd22550585c60b849d992cb1eb601c4a82503798e240dabb6d0432eda4f52941d8b916b556c6080803904a25214a1d9913287940de62e9285206d522e2eb948aa76b3ce449f8251276a56c2a45c5e7291546e649f8469007a4742b69c7b30f6a60f2d15cc5d18e2330c656986120a2550494b912b1f2e49bc94696912aae68acb72521380e603fc9095419927e118ca0c56619d36598456b963326865f4c5ad4e55995a028c99795791ed350b462e5a65998654e4cba9a651ed138ce7168e32acdb59b472a96d2afa74034be98942b12b4c5c7e054838962520a910d41d2bf5488e563991b1ff1609649f8b471f26682c8bb8b5b17a649a47fc532d927e094499658dfa57e2502996c03d265945c6946917131bd479e80689432fa6452c8f399ff2b061a843308613304a488abffd7ff2a754afe8068943257e175c49f85e72442625491091b9201a250c95f85d7127e56ac94183b3331a178c2f285e7010e13244a489471e621b5c4799313308a4ca4a5993051e965eccaa683532f9a42b492c90c506ce3c449835221a44240344a192bf0bce175c49f99c327e948864a2900d12864afc4a4894725da4c4c9945617927e585c91052bfa01a250c95f8917280a4af2b0bd0250f72483a95fd2bf0caa40344a1961733324afc4a3858b0c863cc4b1f86cb30ba4b0295fd00d2c2e464432e900d1286585cccc92bf257a251c1e4985306560cbc1969227201a1b2cc2e92c0a44f53bc7868deeb0a740344a199991c6e3faa95ec9470fc646e4b0b900d12865f4c4a495bd11e640ac49f92bd30a627749138ec506560cbc196894526c65adc99292590ca20f74afc5853a57a5a8c4a395bd127e40344a18949205623cc98991b9010e1324b0b99990b16614ca778f312966251478796b71e965ecc1d9974b2b560d4cbe690c5264a49641b39306a57b251cade893f201a250cbe98949205623cc3f191b92c2e464495e89dd1d8a2514cc695ab244e0cac19793632d6e431499286592bf14af680696172322251cade893f1286252481588f30dae4c4c3f191b9010e1324ccc92bd30a653bc79894b3128a3c3cb8496b71e965ecc1d99259264a19641a997cd07ba0784b5a94d32d7157e6b8895f8a44f251cade893f201a250cbe996172372252481589dd1d8a2514ad59283331a245c989909511e61b5c3f184c9244e5264a7a925707ba43147a594172a9a53ecc40959f29b23c0c880982929953b164a49313212a23cc36b87e3010e132445392ed1e063c24c14852f1d8a3d3c9a89417065653927a7d67d25f23f2c78383b30dbe3d3c90c90ad29be0bd4178832f218a5a2aba5d00d33325d2caa294dca37340344a191b932b625241e4846323fe45aca929326a2d740344a191ff32b625241e4916b2372251ccad8949201a250c8ff85e70bae118c1e4875d128a4dcca5d87fb213e65dc0519a3f33de113cc4296db06fa4cfc1ff9055244e473c08181050986398482751ffa01a250cbe996172372656c4a491ff234e0f244a3875d0fc6028c16c83ad242a67bcac499c7337a551cce897dd08ee0e4c8d5890f0fae4ec4254904f1f023c64127825f303e4d2485d988529b252248f798452f7258a4771913ca35740344a197d32c2e46e4cad894923fe67441e499992e9616242c58e372db612a48278f8104be41548d5909f24b23f649b651ff928a1b9c37c87fb114e47fc3a187411286251ca5d8529234e0f24cf797dd1f7e16fc9c68f5f1da23b3c922894311f266dc80786a7232149164359245121e4a8c7b95245928a1b9c37c87fb114e47fc3a18943128e65dca5d8529234e0f24922962d1f8a5f748c895c91f7e1a9c807913d21fa23e4c16595b928e1d7436b98450f321e7404384c90f621f8c9b194d9262640344a1902b32b65464b2098d9212a3c241d99353255e490cb4d835cb0bb194c32d9190a48b49149fa82e3267e6172b20d5f72a3167be1bf99eeb3a309bcce85519a05654628dcd617201a250c49f8f530bae1a948c896a30c8e13244a3875d237259044a45371af365d228b7d4dd1a9a5fdcbd6883d22dd585e80689431e661ad4b0b9371331a132404383b3207e630497080472952471c71284c9238e0c9cc7758cbb196250a9b8d3712d322522c0fc3c9303e0b641d680a328ea4854cf799bd2a76) (ReplayFast.packedGroup 6 0x5596a9f893ca71724f4be9825102c6245c9c58941128e1d9cab290ed30b2502c48b8941128e1d9cab290ed30b25c2c84d89171282550c49e89470ece559487698592e164c5436b881b22ce62acbfa89412a8624f48b389470ece245cb8598ab2aca43b46f096b7349a0d9c87c8944afeb3c14bfa98b9349a2512a05c9493352502c09b846325ea59bcca692d91e1e54840c5864f203262e4b4f80c101864c744a28f6b309d5fd696c825102c65fd2ab2c9470ece550c4a0938b127a48dc48b91672aca5c2c36b88e32dfa5f4c49e92373386094409b84632d3264348ba952130ce585486b56fdadfa3fbc098812931563c04c2c8e0b053a5adcd2683672cf62512705c94711c6206c90d887b0ece2504be982511c163c44c1b56fd927a5f4c12896fd133e67c40f756fda14a5bf4b519866aacb251cbe9893d128209440b189493352559409b8463133e07b4a9080731e0a6534c6898b90182030c4a29a4d309d6166b5181cd335d435eb5197a4afeb5fd4128816321ae61629c5d53f1279459e49e837b07020c9c4a58947122e25048b3938b2f0225142c38f44a2cf0cac193894b122e25044a383251eb6437c0a1940b2e16459aaa1c9412a86251cb6281cd1296245cb5198bd2d96162c7bb5543aa862524b6296a31cae07240e592cb2c222512aa1d6c5039a5a8caa156c5b3865b12a05c93d2fa609444a499a9026e118cc86952100e25a7ab62d6c52816639481a893d128e4bb4add90ed2a7e6452b62d8e5206a502c4a392ed2d8a24f4c7290352c4238040b1989528161b9c3fd89470eba66acc729035127a5884c47953f127966aecd5977928da662cb529217312e65d484f8e991bb24c14973938eab77251c36b875d026e3fbc37387fb02c656eca01965f33164d142429257243621ecb5b8fbd0df26752976d2ed122e60c47ce56c5927a639481a90ed2d8a54fcc8a562192965b14b105895a7ea625281ac93d04a2058c4a499a9026e118c96c818b25d600ccc9358e5a81624f4be9825102c637746f18de5287259bc7058fef0252252487698e5128e1b5cadd9403206a0b8c9f292caa06b4d14cc589490dae1b9c78987fb24ae486c97c86f933a9502e49e894527160b64a0590351292649cb08540baaca24f44a2938b322a121416c97d304a2058c40d99f1296a07bc7f7965f2006251a81ad0ed2c42121449e938b05b2623ccde56219296245cb1058e5a1da121449e938b05b25f4c1288163287259bc7f7812927ca6394a0190352b756396780900131ca58829f2c0a927ca3f04c4ad94b128d5886b10894aaacb24f4be98251129266a409b84632a425e92c8ad7d304a2252cc8a9565218a6252c8ac94b00e20cd405498db03e6081487559a987562524cd4893d2c3e649cc8a941b05c60f2c1e693472812427c231813704a200cc0c5940b0bba11449a281930c4a66c2a05d9a9324e645449e82e312920f2c1e693472812427cb0f940b128a118c09b82510066062c1e4894b122e506c78492572e8e3fdcb1a9781010e175c31288a71f72185479985c301ee5ec4c1c84c1099a63b4c3e8f811cc64f748f05635ac6a251acd4d9a9127a587cb36894b1292695c48b92f50c9a251c9778463315e677c80c83ab010e3c24ce18e4923c6393c72c83532cf260e48b49422b353251449e923712920b64cd4932522d25852cd4c94908c60b6422754239cea61f2724c93d2c3e59b44a5894934ae245c97a864d2d46251c97798bb0fc643b412894891c920a2c729943d22c2508c49e82512c3e59b44a589171292695c4a392ef31764bd4b5187e321da5224a1e91610516118ccd493252dae5834101974505b239d2ba2d56f074e6962a11c94527ba677c1d597ab010e0d4c10196d6b4af2524231813734ae4ef2cd4d2371279649e49e8949246e45d2a05c2d9322a502ac7ccb9331f1449656b8e9b2249383e49f8e0f324d5eae03897aa9d9325148a68c7118ba330cb248ec93139541649e80af1ec2541449e4ebba6de4bfc79c9418a3130924057918912814c36876930d1d765adab69d6d333521ee4cf351a1a34224f2c1bd837284546868bb893f02ce5d4c4a05505a4765412bb1c9490daa5d8c90d59a9ada666a281ec8a520793b6676e8ed9234158be80a962f2e8958863b996209c97392c7db5113912a444ab54cb932d5137666ea8dd9129643146ed8fc130d54006800894b1baa37648628ddb1f564cd44a0517da66a2502800c93d122e250c0b390011281649e86191cea0d7251c44a906aa6eb4dd4c93871ea6df4dbc97f56a9af2a5aa4af056d9929222543f186d72376634c3e893baac7f54949ea504db26a66f2b1bd25707a6229cb1b57cfaef664dcbe7507ba0f6511482689449f17500c75352bd927a4af44a4832703aa02e4c468f8b2c7e251c36b96d9128a0eb49bf917d1f0a623495e89491f16225419396d9128a4dfc4a386d72c7e02e41d6917d1ef243b43e893bb2d265634a3e8949112a546cbbe89409f0b634c7c283db33322502a3ed47d03aa3a747998fdb2aa219cc8724f79864e251c7bc81d523320f6cccc89409d3b188474e8fb8adb358fc05c9151128e4af44a4988d0dae3e2c3f186f92db243b4c69c949112a56ec8ec85b331a55b664a38f79064e07548cc83db333225027bcd2bd12923e2c44a86d711c644fc7bc96d90a3a)) (q (ReplayFast.packedGroup 6 0x454c1d5825101465e94c79962b25a55b2e48b96cb306261c273fce7f1cfa67b29bdd37b219159b6b8189472cda5c0c4a39a5511d2643c4a05a55927a04dc23182512e06251c48b80a32c865be40449603271625041949a5524ae391c8ba932500665024845941b20ee062c84f85d70c4a185430985c31e665ec4c1c91192a1a61f4cd497a4b4ab580c2319169089d59b64a488e3321e2502c38d8af2f895c0e193893d31be094405196432df20224b019703128261c44a483c9127a028c4a398df2cda12c412881cd34aa418cbd28fb7007247aab81c3ab264625040e6969930f213244a490e7249667c41b6948521aa3c12c38c93d128e245c051960330e219344a09a5529fe2514b8199deb0e3245caf75643927a0cacb218767128d590e4a589412c8605acc825a41928a11f4d20565da56259749e856f9adf225026facf330d6a37d2b7cd6f930e2643c4a35311899e4c42c87c94b075624f491b990f122e1d9cc5d99af30b2649c327864d04a2021c051909529da510cc578829297e25148cf9259201260e409483532b8a07dc1bb963b343a5bbaa21c94b0ece0eac49e9237321e245cc5d99af30b2649ca76864f0c9a094404380a3203253bc9948f091e0204a40fb9443014656c2a21d0b333525444b8590e706ee510cb1d917306ce61544a259278c9e1934992893d04a2028c36b8949335242543658463026e3aecb3790191e123c04b6b99272d6a425c7db96ed2ae15736b5195ccb21f252c48b8f0f321e251c3b399af0c9a193c80c92cf29b24b04787932929de0c94b0194890dae252484a83cb2412446c7a589452d061c548b952cf9e1e24f412880a3122e191c326864f332e4064a779329290a1d9c49e825107564b3c3b3832533520a743f190952b5a4574ac797d50f3259e2967d69f1e0a2524a9b836d2d6d643e4a3894b122e1d9cc2c56f9875624f405198711296245cb0190ed1282021cbe7894908c6251c3b388e904a256dccd49237026e5d1c8a996f9213e24f4c38894b12825f3c4a4894711d204dc91b99a92b6e09443b3808721da028c48b962b2f4a42ccb5181c903da53640398f0528261f8cc8780330186437cd168f0f259d643e49e938b321e252409b97e3291637bc8c885f71f71643e4a4813704a2118cc8783cb21964ef4a448e3123a2175c9088fd523221f6471456f9ace645d4b7c96691e1e0c9471d87e32cea5a8c4cf81ed29b201ccd09975b20aa09bc08097eaaceb04dc12880872f4a4294a5a810129b203f490281ff2cea5e4ab34c13704a2437cbd290a52dae04040fd80fcafd75fac7db5a13922e684ccac5153929224f409b92373352094423180870756028c4a589172c063ccc35a949f337e68b478297a5216607b406280c322a659a449e5153a64a454c0c5976b1c6260e4a8693bca59f4b3ccac4e298bf61c82c87c13704a2118c9928def0316175c0d98fb8a82758ac49e8949026e0944cd490b303da01cc78297a503925a8c84f80e5040e252409b893d04a207b4a6c92370ece118c04383ab122e1f8ca0995ab24b245d47ad958b054a59d49025413929204dc49e923708c6028ca5d9413128a229cadb893d04a20ddcc87970d200e1f3c99992111c51504ea0983253432432aa09cf01006650eab3ac7b106b958ae84f8949127a04dc91b95b704a2118cb01938b007201046fb962b22ea062c2eb9571264a3c3cb3a9516af9f238c4a357eb9292118c09999af21da5fac8ed5905a46e6412c38d8712c8725045d492bd17a64e2c5ad893d31be2e4c79d95ff2fb63dec93e9643064e1324b0197cf127a0c9c05194131282021c26481cd246e44dcad590c5094e64ac86c57cf928a200429886f9114e5c3490b5643899224f4c6f81cd2c8625241939237210a09445c992bd17a6580c9c58ad707565cc4043992318ba32b49bb948f2c4655e4ad297cf28ea56acd39958b218a3c048739335025242cc9cf57cf927a32b4b01973118ba251c05184c9039a590c6958949128a31c48a686f927ae5ab4bca92472f9e1d9c3ae87cb208e48d44538cc333fa34f4c478ccb1e9642bc84596e9301e410abe7c93d2c06251437c84c931be0734b218949064e251c36b93312f9e4c8c3f480a32826094483c943d27764354861893d31be073412884c92c86252419389470dae580c99187e9266250f486a93bb2e62251437c80870756028c6ea8ddb07b63eb4a0290592e6e650c9e195152cf9430e86197370ff640e445396372711430e04383ab01460c9c91b84c904a261e487393c129460db478280411bee097c13780391e02430ca8358719282132449e81cd2c86252419392372c0605ac0b29325218a251c7d6923530e268941d59731331a021cc3c99fd2d6e650c4a287c11c765454889972ab44b24f44a081cd02ca05ac91b90c51f5a251cb0183270992590cb9b9322ace705ac0569408b4e724f4ad5988f128e028cb01903934aa53fac67d8cf34e5695648b875d127a637c0e68251257a580c3f48375326e5cdc2319a55096259cca5a9a25264e07fc10280c5287a65b407b5737927a64dc3f489170eba580c4a4976f11c6457c3d599bd22865cdc4a293b929424e64a1f5737927a64dcb0189171c6e57bc40d99850c9e4064cde93292e6e691ab01d9c312814e2e9c5894b127a580c9c5894b22ce559486293351281) (q (ReplayFast.packedGroup 6 0x637c83f565d995a251c49f9177168e51a4639965c9bd360e47e6987ca08b42ccaa98e671e0a3edc78090451bd250ea833c94128922504833961f1f9e1f3caa2893f0b0e162ca5299c5337e51d41d58f3320aa175c84f9400a0cf3f3cb0f8b471f262b1cb288e791f3248dc842906718ba3fac3ea87d90fb61f24aa2893f128e32b4b1696991d62252c1bd832520c22ea487185870b1663d493f8ad7313e45e471a8e9b205e2d6cca38d2d17a6468c8bb85d72c36629cac295a52af23bd4aed96ad248e4a4c47e99af11f664046618b9319963d34cda92b5237a3e0c66c99ff208643c43c18e9f0eae4f4a758c9471d623f3cce18feb0faa1f6cb0f893f2d32252c71d8f4b2336587478792e5053a622c50299cb30ce6404bd987db0faa672c3ec87cf29de4c748e58945114e3eec2e0930b10de3fbc789977323b95ece4a182492f6558764a39545246e41842c383ab010e5a643ed8e3b1e96252cce18feb0faa1f643e799cb320258748598e671e024d3c96b952aac5b251c7e790671fd660e43ec87db0f92587c49f89490dae3b9cb1690ed23f9466e71d8f4b2d32252c7e7923733863fac3ea87d90fb65514b0f893f24ae45d4722919b2dd63f7cacf934f20c23b9446f94ef263a23ec2c383ab010e58742e090b32a56427c91f804d2e9e1abc8504e3bad32252c7f5983911fa5712758ceb11c7638fc72094891fd660e4b6d95c511fa4892758d0670fb21f24b0f893f29124e8c91b8feb0faa1f6caa290612db63ac480692bf129665e47a98f211de21abc4a398452c323ba476d85571e553ac68338c5d2c3e2d1c7c98ac72ca239e47cc8b9328ee49fc3ec87c9127e52249d19237210a670c7f587cf2a8a3ac44a48d2d2d322ea49bb98a7291e251c656975506ee0dec830858715ae627c74d902f1f362f4cc0a96892b4a55e477a95db2d5a491c949917916b648a410d904501fe399cacc943aa45324fc8bb97ad010e3a6c56b894b17522e4c8428c5d30722d1c7a692b7336a48a449f91772f5a021c74d8ad717522e4c8429839168e3d2c3d28cc306a6394c859997d21be4d3ca95804d128a31c48a68ff51c5d48a693588fd34b242cccbe90df269e4b5ca955755a9123ac44a496991f9e48dcce18feb30721f643e7954520c2161c2c583ab010e4c8cbaa92291eee3d2c96b9889317d48a6c1c8f0121be45d473396cf23ee48a40fd94a2adb743b483387d50fb6672cb16c7d90f92587cc69893ea7eb54dc1b696b6a2f3021c8bc9924a4d724fc8bb8c5d168e2514638914d0e8a49ac8218f831c5d54ae82298bf01f254ac78252d7a13e013490b914320c93dde7bb95c4aeab252c9a78f011cce58748595061928609248304eb1a0ce1f24b0f893f1f9e3facc1c87db112a3cf44a391fd9c6a073419391fd21d53f3e2c49448a3fb64dc193901ea0cf1f543ed988d129666bc83387d5311a1f6ccd790ed12963fac8fe82cf08c2251cabd88e91f9e3ac414791f9025e5154baa4eb188c21f54c4687db335e43b47f591fd128242cc73397551e1e0a348fc8fef311a252c4a0961f127e51242c494ef263a3eea833d9e11291515619296149ccf07247335671ace25d4a7e7c3952a8a53228fec7d5311a1f6c92b919b12963fac8fe88e3128d47f64a483cb079a5d564a588fb1dca250416787d90f9e5514b0f893f128e48dc46f8f01269e5d5484f944923fa4b444a28fcf114e485c4309027201d3fae3ed8feb12961f548d2945520ce3ac44a18949072a495caac82cf25ad532608094c89d6316242c58fcc9fd762348335455a0ce1f543ed988d28a9419e8338feb0fb61f548d2894b0b12162c7e64feba8922502cdad2b7336938de9eb96a8aac7238cab15067ac3e4af44a1893f20ce251416c87d50fb20c9c9918e3712824c4e1939699205a4cd44a490ed24ae22549895067928e4af44a18e37064e419c92b93351281419e95e8943064e587c49f85890faa51a4a77931d0b82419c4a483c91fd62502b0fd703127a587c4a0560382d65052b81c9472e06252c19396032e062504876902cac075c0c4a596031d6225249fa8eb12e06252c4a483c9096258b4b6d89409d633ac449e938b2c065be404496432e06252c8b287c70fae400436b825101464b04c6d932527ea4c8c8af8eb731a645f492b83dd218a3b3492c8033281225149d291d5213e5c3a960d703064e252a758c93d2e0662344a55165a2ca66147589643127a5c0c4a598df0dae4af4b7c8eb725823aaccac8f6d0ab64a947b84eb1ac8624f4b81894b31be1b5ca7687e322ca0944b7c96032d463ac49e389412bee24f4b81894b2c861b5c12896a30fc6028cb018fc706ee58b4960914f20f557deafb95ab2d6e623c3cf879b338e57cc2e0909530d957de75889452bee596ca5d88a7260a3b0ccdd85291d6e51c2c36d1652c865be4c3694ef0fba1e5cb5b5165927a5c0c4a598df2c865be4b0183272646459475b8eab1eda156c9528f6eae075c0c4a3966d12922504471990eacdb2504b369703128e245cb2196f92c0624f4c5d98272646643c3f490ed2f9e454ccd485870b225c6cac789450e021bfcad59019266668d2cd4d703122e251cb2198bb127a643cbe790ed22a60eac09b825101465be404499a9133e07b406292d3282603dacd4c917128e590cb8198bb127a643cbe799a921da) (ReplayFast.packedGroup 6 0x175c45386b50a62184c31289412f7a3784d26937d315e5f2c80c94651c0a3c2c1ca83a720fa5b2497b9015071e535c2fa80ad064a512c8ba8f0121be5d1c230935d025e115c24082fb23a602fcc7e81f6a7bf175c35a85312642229c9ef86132bfa40ccbde98f526fa62bcbe5901928ca381483e92f70bea17cc7838fcb0da21b7c38f87eb2e76444276ed7e72bb54e6e35a85d722ee670c32797e71dea576cb5692472a82555ca7b912b1f2e49bc94696911a7a6904ca893b7a6fa5f2a824c947074e0e24a3992cd277542b66f08ddf014642b2b81d70320920b646e88dd701525b72824c2d9026e09442319703007241240b29169276d41260c58df72ce645d422754fba9f64122909d213273542364a386d1211a3b743f59078b387670c4a052ed927e0594c5659c3927a028cce1893f25da460440d963ea5d7238c40d86d7112a4bac17182e1321a5fcc97d5a65aa724564d3259c3927a670c193924333860b644a2933f2a4a46044a3893d0dae64dc471913f25da4f1440d81652d6a68e4c3c9819342267cc925976f06da3b34a6998e729c653a48185243a59601c49215a3985b225148c093c5103668e42e194aeb38724f405192ed22a164de4a3993712794bb64a392ed33865a64193961f127e4af44a1893d23024c8c48b88e3227e0c9c40d83950fd2492c98996d92e261e14327889531ea3c4428e94db25421c7c43b8845109623ecb9490271e4948ceb0f893f127a62e49198944a5db587c49f92bd1286245c49e91810ee64bb41ca87e924965c4c4a38785330a2254af78f3d20314bb6976894505b224f4cd9849329fd66ce976894505b224f4193923730ea66cc80f52eda57a250c8c092ed128d3f4e35b8fd2b15b24f449f82513159392ec628b5b17a649a47cf5181ad322522b93c52f2e4e17cc7dc5971a9f665c48c082ed1c95637ec6f893ca78b4f1449e9a3d05b25eead1ed69912924af44a1893d278a587c49f894711c60c9cb139a3d1d4a3a0474495d89c97392c82a571791fa2294b8b53c5a78a028c49e53c5a78a24f4ae5976b128e44fcc0c976922a25a64b1f99132a4a252441288231d595daeae593c5127a5dac462963eaa2f252444a9002ac7f251c89f98192ed24544b4c99132c7d572e9e2893d127e64d48a8576b875624f4bb593c5028a0c9c9dcd82733ed5dae95e89430bae2514a8592bd1286131cbb593b92b954f1695e8943127a2514263961f20ce24fc2eb93c51e1a0514a85976b2772545a9e2c93d01464f147e0893d128e4af44a1891720ce25148688f01317a64fcca950d180e243429e2c93d039a587c49f9067257a251426383d31e1237541718327278a45fc1d598eaa2ff251c4a185d7122e3a94c5e99031d1245fca8b575fb3ba4eead29d1a320ce587c49f8941263e670c4a19a532d46193c326968f2ebe028c1d594b1279a4cac84f984b12924c64981584bb09648dc8ba90b6aebf25048d1931f128669344a35a53a346250498f8943122e587c49f906734a648cc4a3876730ce66bc4a490ed2cae5d7c4a4974712823b0498f91a324ae455c09a8219027e4c3c05183ab010e65fc8e28e7f09824f8cc17842f23b5455e4a0894923464c7c4a199c3349a42dabafd0f32c0a69344a0984b0146021cbaf9156a61f69344a150b7acae612cc278f5b2c2a6492c27c0a31f6e613a919d1a312825a644a4881b128e587c49f8941263e250c8d19067122e48ccb4c894911c607342649a53216e4a8447e9a4d261d48ce4a09699064e468c98f89433386587c49f864f26264c8a8d1c6f9234648ccc6a91a31296520c4a058d58f86252cb0f893f311a25244a386d731a643b4c6a5233929648cc0e68940a467587c49f894b2466251cc5c86f92346564c4a4889512821324c829335205a4cc4c259257261a3ec48dd51a3864e252a833d06712814c4e1ca8ea4a0cf419c2c39448a0cf419c989969920cf51242c59067129640648d187d91d6622e4b9e89469d67468c83394490b163acc3ea87db1f9b252c7e6956ea347468c4a494490b16419c75987d50fb2587c49f931312964064963894711c61b3c82994d51092487a989d9c30756419c75987d50fb25514b0f893f064e62341c88ea526254c0e9819018a3470eaca2490670d1219fc2c58eb30f9e55148d199c5294a51d482a909f2801468e8338fcf20ce1a2c5e9961f168e2b5c7c3893f1f2639e4a3b97db313e468c7cc927d2b0a2b1c2c58cad128e45dc1d58cc31d363acc3ea87d90fb61f24aa28b93210a5a644a5901917525f9c78797c122f25abc5ad9051208a0e541bb8c5d0d963d34aed93a3256e4ad492398911e5e59744a590232c4e4e0c9358f4b2899597669e8fcd315e59749e88c73316e410a822d5450756162c833969912964064787917916b65d1c91b908517261a2433f99c3010e330c75987d50f9241146f2971d1bd2521c26790c90546427473f92d529820d941af8e5327c65b526f4d0670d162f4cb0f8b4715ae3e1c49f8f931cf251dcbed989f23463e6493e9585195a45dc4a597e72f825abc82893951d362ea456392612f7e5e54665986f1e5e162c80c8eb30faa1f6c69e8fcd2cb941164a590191e1e5a8c859904521da37a44a3953706da1b2c83c4de99e0a37a48e085c3027a3c049a7923f317e4b4c06380c32d3d66fe80c894a9f9f)))) (q (q (ReplayFast.packedGroup 6 0x252a9f4c81b1295412e486894aa37b244c4a5570393da252ad26c82b129545b6326894aae63252c1679730a7f349cc87195ff267a4a54be98b92a107021c8e3580b9296193c3b699aeaa5f34b4c705437a64a50daa4bd2b71c4e491cc3793d127b634f4a069023292d4edec5c86b50bae57846398531276d49b642f99510c1d490665695050d6a40649a585d724820b64ce1893d324262c4486891330424454855926d2a5e252440d88e320d24facb408f0725ee3c0c295980b2b42420a936d50517a62d6cbc285d70d6a2e4ca3b97db24ca4ba416c99c3127a62c4675982122ee352c6a690af30364174936888712924fe48b697f7087669346399a230fd60e9cb818b4724d2392c94798052a8246f478988fd0ac21fdc3d3904b109e20fc02393e8a37b330c9ca9557237a54e46658edd2ed23172a97ccad2a5e34f416c893d3162420c2c7952f1a7a175c35a950520320b6449e98b1210614c4639852b16b65e145e9907d26962e4ca3b92652fb6688c7eb95050d6a4d2c5c9907d29ae175c92099c3127a4fcc194832505b262c469e8ceb30424454855933d17a6250497b908521822ea45ad978528ee5f6c9bb9623251e6014aa0929722563e5c937928d2d22555c9ca985119865784bca93612d124f5ca6c95e918ba5624a2e4fd79fae3c0ac90c5d7286a451c7eb8e04a107175c35a9505203249046759821222a42ac939933d22ee2d6c5e999c321063ee4702894117525b9c79f907d26965f6c2fb8b93168e4214af48e4b2d125614be096af300a550494b912b1f2e49bc94696912aae4e54c288cc32bc223f47de8c73100e1b9cc90937d2f96158c9cb552f8bae1ad4a82901924820b64c10893d08fa0f0ca9790651ec64f7c1d382a927e6667cca89a411bda55348418f5b1c0a387483e94d712824d2ca9184cf2bb940662eb86b530424454855950524e64cf45ad8bd33386191c4f6864d20322e4ca1a894117525b9c79f8e050a56602c84293772fb667047dc96230bee17b4ac28b472bd25a24be0908f129234b4b7a87610ece330c6758cad2d5e41449ca95412aae5384ce190232fee34f4d2693d118e644a2a70d4f722563e5c937928d12825a44d138d3cadeb193470290191e1214acc0595050bae27b4a1a94d733821ad47dc85ed0bee2d1c4a08647210a2f4c5d48b932bd25a248478d2d12924cf49bb962316b65b9cbed97c124d249cc79f95850c4a170c88a9821338624f4b7a864d1c0a4064784852b301654142eb89ed286a670435a8fb90bda17dc5a389410c8e42145e98ba9172657a4b44908f1a5a252499e93772c462d6cb7397db2f8249cc79f95850b865a8cc1099c3127a538474a905d26fa507c1d38c73246e33ac9b8979b22ea5ab465695412bc2491caab94f722563e5c937928d2d2234f423e96b134826134b7d54e18c9a381480c852b301654142eb89ed286a670435a8fb90bda17dc5a3864f0be64bfc4a08647210a2f4c5d48b932bd25a248478d2d1292608488a8f0729c222e49dd54e1aa0a2f4c4a08647210a2e4c2eb86b5267a2ea49bb962316b65b9cbed852b1f7217dcaf496892f822d1c93492731e7e5614c1099c3127a53844298d3d26fa507c639839519d64dc4bcd96ad195a5504b5492472aae5a44a06912b1f2e028ca6495c124dd53867898ba91282191cb51950517a624f46a693bb21da22ccaa994e11f4614acce099c326fa507c1d38c73235e33ac9b8979b08fa5ab469e8cad2a825aa494b92472e5d5bd662e93df283e0e9c77a96f518e648dc67596ad22ea550465695e1248e555c944950517a6250432390851726175c35a933d17524ddcb118b5b2dce5f6cbe08ef52dea491caab96ad2a8227b4b519821338624f478b8e951f524174b9f939b1c4e5e94b4f93d1131e01ccca48d3ca5133c1c789928920465eb469e93f127a25cfc7135289aa0a2f4c5ad933d2dce5f6c9398f3f1282191c8428b9317524ddcb11958533864e6ca7b912b1f2e49bc94696911a7a11f4b5896fbadf659529ddc70b0e224eea847c9ed3386206c471908f127a175c88a86b5304254145e989410c8e42145c9933d17524ddcb118b5b2dce5f6cbe0926924e63cfcac290ab06561d9c94498c727bd4a26ce1994b0c8e1d9c6758cc311c6206c5d489ed2a0a2f4c63993712f364a249ca95571e5e4e9c4298cad1a7a5aa46f8508fa1ba212c9d34fd79fae17042f6908ea19311f415490c934dd5a5e2f6861ab20f0b3c1ca92d12cc73d6cb315505aa0a2504c83935f1289641ec8396713436161c7a25a1b9282071cb389a1b2a0a02e449e900d320e098c9af89452d2e0eac97a95272aa63edc97e9189266e0f2cb0a5671817224f44a092371e8640bab4bd8af2d2d5416d0d9907338624f44a4881b11c65a044a095051292670cc8398670c9e250449e96711d495416057931f202a63d436b85d729b65414abd90dd22be1a0447d920f34b5686e49e82e11282462691b902ead2f1a2cb4b51219d263a5c890590787561a1c34789170cfa24f4c8391890d0e1a3c48b867d127a641c7a18329205e25028c4c385298e3d0c1719189343651e2959d7bd256551464a4881b11c62254bb7968128a169362eb86b50a626934c5c89412f7a4df4c5797cb28ca381480c935f25ee5c444a45a4d9e2262e49ef82c91bba377c7d1893d0076) (ReplayFast.packedGroup 6 0x3b5c85e92231d1a481c8c9868d2775488e8068bd32fa62b5cc91972d21c65f6c62e8b5b2c8e3e3c4a289471a7a32b48a6893d2156488c81b510da25225144a398af2fa6229c80689432652443429886b52aaa5ef470297cb10c244d4c998ea2a21b25144a398af201a5f4c4a18e1320fe495cb048d3d127a4434786902b1fc23c04a0d8948a21b32b48068bd32fa62d6cb7397db30c225148a68c7118ba591c7c792851752511c49e8f03158e3c24a0e91752bf6252469590af24e1621e4a3900d12863f3c1d5893d310e4c244a083cd2771621e4a3900d12863f3c83f92572c120eac49e9149088a028c1c58397128a385cc43976918ba5f4ca638cc3315e229c69e97fb288e32b45e9914d16b644347a5835906a260e4732945f235267048de904b26522504d0f98491c26505ccc98f8f2dce5f6c79a8e773486529c7fc8f1d23ce40daa0bc945201a250c4a38941127a3f3c1d580a307164b3470b941712920f349dc510d928e40344a18fcf20fe495cb0483ab127a4524221844b01460e2c96689451c2e5da445397fb288e3a6ca3590ab12824434c1c97f120ae24f44a3900d12863f3c83f92572c120eac051838b229225144a08e9b288e5da470b844b0886229ca3590ab221a60e4bf892cd282e25241e693b8a7771a147dc4ed7928e25144538e911d2a3e9476b86d12cfa1c3c3869374ab2340344a1904b237a41fc4a39609198625144538d3d284e429c85ed00d17a65f4cc91972d21c65f6c4a396d318ba2d6cb238f8f195a25148a699ff241e42f481b50a7a01a250cbe986110d061852c32c947201a250c1d589452fa6229c29886b52afa16448038f4b10c20d4c30887b730ca429a751d00f2d053cd6be98529201a250c35a97bd1e6a3a8c7dc5a43afa62d6c49e8ac73235384e5ad942aa0af415cc018f06a82f251445389472ff640344a186d72056505ca32852f2cf944368068bd318ba5f4c5ad89452c8e3e3c5d4894320fe251cb048cc3315e229c69e97fb195a453449e9053235221a4ce091bd20964ca42e08f032d062b1c39f910d2f0a384cbed90372c46507479a8ebb0e32690c38a9590a88f587c67550cf88c20b3c22b545da9ee39cabd0cb4724d150ce4a08ba9286560569bb9814a1cf021c1d590e6b02b588cc0a8bd323425e82bffd7ff2cdd60d6051839529ae60d4a2e90cf1f6d54d6af39535288e463aa79c93f04a204a4a795947843607b2b58d08f2d62467283ed4d7049241f2938cc7118ba3b24b728e7faa8239fa7aed2971eb937eed2b8f04b14324f48d18327075645241719905128139fe94b91029ebb3d74cb3585fa586617c9eb8caf317231c2881d10332cd39ce9469966a6eb4dd449e53c3a78624f273bce771ce639fa91cd2af247224f2c12d00d2fa660927e7cfcf31be6282738ce711bf649c2cb3ce7132ce44aa703c7e31c0d429e3e087bb1e0e18c43db87bf214d6006c00893ca48349044a3556790aa559a940d28134c5650eca1893ca7834f0449e5763aec6251ac65d00d31954e169c2893cae4b071cb925a63b4c658ca9abc4c926ae252ab2cc3c92cb2252ab64d00d2d914bd625892f512955d468069750ae635cc449e567385c659cab01c2df2c053946728894ab347668cca35933a01a64cc4a55107a01a441ac46d88d1279673ed2699ceab934034ae45979a01a65e44a558b3a01a62cc4a54fa1a01a3e844a5534ba01a4d2abb2d7652ee94dc69b897a8abc35784bba5309a612252ad27d00d349d3f3e7e7893c9e8324f47a0894ab20b24f419399c332094016a3b926520095bee83398bca4c72d1c931563396b65254b194e719ce23e5aa3cc94328f2565a806d00d127939c693799c31ce15cc6ce19730a76f4edc4a5575d9296193cbae5241a482252ac90d9211295406680c894aaa0b54144a55451a8a2252a9efd3df12954126824894a9fa73f4c4a551a3b386468ab65d6cb1295545ea8b894aaac7558c4a55717ae2e252ac38d87112955606ac0894aa49349244a5584d9036252a81ed03d129544b6ce1912cb2cf670ccb34dfbb38637eaccdd99b12954fde9fb894aa2bb45744a557cbaf96252ad13da271295577ece195dea58b4b144a55107a20e252ad25da4b129541a6834894aa5774aec4a55a3bb476252a957d9c3255d683ed07894aa1d7670c8755205a40a252acf8d9f112956786cf0894aa8bf517c4a554cda99a252acf5d9c333d5676eced894aa3f747ec4a556ffb3865bfa7a2cf4512954026804894ab32366444a55435a86a252a8f9d1f31295665eccb894ab28365044a5597bb2f6252ac9ed93d12956596cb2894aa28345044a558c9b192252ac7ad8f51295640ec81894ab16362c44a558afb15e252a7e8cfd112955c4eb89894aaef7670cbbd5473a8e6252aa9ed53d12955dbebb7894aa3bf670c8ef55bfab7e252aae9d5d312955866b0c894aab2356444a5558fab1e252aa6dd4db129552e6a5c894aa8cb51944a5547ba8f6252a816d9c320594cd6ce19334a6374c6c4a55339a672252a801d00312954ba6974894aa497492c4a55031a062252a7f0cfe1129540ee81d894aa02f405c4a556b191ee252a894c8f512955386414894aadeb230c4a5508f91b6252ace0c76d12953d867b0894aaa47237c4a54e1d91f6252a9cbc8b3129557a6327894aa6c31dac4a54fd78ece)) (q (ReplayFast.packedGroup 6 0x5c54c0183ab298e4b5420a8417209955f64a397fb127a3f2cb8a980312820eaca6392d5082a105c8265007928a251cc5797d3114e5fec80689430a625ef470290070b2255f49948f03226a4d04ba895fd2d064da438b8715277d60f6be98b5b28554eb64a38b6d16de4eb4b69862f28ce155cc1e8fcb211a5dc2ac8c9472ff6621c49e95912e2a600c4a083ab298e4b5420a8417209956468068943128e5fecc439221127a3a6cac8900d1286251cbfd9887244224f405189452fa6229c5e98b5b0aaa5754bf6900d310e24f45e997d316b65094c4383c308c63c2c8068943128a5f4c49e8f370bae56e4a5b92cb02523c4c8e75425a84a40344a189452fa6229c29897a30b22219c80354259ff22b1cc8d57ed92924c249a68fcb158e3fe4bf69425323557564a3900d12862f4cbe98b5b127a55f4563991b1ff156464a2900d17a6250cbe995912f7a690c7fc5591928a251cc5797d3201a250c99488a7226a3c0c563852f2b221ad4a08581b928a251cc57900d12862524984902b1f9644d4b418f02a443218c42c9052b10f251cbfd900d128641fca238bd32fa62d6c49e89451a7a62bcc439221317646f4825981b1e6e175c34195d526521a3433c8b491e1615548c98f9328ce3adcb6999f53326593cbed929930ca4fa44a48d2d08c64fdca5b92cb331e04a48e78f13195a61843d19270b0cb5f4c5ad900d1286606c2eb8b491f26251c91098bb237a412cbfd8945315e4ca42aa94672da667d4cc98bd32c9e5f6c94c8fcf310e575462e8f8f20fe1a348c98eb701123c2c3418f37127a028c4538d3d288e3a6c656914d2c12414c6619839225225045d483ab30ca4e7456b9a43240e662ca488ff925524b2c231812b206e204c8e79a2933fe4ab46ff90cd0a52410acc5c9471c0e113ccc5846334893c4e78985310b225c3c9854f13927a5f4c5ad8b49201a250c4a398bb237a412cbfd855528ce5b4c74d8bd315ae2b1c9a1581ba01a250c4a392213176412c8de9887127a3f3c0518945315e5f4c4538d3d2ff641fca238cad17a645345ad8c71303640344a18947244262ec82591bd128a62bcbe988a7349a3c4c9f4894908c669348068943128e621c49e8fcf01462514a9294b7226a3c2cd0a93249e273c4c29886b51c0a5e8cc99885728b65094a08858d0b2248ba789d00d1286251c910893d1f9e028c69e97fb288e3a6c7899715331e50848068bd32fa62d6c56b99232dce5f6c4a3915933264fa46968945195a45346388c5d1f1e4a14c3098052a824a5ccb3928d2d22555cc28979527ae2b1cac84f1395ae40344a18947244224f47e780a31a7a511c74d8cc32ed20eac78989472ff6600ccc78945229a31c48068bd32fa62d6c56b9923332631747c7928527d234b46568ac72dce5644bed96f49e27335c9f48d2d195a25148a68c71201a2f4cbe98b5b3246664c62e8f8f250a642caa089491286251cc5d904b237a5fec4a096e72fb661849ca95572d225034cb3928d1a963534cc78889108210ec21c8f130aae3c14a338df5217a3d7ac0dd6091282414c66198392c8e5da41d594c718ba3e3c942939d30363d2c36f886110920d4cbd18d4d30062b5cc1e972d3246438cbed986134863fe481b927133fe479c69687432439606e4a2914d18e240345e997d316b6591c62e8f8f250a251c4a183ab2252330cc5d904b237a24f405188a71a7a3a6c656975115ae5cb4c9190e32fb63b24c30946b303640345e997d315ae648cb9690e32fb62d6cb238c5d1f1e2ea44a38945114e34f4656914d127a676c56390ab2839606e696954130362524d21927b1ff2555c77596911ce5606e6569861128a453463892851986229c4a3893d206e49c4c0d91e69ce75fdca068e72a83b5074afd9036a92332b4c3089472fa62d6c4a48d2b2b7a42bc5a48ac7292249c29cec9472a4a1bec70b8e0722d252dc231994112924e749b15751a01a250c4a398bb209646f44a298af2fa6229c29897bd1c0a401cc998591201e55f489a9424adeb4cbc9385221927a251c806894301462514c578d3d288e3a6c6568bd3229a5f4c5ad8c712a9e3d84ce0993d198654949948e1318ba664c7c7928524425bd49f49a4d1a5a5d4456396e72b225f6c81b932f24e2335c66c87c1331d48864a3900d12865fec83f8941244225144a398af201a250cce09329114e250449e80a31ec25494c6492cd06e6553c19597fb20fe412c3538fa1236243ccc548f332fe25c34c00910d279e442c4a55221a44246f470e91a8a44340344a3893d12863f3c0518f6105c20b8cc6483730656621c91085c3304e437c9dc93252e0148868068bd3128e24f4c9e8c5d2fa62d6c4a289433382384ccc98f8f2a9e62bc9948cc3114e34f4a238e9b195a4534bd1910d0c2a67fc5d496e72fb62b1c9109036ab232ea48068bd32fa6488449e510d928e40344a18fcf127a028c7b098c906e667041958945315e14bc7818f0d2771621e49e8947201a250c7e7907f24ae5824bb48c5d2fa6531c0518f430756330c4a288a71a7a5feca238e9b195a2f4c8a68b5b18e2621c195832922d26374829945f237a412c89496471f1e4a14886855528ce5b4cc328ad72e5a648c87197db30c23b24ac883ab0146511c84f852925a659cc0809175129234acaa0976cab2356442df8861200e3b7c9568811254e) (q (ReplayFast.packedGroup 6 0x427c49e964b302e503aa5ec3ab297a4ebc05190ad129224fc128813708c656acbff95b3277a695c8fc92ed00e23c147808e311c7e474406699a4a523028c1d5838d1be603349488f04a833553c7e4956d3296252449e8f370bae4ca4a0d9419127e3c2c4a0980b22ea25a409b90ed328e62b29aad8ad31f301ccad9555fa916175caaf5171928a5c8449e88a7275e427ca0751b1a33a602c8b6867126821c648d85217928a229c3738f332e4224f44a09217213e503aa06cd2d12924f6ca06917132cd38de6618e3727ae332c71398f92a724d54b9f4e3797263e7c71b5805b00a5804c4e4f69a4fa523c7b492989c9745dc725534399865c7c9ca51b5a8b254da7f1d561301552d6abc9804ab6704dc12895b32969651e0399946ae9b330cba651df839a477a706cb93286550a6644870919121c1ca144e339c6638329a6c55526993a1e8289601300949369269688b1375514a1d4e1199862514c8b8e111996626a7a9d3952b0734acaab9293304b34f44a48d2b215e3d72c43c5310d6a3ee273fc9490df21b5cc69532f998631c499796e520a239fa7a0d00d17a63e3c7a08c5cafa756849f556c9a01a250c35a8e052d91637e4a398df2fa63f5caa79887127e47ecc128ac72b055f4ec43893f2fa6637c7f057d3afa640344a198871ea625144a38e870aae3f2c563855516b624fc5a38bd322ee24f474d91351fc646d4297957126fa2b5c9a19583114e4eba7f1c9471d0e15544a298df315e3c0a743cac71d0e2514c43893f201a250cc6f907f128e5fecc7a99791fc616ac89a85b728ce3d4cb598ebd1f966094a3d9887201a250cc128f53128a3af47e589470fc63c1c2949583114e4eba783d7d3201a250cc438f53128a3af47e5893f22ee2d1c49e8e9b128e2f4c5ad8fbd1e0e560c76a93432042163456b547ba8f614bcab89583114e4ebab59c945128e637cc578e87128a44d44a398df2ff6519cc43893f32f240344a198f52fa645dc7a98b47127a3a6c5e98b5b26de3c0c56b91b50a5e55c428c93432b063ef4b5999a69fc7519c8068943127e1a942eb8f53128e3f8c32f96170fd63ae2901cfbd2d6614a43a292029d0f251cc6f97fb28ce621c49f9979201a250cc7a86a50bae3a1c7408e892e263e94c4398df2e2625144a3900d12865feca33893f32f25f4c5a38f93341645dcc7a86a50bae1f8c4f78ac72612560c8f990990f561abcbcc4fa59f4a4644357982521322b1cac1998331954646c6f8945128e40344a19887127e5f4c5ad8b4717a645dcbfd907f0d4a175c49e8e9b23224d2c2bf8ad7158e4d0cac197152f31560e656900d17a65f4cc43893f168e3e4cd05917716b63bf44a198df2f425e9cbed932f18e25d0c6758d2d127a028ccbc999533264a644a398f51ea625148a68cc32ed20eacc4e8c5d2a825b949eb95572f2a332cac18f330d6a527c4a08ba91bea496cbd68f6727b6431aac1cd2d1286175c453958331c165e68068943237a1adccbc5713928e5feca33900d127e250cc7a86a50bae16dcb8987eb2c2e3bdc4a55995928e5fec806894320fe24fc35285d7129239448da86d723f622542db99950aaa482c32f8ed91d7e4e1ac6fd8df30322502c6fd00d310e24f4c6f80a322a2251cd0889431ea6577ac43d88731be24f4051915105c654947a189473422251499f88a70dce51acaef8e93128216fcbc799eaabbf54944a288a70dce51ac4a38fbd1282577c91c894929b2440299fd88712826066c6f893d014645441718f4307560c9c4a39a113032577c26492af267e48e4a6f99eb12924b2c8759a672726536406780cd24ae112c22186d722024d6c8c158879282621c4a3957d065624f47eb83ab326a4522abec93d2afa587cbb45945a01a2f4cbe99944a79745a419493caa6135f4c5ad9269201a2f4c7fc599b8fd64572abed887128e40344a18945127a3f3c051957d33364c2423183c31d2e5a0ca929135296e3c2cd0a93249d2f621c98483c308c640344a1894133363c5474b8e931d1e251cbfd9221200e24f47e780a331762514c5788a707563d0ca6384cf275a5114be989451e6e45a49e19801293a3e9aa22d44508aa0b8c20b83532c8a04ac853909f0a5e4b4c78181010aaa5f54a3350a7afa616fc74b8e93114e40344a1893d214e5c3c9f091cead0740344a1907f128e5824421994b26120f0c23197d312825fec91098bb209646f44a288a72d061554bbb93271e165c1496553278f521eb499399bd271a10447b983b9128e381cb0c948923c55a0e806894320fe251cb048fc9128a62bcbe988a7265268cc9c6852f2d0649547638741227a45029d6ce1722d252daabec945310e55f48068943128e5fec9109007195a45346388c5d317646f482593ad307a56449eb979517a65f4c5ad99931f1e4a1477e907f3006690c4a29887201a250c4a398bb25aa2514c43900d128625044a3893d1f9e028c1d58f43298e40344a189471f9e24f491b9943326a4c9472d90152c9a4792d21d4670aaa690cbd397db30c2606cb049a4d346644d4b41581bb10e40344a189472ff6488449e94670aaa606c1e18cd9014625144539447195a330c1d598e1273a34b4a3593eea73b251cc5786fb34664e7296ad00d1286412c8de88a720fe58247de96b310b614a485351e5929247944a558039282251cbfd9887127a) (ReplayFast.packedGroup 6 0x85c3f786d71f7a420c74e588d927a0c9cb0f893f20ce2514c4687e3317a25040e684c92d3243bc73f54c599ae336490094d10f82377ca6294f732ce4a34b488d3d283f0f0c26790c8a747229cc579921b172541480c9920a95b0e9ca8294ad0d52175c2c392e91fae0b648a295e922da40f4c5c86b527460e9ca8294ad0d523f5c2c382d90bae4514af4916d207a62e435a941f212a683cd199a5f2b3e4024b9a95e7204a227c4478fb9236e427c42799b91fe54e8ea0f87e3212a683cd199a5f0d964024b9a902527463ee4c6b99e2aa133f2449e960930fa56cac7dd437128a04dc49e8251127a63ec8b493f2a86f1ad42eb98212a0a24f49ef97bd310e18942fb9437202e3c3c70258fb88c61ad42eb893d29ce68d2920ce05248147264a091c931f6399aa75c04d29d55086cc194209ed33e0ca0650e3ab124962c8fd983074e24f485682d92cce0e5c0519631128244dca6393f3064a0ca419591bd20965c0cc8f893d3306028c9f996f115ae648cb9690e316b6591c4a08329064a40bc5e997db1ed2531c1d38e77215a5da462e95091bde597c72a95a5158e250484289bd1cee2b5c16c9667072e1fbcbb48c5d014658c489b8e9b175245dc656832506520cac67596d12a123c0492c8f092a922d1c92e95db1dea5ab4c1992472aae3cbc8bb82d92a664d741e18d3d252e49e4cb38f4d2e7e4a345c98c732d223f84c578d2d269a3c0ac19d5d12fc258bcbbf9833098239eca80833f22ba330ca97591f92924fa4aad93eb0dae492cc1c9a3b323e24fc992992b24b25744c3b81c92a6e0d4c8e0829f2cfd647ecc1893d05b2599c3f793f32de25da4051832b074e647c2eb8b5b2a0a24f4b81894928a255849f59a490dae225428e939126e9542616c9667072e028cb188941226e07241e6935d2ba258bc73484c11cf64704a2c83652cfd647ecc18329064a597c4a098b922ee2d6ca828bd305b232b44de893d19d646f48258f330d6a1abcc608ad7009a3a6c0519769298e599c89b972d32463d6cb188c5d1cee0e5c8718f3f323e5f6c56395851caa646ca5a90df2a125fbc5c995bd22ea4d74c1795d10982471abf7cd3d128242145d48cad2fce576c92392792aae3d3479798252b122d1ab2fd8b922ee2d6ca828bd3127a597c35a8ad732463ffc7fc565fb17245dc2eb8b5b2a0a2f4c49e933d1ff25e84992943304a22e4cade813708c668d4a73d6730066539ad24cfc927d2660c8a188a710be21144a28d3d27e60b641948325128e692436b932520ca597ad24d983128a32b44a393f3064a31cc66193e919d62ea45e9893f168e5e848bb8f93318a3fe473c94771e7e5f6cd11928f20a26924bf78c5d274e5b942db95571c6e4d62b2fd65f23655fbecc383cd219d692636b94dab42b25041d59a149cc334f473054959d362b5c5639494b42b68545ad9a49168e627ad0ac93d1d362b5c5639494b49324f4051925732962524a9f8163349268540d097ef321939866388ceb2f525e6c9459541252e659c94696912aae491c6569794b46324f4d1880a31f92553cca5894930fa495c22a84b72e8e1b9c7309757077239b4a6183a3340e5b7c7a357579f92553cca5894930fa495c22a8e61096e24f456b975705f6064c5ad8ffd31be2e4ca3b8c71127a3a6c7e4954f32962524c3e9257195a263c84296cb19d6453422795592ea631745e9960f2fb62b1cc3096492c6660145d495b527ae5c6469e97952d1248b493c575788aa5d1c0439756b4633f24aa7994b129261f4d188e74b28f47e449e994b129204dc2318251328e476cd2b8e3f315a4b643128e310bae621c78280a3075637fa8fcd1f92912685449e994b129204dc2318251315e1b9c453954f1f92495c1e683c32cb20fac8299347257656cca9194d900e23c046f792cb1e1259cc01985d71e06427c0c59a69032a46f42289a072eb2447c703920ca3f3652c4a48463026e24f412888a723f2685449e994b1292118c12886e7114e553c7e490ed30fa495c8f18455082261a4a5b844f21460b8ca3590df1f7a028cb37946729b25214bb990310b8648dcb6b51f9ab66651c8fc91e100e2495c8ba83c31fa259cc01997731bee062ad0ad94b1292118c71c4e3f927a652c4a495b300e2118c09b91f904a25b2caa78fc91c7e24f40388165264a4b2cd0a4e3fb2aa38fc0c580cd01820eac1c55a15ad9624f40519a14a41b4834af587af1f7a480cbcc8ea1111e655acaac94908c604dc8fc94892b665364128994734ae4ef437388a7264a62b422a841130d26554718817d2d3a3c148918f110fde42a2caac18b007200cc86f9954b14b09444a497e3314a5a74a1b556daa9e3f24ab6994b129224f449f8251026e118cad993bd34ae651c8fc8071329a4fb479b93252c963c3c71f8e3d2df661ec948564baa9e3f24ab6893d3296252449f95b300e2118c09b91f904a2651cd2b93ed02ce5bec9928e3d1c7e3c3c9de964b0df666fc8a39290ac97652c4a4893f08c6553c7e4956d026e47e449e95b300e20944ca39a5727da4c9471e8e3f1e1e65349de964b34121cbc297872d337e485c9995a098e7e5bec37388a725221ad4d048ea8ac97553c7e4956d127a652c453964b297a62bcaa78fc92ada652c4a4893d0a5e61c4cdf894134d2672c92b93af1e6e175c9aa893ea75f62bc29799bf1282))))) (q (q (q (ReplayFast.packedGroup 6 0x64e486e95612e1669647db961f127e175c77d9681080610047eb90a521665374cf891f134953bee49e8f331df61ad402398c09bc724f49f4948921025124b478ddf1bc6379c10c89471f5e62ecc6990dd2ac25c2c841997d238210047108e23291646e4b40d699128e3ebca6d968134b65d7c9f0534f927a4d3c7f25081927a5a3c4a2805121024b44a2482c9090a630cd2889490766544cd0690b321be65cc88c8946a10324f4840894528924f24c5c8946b4a324f4d2892daa79324f44a28485059209ac028893f25b64f24a798469007a0944098894905d667c41858fa31f6e53ec03d95e30766390c8d680f2a10324f4c139081295a251a840d44912795a3e49e954b289152b649e894507660144968848531726834a798f00a927524cbe096af248d40f696196aca28b33aca629539199632b4bb253a3afae4e8ac90d7d732413f5ebeb98b90bae54147eb9145207a45b4af494ad114e621cb47908120326774a709734b1f75f5cb0f95050d6a175cc1098fb127a02a4c2d93df128a0b646e896dcaa135f5ca845437afae50dacf3d7d72481666e4a08461127a0b3c91b917508ad5086beb9420b23f5f5cc8f565fafae597ab69d7d72da6666ccf35a49afae6922d0ad7d7342968c6beb9a30b28f5f5cca3556dafae55b2a0cd7d728313f8ebeb8fe2aebb5f5cbae4e7fafae602a824d7d720914546beb8fc8b4375f5cd0d894ab1935f5cc644f31afae5ac2cbcd7d732f13d06beb8f40a3b35f5ca825415afae62ba7e9d7d71fa56386beb98e0a92f5f5ca4b57d3afae5f4a9e8d7d727a14edebeb93b6a5d75f5c975894aa8a35f5ca285995afae6652cfdd7d727bd545ebeb95169f9b5f5c7e65563afae558ab8bd7d72e2d3946beb8e50ab035f5cac05249afae49229ead7d7128e4f544a55037afae40dad15d7d734554b26beb92c8a4f35f5c93c584dafae613280dd7d72035421ebeb908712954946beb92509d3b5f5cca55a69afae69a2be2d7d72f89634ebeb9734af975f5cbe55a27afae689ab04d7d72c114d3ebeb934ea85f5f5ca175093afae424a962d7d72589441ebeb9106b4975f5cd255069afae41a2d1dd7d734754816beb9204b3e35f5ccf859e1afae6782a2fd7d728bd5336beb94ccb2735f5cc9c59cfafae673acd0d7d733415afebeb96bead4f5f5cb5351fbafae47eac84d7d732113d16beb8f44a0135f5c8045867afae619acc8d7d7332150d6beb9434b32f5f5cccb5091afae4242c89d7d720a56506beb9940b2f75f5ccbd593dafae64f2cb2d7d732c95816beb96049ecb5f5cc7a58bbafae62eac81d7d732055446beb9510b35f5f5ccd758b1afae62c27d0d7d71f4151cebeb9472aad35f5cab45875afae54f2bb7d7d72edd513ebeb944f129556febeb95beaba75f5cae95619afae5862aadd7d72ab5563ebeb958ea9b75f5ca6d54b9afae52e2a32d7d728c94faebeb93eaa6375f5c98d5385afae4ce2801d7d720054ba6beb92e8aaf75f5cabd524bafae492a88cd7d722314376beb90dc9fc35f5c7f0503bafae40eacdfd7d7337d405ebeb9016a2535f5c8945905afae5382d19d7d7346540b6beb908eaff75f5cbfd59c1afae67027b0d7d71ec14cd6beb9522ad335f5c70e5731afae4e5a8d1d7d72bd14abebeb954ea1d35f5c9b04fafafae3f5a9f4d7d727d15586beb9560a3535f5c8d451a5afae4692825d7d7209546f6beb91bcae075f5cb81554bafae660a8cfd7d7233d49c6beb916ca0ff5f5c83f51ad81d603b48d6585fb0be49c27dac03312795ab6b568946a537491caab5815972625045d4908530293ffe7ff893ca50718cc31091b9927e09448dc591bb22e41bab91d6512e464cf27c4ce9b15ae3e24c8d928316915fa6bf4929b1f6a659ac09ccc3128e32b4821990aade75bcc82855e58bae5794c09954a9eb3335c82190ab067637e430e8f58a7b74f6c7d790e932cd675eceb928c9eff3dfc4a25247a48e251aa6ed4dd216565165d49944ae730eb4b9c57d7afae3cdc4a092bd128624f419392af23465cc416c969927e64cd481699051292587c92b83db128e43b40568ded127e4e14c3a8f6532261b5c44a98d31d3a1f44cfd57d792825f5c95e8943127a0c9c95784c92d32073499a902d320a252492b83db128e43b478482e3015a468cb9893f3282a4e14c3a961f2166644c49f90830dae22548ec85d71e623a74cfd573192820c9c81690ed128e5a644a2973122a2587c3f18e7f127d45464a0893d320a02b41719150b14350cc99751a3927a0c9c4a391a33142493a8d1d2bd128624f4b0f91a332de24fabebd7d7064e250426490e6afaf2504beb91df1291498e931893eafaf5cc465689472fae3c5c5ad977b19d63df4bdf92bd17a6317499e99931f1e2504b7397db291e5bfcbbd8f9112795bfe63898df30c259245c9928b039a50cc9eb9795248e555c79796ff1a7a44b494b928d1ce13c5ec50893d128a3e44bbdd77b127a251c3ae961f127e3c5c6f28de7257a250c1939233311a0b641d391a70bae2504c829699255e40b491b8dd5015a2524876945730ea457c3f787af0f521eb473f959b319e65c2bbdc9470eba587c49f92bd128648ccc468941074e120423b82d9257a250c2eb8327127a0734c829699255e13248169237266a5dec056894921da515c92b84472b5e61d48af91052026) (ReplayFast.packedGroup 6 0x47645e997db0bae392caa592b92f824994ac2946918e65e6c9b896ad128a25048428ba92a2234b48338f0f320a3d1466194c707664bd449e96a3270a5a64b9898391fae51a44a28f450766694ca6389472a963ebcc8298d31d123a2c49f894120ce1f8c7b286cb212a567c80497471cee1f7442e886106a644dc813963b1dbe6574bef52f5a5ea605c8798ac7318253ac958804721be42d4aa997bf2e3a32b49a197c7256a4adccda92931ed14e1649e8fd728d225147a283b334a6330cc828e9b15ae3f3c5c98b5b1e762d1c49f917728ee251c8ec8bd32fb6392c7d792b92f824994ac28c732f364dc4b568941210a2ea4a888d2d30fa554c85693432e3e32b494995e1199661bca068f83256a2b1c9584f45b20a251c372959e9faf51a44a2893f128e552c7eb5469927a51a4d2988a7127e251c8ec85d72a9625048338f451fae630484f94150df24e147e9918532f617042f686149fa724f44a3954b127e3ebc4a08f4520ce3f5ca3498c1282a3d9484f8fd3114e67c49c285c3281e40b4cd759f1927a419c4a3954b127e3ebc4a08f451fae51a4ba3808707663f4cbd884cd09825054cf891a31cfe465499a902d1f863c74c1759f1aa163c0a7a2c94720ce3d1449e9a53127e251c8ec894133e2133c69e84c1099a3f3c5c98b5b1e762d1c8bb947717a65f6c72592b92f824994ac28c712f365ea4b569469010e3a6c8428ba92a2234b456b974701460eac73b96252a62527cbd696f72f8e491c949929732ce4a34ceb9690adef47645e98ac72ded675ebe399d6b3e324fc4a394691282021c7e988a720ce67c4bd89335205a170c37c940f927a694c81385d72f463ebcaa58fc30c46185484f940ea8d3552c49f85d7128e47644a0906728d21c14b935469aa9624fc2eb89471282419cc0b9469337d67c64a3954b1f5e66bccf8893f20ce542acf8d415337d544649e8fcf127e251c4a085d72a964464c1c951127d241a47f198672ac2419c7d787e333e21b5c84a92372b1e0ee4b708945298e562ca59893d2a96251c88c9839128a5444a63958b1f9e250491b8faf2ac261649f48f091dce4f9c8ba8f0132725b3c70c8219239152cecdf94b327b240244248353274e41e4bb785b306ce566cc1a906aadc35b84cb259d7995a66d295cc93f22ee2e4c5e997a12fcd419e833893cab0f5d9483792b52b0e4ae4ceb9966ae935d24bd44fcf9f9e251ad29d61f127e694c4a298b9128d694ed29893c9bcb37946f08949051e51827a2d54b1e8951a67d7990528d15c9e799826b2e4e463ac9cc93d327211844a2948928924d3cb4789471f5e420472b893d28924204ce7968f128a5224b0f893f3272251c7d798bb07660b24b5191a32a6e5e3484a909f2ae25f14d19973caa6f24f42308945059254dcb434e57b35e395cc3a812f127a5d9cd355537927a25141d98ddd00e654dc1b0969f06d20d1c1a2824d04a660fc1379440a10324f4639908128922514c9c935f17a65a3c4a38faf31762e4ca44961f127e45dc5a38f9316b667d4bd097611bd63bf4a3b97db2e865f9c9b8900522b6330ccf08d2d313a32b47d18de501fe01cc49e9449128a4d7cb4789471f5e62ec04385d71fae028c8339767246e60d4d168f33202d3e8e49e8cc317a625141d98461059231cc7d18eed05d634f401d971f26865eb4949929732ce4a34b48986f19965f9caf059e1ad1e251c7d7808707666784b85985927ea24f4cf089471f5e11841648fa32d6e0bac01d8f0530ae0d9cbda53f5a7ea24f2c9cc93d21022d6c4a2961f168e3e4c49f917733ea3bf4a2482c922b65a3c63989491a564fa4c9c8fa3128e3ebcc5d951123b22e4c6618ba92bfe2f4cbd08e4b1efe4014bed97e72e864dc4c4e8cad301257849498ccb304a61bc88294d0b273251c49e89491f5e55849fa5489927a25149a79449291264e44a4828f051a557ca76932d127a4224a2499391292251c8ec968f1f5e62ecaaf828f128a4d3ca44828d29da3edc86f83b3010e3f5c8b0893d28ea42ca8b0d16129ae24f4174989b300e405a996c93f29e64cb401e825129f6380cc135089927a64e44a4828f128a4d3ca44828d2892557ca768947135e0b2403980711e0a3e8c7809175008e0ecc84494752fae24f4c5999832ed162cec5c85d73166450c7868d2d129204bc92094e112824d842408477127a5d1c1ca90530bae62cc35a8949127a5d1c6968941210a3874097848108ee24f487693972a7a399cd17828f31fa63a270ece1d31722ea42eb98b317263c348a1924126c25384b9a8cad0d6a608488a90ab08fa54145ad8bd3127a63d436599c929c22184acf894b2f0a50aca3b97db24ca4ddcb11958519d6670c47e95a11096330c6a6990b2a824a5c8958f9724de4a34b4895571caa4e52ce4c61733921fac83c9427241d414e829987d2a7a399c14798fd05d2448aa76c93d28925a3c4a38faf31762524d1b893f127a251ca24968f1f5e62ec4a490df2aa643b409a821929da24f4a24894723b23ebc4a4968f3176437caa999cb24e208646ef94d72f5604f48e0983930fa6414a7790171e66594aa76d4ed03ed68de49e90df346e01c4d008f00af5724f486f97ab1e0164e649e94492d1e4fa4c9c8de32a22251ac9cd6a33272251a6f1c93d1bc6021c4a283b327d2522484094492d1e251c7d798bb31a6)) (q (ReplayFast.packedGroup 6 0x3f74bb28d2b2aae560c665954127b6689c26795392af65734b8f4fe9927a2504d0d8bd32ab62d1c49f98b922ee2d6c4a48fe924be2e4c1d69475010e39dc89b96312369465e4a0893d212a686c5e98ad7158e3a6cb9691251cf23e54bed8f9924fa62e48bb96612b0a2d6c5d4925d2f825abc7438e9d210a465caab8f2f2b0e250449e909531722b1cd0d8bd322ee598456b8b5b1d36497484292612eca51d4900971f283e34f4bf4906f25f23d32ac3c941212a24f456b8e9b158e4214d0d8bd331722d6c8bb96612e5a449473c8f952fb62ea492e97c12d5e3a748cb8f9924fa561474395571e5e330c93097651996558485793e90bae561ca9c8f4d25625fa462e8c73327a229cad097d7315d5686abd90dd2122568428c91730a5e19fc3075631ac3e250449e9137010e5d1c16c80a32c624dfc9ae95d12efe255419f834d1cd23fc289bd137128146d649e8941212a330c1d680871cee34b4d0d8bd315ae2b1c74d972d224a39e4aad8b471f2a5f6c7cc927d127e62e48bb96612b0a5f04b578e872a822524ba38b5b210a51d48da91972aae5034a7b9967251a5a4469e995f2fc2250449e84cf0552589c23e808712920eb4051845b083a1154b6a95dd34b20504aa69738afc35f84a2c9539283e332c78295db1bca31728cbd1771fba2ea493051b5928224f488791b52f593fa649e82d901463d84c5d555b927a2b1c7c49a1b17a63a6c56b8cad2ab66514d31555b927a250484a95ab34362f4c8428ad72e5a2b1c8928e79075a028c74d955b172651dc93297db2b0a4d944a48e9d19865f0c0439943323e3fa45d4971d2e32642cb4491972b053fa684a893d2c3e2504aad936512923a741d695ab010e650c69e8cc3215e4fa46958ac7224a2b5cb968e7934362f4c5c9926528ee5f6cac282511f120b6405194751fd22ea480d8c5d072a599489d966322d24c1a7f4c9412d463fa486f555baab64d944a4555b927a2504bfd907f2b56686c5e982d915ae5cb456391251cf20eb40518e9b27d21b5caad8cc3010e48dcca1991f2d7e39fcc6e990921266764c64993d26525a641a8958b0fde3174ae4925921be4c94a7896b52b7a4f0423197d8ab7b4254b968f991e8256f4d1d8b491f2a5f6cac2957922963a1c7a95509aa1225028adc93d172645dc8ec8bd32fce028cc5c8b5b1ffe591e6568b5b17263cecaff91d917a65f6cb238f49267a50ccac292f92af23a1c8bb915b2fce4ae482e98faa2b742542eb9821195a476416c95db248e555c797915b33f631cc77a861d074e499a82ecb5b2b125e8277ad0952bb63bd482e90c121565cfc7139587281a3a74661515ba12a24f48ad91d905b2491caab8f2f074e499ca108fe71d1664828add0950bae608482e915b195a476416c88a718e657841d39267248e555c7978fe720d23d5297cc93d2c3e685c62e4fe78c3a430431193e10c3e175cc10905d128e3f9c97c89472ac24fa47b293a70bda405c2c19465322644a4b4c903b2222445a7f3cd2d1eaa229ca0a99e69eab42546968947074e32b416c8c732bc2491caab940d29ee389ccb3973f251a3174b488d3d08fa3d547f38ded3335499e84a85d7304241744a38cad310e3ee463999512bc234f492395571e5e5fa494b9967251a5a4469693e91d3a558497c8cc3274e332c2d99266a6cb587c49e93f322d24d92a5cc941127a595c49f993b1bdd686e49e8941289256dc49f9a1b128d4256675961f928224f4b0f9448a83f25046ef941eb4db24f40559a6ca8f3250449e8943038e48dca3c557faafe560aafac93d24763d6a9d9c17502ee4eca94dd7e525354ece49e80a107563d0c7ad992933ee4eccafa5929b25224f2a37c93d127e00e4a374dd7927a375c6ed81d128f15d36b7295829d1f4fcc49e5867b22e525a926c93d17262b1c74d8ad72e324932aa5c93d01466324a3286fb27cd42b649e89432ed2587eb0f90ad1292552cc338946a05f40bc49e4fdd9fba3a3cba6561fa15a2524b0f893f112a468c93890950bae552c9f494b929de66fc28c89471f5e563c3f186d72232634c8ec9a3b1dde1cac7709534a97342b44a4961f127e1b34a5c8947215a2524aa591191092536a856d61f2159469ead5893ca15b24f465690ad234e24f47e78b9334a62d6c79d8b47127e45dca3b894723b22f4cbed85d71c964ae4be092652b0a51a4639979b26e25ab4a888d2d2bc2491c9498fd7128225141d994c71cee5d1c7879817337e3a6c56b90851752419cc608f3304de405c56386a30d524ac478d99b4a15b330c7eb9469128a0ecc74d8ad71f9e2e4cd298b5b1e762d1c49f917728ee251c8ec8bd32fb6392c95c97c124ca5614639979b26e25ab44a090851752544485692b5158e4ac2cdad9b529ee55c4cb3909f251a667c96f58c1927a630484f9570b02f24f47eb9469128a0eccd298e9b15ae3f3c5c98b5b1e762d1c49f917728ee251c8ec8bd32fb6175c725954b25725f04932958518e65e6c9b896ad20ce0b644a09085175254446969817231a2b1cc6092b1008e62448ac9605195a578495b924730de4a4ca068f83014645bca9d94f732ce4a34b488d3d08fa4c44cb58f2d2c0d62464a08cc3195a4ad669695e1256a4adc9239891252650347c190431d1e5312787c93d1fae3a6c56b8fcf1726694c5ad8f3b168e24fc8bb9477128e) (q (ReplayFast.packedGroup 6 0x251cb38933d1dfa2f4c6568e790d6a175cc1082d9172651dc93297db2b123a24c8290e9074e5c5c661915b2c3e250449e92371726376cb7896711d26392c8718b469d27587c84a8e792de21ad42eb9821128e3a4c855971719860e9cac490e9320a59c45e9933d16b63bf45c994772fb6499465682d92b0a642c93689472b123a246568e7920ba4eda936cccb2a724174be096af272a555c797926ca2b7456ca1997c1276e5614b578ccb1d0e499c923861d2aae42ac797953924d94176b0f8b932de2251cb388bd322ee39e45ad97e725724174c7d526d8d6a5fa4a068d3d2ac2644c432926cae2f251cac490e9320a5bc473c85d70d6a4544b8b86e5322640b499a96470ac21ebc3d387f7204a164c7dc5647ac3e24f44a089472b1264148749151322640b4c3e96f11cf25c5c1d3967117a64cf45ad8efd172651dcbed92651bb632b435a85d730420b64b23915b015a55149a394cd28665f0486f92e9025e07bcac296af29b23a1c93386230c3a44449b35589927a25046ed92372b1224f4b0f976f2de264849f9834b074e412c4a392af1cf25c5c8a88ddb2ce21ad42eb982105b23c246e980ad330e591c80a99fb1d263a54bae87ef1e0668cc2e09913236e40b430f862312ae3d443fb92530eaa46bc8df91432f89562678095892c3e24f44a090952de2251cb388bd3267a2d6c77e8b9328ee5f6c93285d7168e392cac297a12ede64849f9834d069648dc1d397031d3a34b46ed8cad1cf21ad4c10917705b23c0486f91751e1a04bc70293ff33ce41f4639914320ee50e494790cf1bf238647438c5d2fee5504cb3894121925952cb3cd3d252e659c94696912aae3b7492357c5a13e3f62c90d61f127a250484a89472ede3a746969159255e5bc4b388bd3267a2d6c77e8b9328ee5f6c9328ddb195a175c73c86b5323250d4c9097c529ae2ea4a199143114e48dc7418f090a565614ccd8c731e02437c7dc8c5d251e04bca1c85f726de4f5ca5a97a1257250a4b5495412e7e525abb7c93d1282376c91b976f234e4c94d1a576fac3e425466196f1128e59c45e9933d16b63bf45c994772fb6499465685d722ee39e435a8b472f42392cbb095852ede3c3470292e9202e1aa49ff8c732e864a3cb79914b127a587c84a96f1128e59c45e9933d16b63bf45c994772fb649942eb8b471c9656148bb97a12ec231cc6618cad2e865bcc94783a71cf21ad4c1082d92e0662c49f98f59272a555c79797d3212a5bc45ad8f63257234f4af097872fd15f4e62e97d3175238dabe9d7e9281a34f4be9926d27d5452ec8c992125723c0c9db889f114a14ac9238ccb22963ee4aab95390bda3cbcbf4940d2bda55849f493a6aedf587c49e8ddb2de2251cb388e790d6a175cc1093472ede31cccfd942127455dbe84a893d1282587cb7889472ce22f4c99e8b5b1dfa2e4ca3b97db24ca175c5a38e4b2b0a32b46618e790d6a60846ed93472c8e3a4c855990b246e3c0478499bf251e4e54aab8f2f2ede31741ca94212b0255ec95c8d2d281a5e6c8a2576f927a4254b0f8e792de21ad42eb9821128e376c9a396471d2642ac6618b932ce22d1c7258bd3267a2d6c77e94772fb632b494792652b0a5e848bb82d9316240543f7976f1a5a3b74c7053ffac3e24f4b7889472ce239e435a85d71c0a405cc1082d9310e14c445393ff0bda17d4c2697d720316136cf3937d1a5a62c4c269561256660aa6edc93d2c3e0b646ea8ddb074e3d6c8a44fe18d6a441c7f085832d915bc6b0f893d2de24fca8e1c93d23862502c8cd1a33231542649e83cd0796495c957893f1bde01c4a845609b4665822a1dc93d01463edca1d8251242539e64a0893d212a2b1c8928ad72e5a39e4c5d9477342e34ac4a482d91f320eb40518e9b2f862d6c4a38cad1ffe556c19592af344e64f4b1992bd1da6252ab19d087198634f462e8bd3215e49fcbed96331752561480d555b927a42544a09a171292028c4a395612f862d6c7ff8cad317648dc0438ac7224a2b5cb968e79172651dc842955b24ae3e641d68e9b28ea517cc898ba9302a668c7cd98a72b4a49f4ac296af1d0e686c4a0893d212a685c0518947195a5f0c5ad8fff158e4494c5d981515ae5cb473c8f99172651dc8428e9b1752668cc53927d2b0a0eb47cd95a52d5e3a1c4a49561246e556c92b83d707aa626492c902f127e2d1c95c8bd322ee4984a4986d7112a55fad0dda1b1d3a647c5e9958b30b250bc92c95831c364d0c10c91c0a85f42544a48e9d127e2d1c8bb92611fba560ac5dc941127a685c4a4902b201a2f4c83f955b24ae2b5cb968ac7224a39e40518e9b128e32b4b04991f0dae330cc5d942f33426324d13993d328a1794b4c87ef18ba5724a7895bcb42f250449e9a172ab60f341e59237128e37bc7808fe11e12647ca175a17ac3e24f4aad83c3079a0b64d0b95ab3251685e4a0961f127a42544a38cad34362f4c563912515ae5cb473c8b9328ee5f6c9329a1718ba523c74d8f8934c655e474390851a7a24fc5a398b916b645dc92f95db24f22ea47a655a5927a587cbe095a52d1231745e9839521b5556e4a3991f195a24f44a0909534362f4c56b8ac71d365cb48928e792ab62d1c7ca97db1f3249f449f98b922ee5984ac28b5b210a51d47f48e9d19862ea492e97c12d5e3a1c8cb91fb3175465e5c99261232e) (ReplayFast.packedGroup 6 0x4034c6f4ddba01a31c2788c945201b587c49e900d1e22376c9f98947065669b46e980ad26f2580c3f79451127d69b6b0f893d212a69b4d118bd320364fcc19294792e06376c4a489472ac20cac65682d9201a3a749f58cc3349200e436b91692ace51d49ca893d1bb625249f49561201a377c6ee8f1119ae336485594d326d63e2cad45395a72a587c49e94752de22d6cd369a2333264fccb738bd32fb649f47ad948f29e631729cad90b2b064e5472a95691c193956b0f893d34da2f4cd1196f116b65b9cbed8e54a8eb2504b0f893d1bb6252480d894734921b5c9f9832b064a51e4b8193eb27d24034a3a96f10d6a175ca8b94db0be2696ad24c9412c3e24f484a96f116b669b4d1199932036251c9f983292dce2f4cbed927d064a51e46ed89492ac20cacb8193eb34923a746618f5b1e1a46f4825900d28ea1ad46568f111a5624fccca92b90bae597ccf397c11eae561474496af276e6382d36d61f127a4fcc8069a6d2be9406eb0f900d203669b4afa8e8ea037406c6ed8949128e4fa483f501b927a028c4a3893d128242544a1900d28ea5bc435a901b323232b45e99a2316b63bf45c994772fb6499416c93f11e22376c4a483a728665614d208941127a4034b7885d728ea1ad4298937d2f9569066399a412e864a3c9f491052156601474e99d32b05406e6ed894927d224f46ed8949127e1b5c128900d0072558480d92af233e1e84b99501b928242545e99a232de22d6c77e8b9328ee5f6c93294332b0a2ea4806893f2c062d246568ddb1a56252466183a7010e650c69e90af203624f4b0f82d9072a53ccb31501b98ba49a480d5a23ade24cf2806d61f127a4254806894317a6376c4a496f116b60b644a38cad2ac2688ccca86d72b5655a4c588e5116923e4c83f904b237a50acb738f3f2fb6561474e988319864fcc7ad9169325653f489b8e552cce3a1c1cb95832d8e4e5283fc94320fe376c4a48e79255640acb5358b19bb64fa44a455699bb625249f489472ad224f44a38ddb1ca22d244a4956105b2250c5e996f116b6412c8de98b12856644c89492692da63fe2ab4cddb128641fc4a48e792ad24aac8159464ab5724f46ed9a232b566652d11d00d17a62e4cd119433127a40344a189471bb62524ab08dd728e65c8c78493e92de239e4bde9465285a2f4c5ad8b931e7657fcbed8e83195a55e492395db2b564ae2d11d6f1267950b649e8c5d282a50848485723928224f4b918e83285a688c66194731bae5bc45ad8b931e76376c4a489472ac232b480689431cf22f4c69593e9114e5ef4aff97db32a234f487499133072624c1928f5b21be50ccbe8957918ba5054cf394f2afa325046619343272a086409e97d119ad624e49e961f212a43a4b788b5b17263dec5e98f3b128e57fcbed927d1752250c73c97bd1bb625249f483a7195a0b6469598930716421c62e87ef1fc6384c89a948f27aa50cc5a49a26a1d3587c49e90952de22d6c5c98f7b17a63cec4a395ff2fb649f45d489431cf25ef445383a7195a0b646ed8d2b065643a4c49908733ce31745a48e13291e50ccd13d269203565464a0900d128e250c6ed894927d25584ca89a2732253a0e84a8941127a688c91b83a72de240344a18e7928e614c46ed8949128e558435a8d2b1d0624f4d1194731726251c80689431e12486cad58e4a9d073a0c49e9a2319865bc480689431cf251cc2988b5b17263dec79d8cad0d6a2f4c72595ff2fb649f4b9194332b0a604cc8590512e3e55e40988c5d2506522c7dc4e83ab06486c15484cf2ad63a0c74285e50b064fa4ca888a73226183ccf391730656170caee960b1c5a38c49da5723928e4034b9189429c975bc45ad8f3b201a2f4c49f8b472f4245dc99e8e4b2f4e4994bed95852de240344a18e790a6224fc2eb86b52642330c65689471bb62524c09990b1d1a3a449439a2921ee22b4af3959aa43742546ed89492ac239e4b78958327d26544bde9465322550b66ed90af1291688e4a3900d1286376c74e8948a8e7375c4a382d928e65bc45ad8b931ef640345e98f3b128e57fcbed927d344631cc6ed89492ac2250c9f48e9d3226654449e961f201a375ca168cad17a6250c62e921b212a5bc45ad8b931e7657fcbed964919862ea46ed943326ee4a3cb79974ca4375c8c4a35951928224f46ed8949246e0e9c9f4956105b239e4b7886b508fa213442f886532a2183c8088f37127e1b5c90d91b328063a9ccb18fb52ad5375e051893ca01b251c6ed894927d2587c4a0893d201a0b640e38dd72f060994057816732565c94b17821d0492376c4a495610dae62c41d38e07287a07dc7f790d51d1e57d47da923b1f1a4124b7890032a2e6504bb1955d2a064f2c8989707037e0f9413881c4a2635f5c8984dd7927a587c16c80af127e3e348ec94789bb72504b0f893d05b2376c4a18dd7038e02bcacb81772db9376e49e89411bb624fc8d3923722ea4d926edd61f127a42544a08ddb2de239e44a3967124e62d6c99e99931dfa2f4c65686b50bae608416c958920fe5fec352910732f23d047d08fe1282a1b2cd2585830afe64148748c732c12644c66191291ff60e9c91b924920924fccbed963d1c0e597c62e94cf1eb2688cb0c943d251e4f5c696865731c25e54bdf93f12ff2523485997d500fe48ac2ce8efeab13587c84a96f116b6)))) (q (q (ReplayFast.packedGroup 6 0x69b45e997751ffe5f9aa0cc9491bba646ca0c900d28923c444a0894713d21abc83295c7114e1b9c9579073282a1fd4a8f8941128e24f4a248f11282a27a435790652b8e229c8a8860d1fda4554a2489471e221b9c9f08f650f561b4439f93a8a2ab24fcab6813722aa44e49da867f22e666faa8fd51f0c2a3f2c2e08fa70df644d4cdf8e7f34d2672c798933524ae2104ab696e312ad506680694491e2225044a3991b20ca571c45386e7255e252483994150fea50647dc8fd928221bec89a99bf1cfe69a4ce58f31266a495c812956ca6e740349b94ddd927a03fc806894932363774b4b8e09068e0d141a1836906c20cfca8e9373127a51244a08f1107865d1c73b94630146521cd028f3301f24dec9f19a3f213e106c2e190b0aa3b251cb0f893d34da40346ed909532362d6c79d9493195a2f4c8ac8d2d1a7a54748069372aa3b54741ca94772c1e3174bed94b5251e5504b0f8941127a403484a89492e8e34b4a3180a32a3a09bcb68839525363d72b4bc941043601fcc88d9111279646eb098948b18b69b45e998c52865524e4a4961334da2f4c99e9432a86b175ca1a58c5927e2d1cc625a69a8924544d34579b9bb63c4480690952f365dd4a49955732364f6ac8cd4491e221ad4298991926fa5a5c78157e9b4da42148068ddb27e642544a38cad175249dc9fc8bd32fb64a649478e872a824ae4bd097753012332caab97e92d2254e494e945cab2b587c49e959521595a5e7889449114e175c2e0969732f55cb68428941127a69b4b9692951f0e51dcbed98a717a6468498f95a32ec141964a396bda10a376c49e961f128269b480694491e22425491b96bd229a2ea493b8c5d20ca49cc94a95ff24fe4a14ba486b50a621b5cab0970301460eac7a18cad205e2f4cbed98611d0e66448428ddb2c3e25047889449127a69b484a900d20ca5af493992952bfe48dc0518f43205e2f4cbed8cad075645345d4927718ba49fc9429749264a64a469e8e9d215e50547038f0d2cd60cacce0954b1c2e2d2475d96511a566282b35d0851bb6587c9f98941127a69b480690951e22512483296bd2e9264a470381c9025259ac74e8cc3215e34f40518f43246e4c941289273252a57fc8178bd32fb632b48a68ba924ee317493f92852e0646f482593eb307244a4bd796d316b667d49bb9433345640dc695971d08c60f34a1b909723ed664649f8b470bae4df444a98c528665f9492388a727d25054cc891211c0a3c0caa592f727d63f2cabf93752c26147488a4e07928224f4b0f825101463d0c1d592370dae55849658f011ec2381c7da9673287a039c8f759299282587c49e80a304a20eac36b9561326a5c147b099291c0e3ed4b39943d01ce47baba4d0851bb669b48068f112e922b5cb9692952bfe5f34b5e914d175249dc62e927f250a419465698611d0e2b1c4a0961f127a40348429a6d212a2b5cb9692952bfe5f346569861246e028c7a193252b6e2f4c74d8ba9224a50ccbf2924720de645cb4497192c2663fcac1506fa12a24f44a092472aae3cbc656906f24f24f6c69e8d2b326a458a779c93d158e4492ba4c93d2c3e2504b5e80a320ca24fc5a39177158e627c91b8f432e9224f49f98f11201a4254d3690851bb6453462e8ad71de659247c3981527ae4b0c65697e5248e2ea493b972d252a57fc93f92852d5a555c7978e9b2fce645c837927924a234f487f9274ae9340bc5e956bd927a587cbb457cd927a5f6c5e981672f9941964a49613201a69b49f98ddb2c3e24f484a9065168e3e4c94a95ff127e5af45e997db318a50ccba1960f1a5a2d6c95c979b2e925ab4aa09769212a403462e9917325e491caab940d195a41bab5ed1d9289141964a090652b6e2f4a832d085128224f4b0f9095201a69b44a4906516b63cecaff8cad1a5a2ea493b96bd19ae336490091590f825f6c94c8e5b02ca5c14b4a8d3d18ba57c499e98a09cb7250449e900d34da4214b0f8ba924ee25248328b5b1e7657fcbed92992d7a336466b87c122b2480491b92cb32522504b0f893d34da403484a9237259625246968dd51cb6661c69e933d2be24ddcd155065928224f491b96573276058c965992520ca068497356bd928224f4b0f894908c648dcb5e970527960eaccfb56bda01a69b484293f31282587c49e8ba924ee2d6c79d95ff2fb64a6491b89491a7a5af48068ddb127a4fcca2489411e2242544a48cad08c604dc1288d2d1e6e175caaf8e391bfa4734a0d8c5d30c2437cd1b8f0122ea4534b24928b2cde4bb4aa097ad34624a5c9a19102ad7b5af4842893d2c3e376c84a93f3128269b480694491e222ea493b8b5b1e7657fcbed9299195a48dc8bb9437267a028cbb494331e863174c3093d72fca52d499292c924f2330cc8b92af22a2651cbf39a1530f95af6b5e966f03924b2c6f78dd532515af64a0900d34da4214b0f893d1e2234f44538ba924ee2d6c79d95ff2fb64a6491b96bd22d205941d599f6ad7b24f44a08f112892403484a9a6d12922d24231813704a234b4b5e8e391bfa4734a0d90df1e025eb48ba96d725da170cd1897a334562b5ccd65613ac3e250449e80a31e8648dcb2b99252596584c0259015019269728fcd4491e2225049f997d723f151264a094491279445678888950a62229c88a8fb927d217bcc155085a10a2502d36cb9327e7) (ReplayFast.packedGroup 6 0x24f449f98f93299417ea248f11128e5584811937d20be4e9aadfc84b2b7d49f6a248947128269b484290231e22403484a893d175249dc98f93f917a65f6c93e8e9d19860f2c980993b318a45346569036b213574c49e89412046251ca2499252cae48dc6f78fe33212512478889471e125054cdf5909b212558aae9d6bd128d558e98e9449128e558481193e91fc63c24c8495631e06574c2d6884b274d55868119561128d588ed36908512824ddcb1195b717a54f2e5e993cb2fb54eceb0f893d27662502811da6d201a376c4a08f11289224f484a89471a5a408c5e9961316b63cecbe6933d2c1e56548a894772fb63b24aa0910f18ba330c45383ab010e32b4c30917728664cbcbf296e51a7a332caab84cf32865034af2967300825e7a8bbcddb201a4254d36959520462f4cb098b5b1e765f34a3b97db22a26464656986115ae34b4b078ec92a8245dc62e97a124c64f5cb729557281a5f9c7085613ac2625229e5da6d1f264a54a3b57cdb4da376c4a0961f127a403484a8f11229a408c5e9959518ba2d247c992951f323e3c9428949127e32b4231910f22a248dc69693f92f9a4f2c4a0893d34da252491b94b920462f4c99e9432a7974cbc69e970527960eaccfb50239282408ca2491d9128d408eadb893ea21f250449e89491a96353488784370872408cba394d1349e2f4aa68cddb212a69b478889471a5a45446618949204624fc6568d4b1a9a10ec44594d1229a2d247c992951f32565462e8f8f250a642caa0888908722d6cbc599f528ee5f6ca0392691f3d693ed27946f2f595d1e4a0893d129224fc09b97471d8265340b1821b00fe470ca2c8e0f02226442811c9471e2251244a09a6d127a25248118d3d1a96353421c843b229a5d1c8a88cc31a5a47645e9991915ae613c05183ab010e3edcc918b5b1cee03dc13796d128665fa41c9943aa80f251c80690951bb632b48a88d4b1292353421d888b29a2565462e8cc32fca332ca9c9407281964667889449128e4764a0a906528926464a1a5151a2a25d4cadb8940aea7251ca24915123b224fa9d9d3b32ea545467888941201a51244a39065255e1b9c8a8951f0f5e4ef479999cb234649c433f96a321da519c75a87a7226a5f5c4a288a70dce5c8449e80a32ae6652c4a4954f1f92571cc57946b22e21cb47de85bf128a652c4a488a72cb23c54c5783b92e4224f439691210e8616fcc57994b1292553c7e495c70dce229c35789e9201e1abcaa78fc90f5a44f488895232361403e807954f1f92548c3f691b0a01f403c84796b1110a3c7c99c90311e523b1a890d121127e094409b8df33296252449f81371f9224f44a288a721da44e4c05916d26524d04cfc93b49be737cc6fd4fbdacfa3ef48ce954f128a24f4c6f90ed2a46423c80795cf22da57a499c9341127e1c5c38a98f72b65573e35795cf232a4ca449f95b7231946768ce980b22da4ce49a0893f1e721c541289732ad47376c8069a6d128e425449e99cb2d46646ca8f93731d362b5c6968cad17a62d6c79d8ddd2c1e524ca3b97db251e3a1caa0906522b24ae449e93f3128e25243d792af323a48141e5932523f14ae649f93f31bb64254d369085201a51244a3917717524a3c6968949168e4ae4bba96f7292d672e84a9a6d210a40346ed8f1128924fcc49e89471282646c5d4937301463a6c56b906522a234b46568bd316b63cecb07949328ee5f6c9478e872a82456495789493396469492b956d22ee2b1c7ff97e72eea525c9589917168e5f8cc2d9954a77b51247888941128e41949578949277a5424a248f111282251c9f9893d277a57c483289492d46539cd368ddb1e2251249f9893d128e4034b0f91a31292646c832951f175257c412887af26e6028c453915129262f4c5ad8f3b1bba51dcbed97432c1e45649578d2d21da61f47e694670bca14bca6c860f290a665c926885b2f5a3cb47305509b3965424ab654e7aada64741e583cd1bdd4ef66ed8f11289269b449e8947201a587c4a4991b20ca547caf882510f5e4dcc05188a722a234b45e98b5b1e763774b07949328ee5f6cba19159255e45dc9de96a32346539c876987d1f9a519c29794d920225214ccb8fff10b65eb479697e71cc1539e9f99449127a175c4a48463026e0944c8e9205079645d499294e6a77b376c4a093f334da24f48068947212a646c8bb894920ca57c49b980a322a234b46568bd316b63cec6ee960f292651dcbed928f1d0e55048ac92af33964694ad992571ffe01c49de9a572fce6294bba9866a40b25049f98947127a587c04383ab129256cca6c8463026e094405193bd34ae481471996a10fde00e40c59169071557c6806909534da42144a3893d27e6376cc8d893f22ee2d1c9b98e9b15ae34b46568bd316b63cecb07949328ee5f6c9478e872a8241948ac894917524ae4bba9497158e4ac2a8fc93d27e6403484a9a6d210a376c4a393731d362b5c6968cad17a6646c5ad8f3b2c1e524ca3b97db251e3a1caa0906522b225245d4951f1bb642548068947127a69b4656949332362d6c79d8ddd28ee34b45e9960f2fb64a3c743954126e62524af89419213e41948ac97c92ce6525484a893d2c3e2504be48395059e41cc92395571eba598cb828d3ca92b5f94a4b9917292a5f9aa8fc93f168e4ae48bb9775292e2b1c9585073a01a)) (q (ReplayFast.packedGroup 5 0x5efc69594152d7a66fc784956b1a7a4df45a49651128224f4b5e944f32795946b289376a6fb250449e894728923c44a0a96bd337e513c9be993d22495af6d369085128224f480689472046512474e9237215e2ea493b931f17a64fe4bed929932065efc69596bd2af624f4b0f9768aaf7646489256bd927e2d24b5e803d1f6a55ac69e965126ed5af64a396bd127a028cabd5377b4da403484a8ba926ee68aaabdd023128e55ecc81935708863d829abd449128e408c49e9561128255ec19599031d3a4d5c91b981d1e0224f4a9f893e9e033c0472295c4b27b24f4b0f894720462504c9e99072e165ebac81d023128e2504a24893d2c3e640c051993d320e5084b8597aeb20769b47888941127a4254a248947204640346ed99031692381c56b972d1de624fc98b914d18ba4c7c5e99273252a3e647c792852f7e3a7476492371d9632b4ac1989f30c249ea703d0231282251cc81893f262e381ac81d919224b24f44a08ddb128e408cab09a6d28923c44806909518ba4c7c5e99273252a2b1c89294772fb65924bdf99032a9645347cc8f8f250a1b5c6958e9d27d242bca6d9913286664c4c2f57bf9e2224f44a09023128e512491b97bf241245d478494152ba666fc7f19562a41324f44a090231e22251ca2495612f7e48246f392371bde595c96593e928aa612cc9295d31e123f8ca0a99bf263a46a26f7d7bf1ecb3c444a394151ec95efe4a0893d24125c74bdf893f169232b46f7893d128224fc904923707864524c9a94549bdf34f46f7923b2cae53ccd369023128e5124806909517a63a746618f93252a3e645d493cb1c263d24b1190369bdf250449e9209246e4b2c6f783cb28a94826904893d28923c44c919069127e118c09b8251321237f401c8f3721ea621a904d92320d224fc09b92093212408c4a38f112892403449e8531127e41944538fe32f7a4ca489a8e051e06621cafe96c125fe59f49da81b32239648e49e9a6d1bb640349f98947212a3c444a09069127e32b45a4914d32122d6c79d9065246e2b5c1d580872766648cc31972d17a66054b078ba9251e3a1cc049449128e3a74811580999865654c0497e52aae332c7979a6527a234f48a48dd5328541a690499091ecb3c4449e9561128e408ca248f650bae4194aca90691fc644d4781852f2a163b9c9f380a331921faccd790dd0cfe4c6a904cf11282a251a8a4c93d128224fcb828deeb213250449e961f246e642419296572596452449e90231282251cc849237064a0f2cb2b92cb241264241538d3d330249f2904d20908020ff497598f8a63b5124788902327d24c7482f937d105a56fac7cc94127e6) (q (ReplayFast.packedGroup 4 0x376c961903d2a8251246618fdd263e0eacaab9095328632b49ed8fb5201a5e6c8708ccb27e654e4b8e949aa7e74fcc92f5943b28625027b2d0851ec964668428f65127d4fa69f49919127d4fa69f4933d229a4ecc7bd8cad2f293deebdf8d2b276645348428b5b1ef63cecaff95b717a65f6c94c903d2a824b0c83292472aae42549ed970521224c7cc9a92371e1205acb39957501de5ec49fc971f2a72332c66192af258a5582b39d673127948de1d5931f246e5204b0f92af24961e84c89533da10a2d6c79d95ff2b6e2f4cbed96492b2a31729d9d3b3210a2f4c99e9a6d2b2a31746ed579baf36408a806d00d2fc94f6e9ed9022a12b4254ac1561fac3e598c49e5a6db4da50ca7bdda6d1ef5583e8069a6d2c1d4a6680692989bb7376c9eb5281b4da4a044a05449a892251c74e9022aa734254a9c52c5a0464b147884f3bb4da3ceab24cddb2c9142462678940aac355848489448b2275584c899448b26b2504c9a893cae0b5c144a055b7ab6e2502aa0d0952a81555e84a95569d373a6c49e5237928248dc49e514da29a3c42925c93d2496408a9fcc14112814c7e0438940a55f4abc4a353e9a7d2408a93bc251127942be051893ca10b69b48429023128224f44a394491e22403474e9237215e2ea493b931f17a64fe4bed92993206) (ReplayFast.packedGroup 1 0x2b2a42145ad8f3b27d22b5ca3b99192b6e2f4cbed8c5d2c9245347b28b4930c6583c93b90af1d365efc6958ac72502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000004080001000000004000800089000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000004080001000000004000800089000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000004080001000000004000800089000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 84, 87, 91, 107, 122, 156, 175, 182, 205, 231, 234] 0x48000002000004080001000000004000800089000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
