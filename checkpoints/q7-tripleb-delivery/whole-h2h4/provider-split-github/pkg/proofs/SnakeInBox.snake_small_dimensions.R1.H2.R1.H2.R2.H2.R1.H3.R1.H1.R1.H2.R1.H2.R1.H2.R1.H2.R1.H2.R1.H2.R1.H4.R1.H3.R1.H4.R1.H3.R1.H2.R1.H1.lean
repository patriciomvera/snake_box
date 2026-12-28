import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a224447889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c470881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5d64234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11d88a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452835) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625449883) (leaf 0x133836))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x1622bc56831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e23c4580f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x16228448889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x104169) (leaf 0xc7d8830e)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122814)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcbd9031e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc4581300)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11a804)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc758723e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xced96242)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xcad8e240)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc357f2fc)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd259d338)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x120810)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4d897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec598ab) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11f80e)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1942a845)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb6565234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc6d8623e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbf57723a)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xce595242)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xba56d236)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc758af)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xca58d240)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d454839) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xc357f23c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc59837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x122894)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x121812)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc4d82302)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10316d) (leaf 0x123896)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61d439863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c861) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d42a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcb58f240)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc3d802fe)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd2d9e33a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x120890)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11d80a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d893) (leaf 0x118629450))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcd593242)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11f88e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e434839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224447889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b7213ccf2708c23ca213bc81b16ae206213ac8f7155109be79b81251e7109a606380cb0c8d099e36586c902150936449824c84cb299c53c4263952e1a3c344823f01ca043a12cc5ab166a16b2128c6c70d8a042a127c61f13650936448810a84932a443878b4d0e0d091e33d8b410cf9091642988551551090e2c88b350b1d02fe05f810e84832a343248b410c8d08fe5228a49155108ee54e8165047508f6549884516ae210a0f7c1ef152908ee226843c8473226436385610a2d08de5498237160a0b1a11bc2cb152508d6546875d0c5208b2119c7a5103508b654684df138a1922115c40b0cf5039646a80e511b508a65488a4b0e09089e08a86bb0bca177210fca9d0d7628dc50c421d822a179431285dc84371cb410bc85710a2043a109c46f0869083e2398a51152107ee47281fa83fb0bcc17a810883df07bc45b81fb91d2043a0fccaf90dc507de5218a37087907ce43c887d021507c64248a9283df2a5445980f7116d07b617682e90211078e16882d70219073e7ac8f6882a305446c641cb82a2362a0e3c1511b11070e0a88d86838305446c2412d825a327a0dfc12d193906ee0968c9a837304b464c41a3825a325a09bc1371921068609b8c8e833f04dc646419d826e322a0cdc137191104e609c8c72833304e46384195827231ba0c8c13918d9063609c8c6a8317002c63141898286304a0c3c143182106160a18c0e8307050c606417d826a2fc209dc13b17c1058e09d8bde827b04f45e94145827a2f42098cbc3028a04c45da415d828a2ec201dca890075056e51b85290dc505665478685164e1a0a0a9c6890bd6193a0a8cd810002360a0a7c7130e2a1c5c38c810f10da21c4554414d92962534085414b951a193c58e864c82932fa45f5805d8a56017454a413f8a7a2a5a09ccc67022a31a209bcc85190e032654785fd1522032454d413398ea2b7463b412f9942328c078c0f1151a1884547412d9926046464a412998aa314c56a8c2a811b023461f400b8016313c61f812b001605040a18c4f0252300c6098c230016050c09a8c4f0252314461b8c391856307c6088149180104ae5688c16825330fc5fc8ac717f5002e0a5812d028630540a08c07027e2fdc09d8be7027204ac0978133026e04a40058f671eca2dda005c00b170904a60948b92826f04dc5ce413382662eaa097c12f177504ae0958bca827304e45ec412d8286050409a813b027a309c6148c171826300c6028bfb17e62f845e9814d026204b45d98bb5175e2e8c03f8ba0829b2f0c2d38bbe8297050c0a08135187630f461581471846304c602814997e22fa45608bea828f30ac5658c16828b05145cf8111174105160968ba28287302408b8c0a828304d409f8bf4826b05040a18135026204b45e28bc7177e2ecc5da8baf174601f45d04143827a2f520a0c13b17c504fe09f813d02722f5a09fc13b17c904f65e68003179d04ee5ed811317b904e60958135179104ae097812b177104be099812f175104ce09b8133173504de09b81391eca3d8c5ba413980162e0a09bc129172104d60958131176d04ae097812b174d04be099812f173104ce09981351ec63d845b9413580162e02099c129171d04c6095812d174904ae097812b172d04be09781311ec23d7c5b8413180162dfa097c129171904b60958b95025a04bc7ae8f5b16d904be0058b7a825b04a45c4412b825604b47af8f5d16dd04b60058b7c82572e2c094ca89170d002e5428b788013002458d800a824f002458c800a824b002458b800a823f002458a800a823b0024587800a800f002457e800a800b001455c80068233001455b8006822f001455a8006800700145598006800300045588002822b00045578002822700045568002822300045558002821f2a2c5438aa4821b2a245428aa282172a1c5458aa082132a145448a9e820b27ac00540ff9272002a07ec7db000d03ee3ec800681f31f5c00340f78faa001a07ac7d3000d039e3e8800681cb1f3c00340e38f9a001a070c7cb000d037e3cd800281bb1e6400140db8f26002a06cc615000d035e309800681ab184400340d38c1a001a068c60b000d033e3048006819b181c00340cb8c0a001a063c603000d03162ec80028183175400140bf8a9e001a05dc547000d02e62a08006816b144c00140b18a22000a056c50d000d029628580068133142400340978a0e001a04ac503000d02462808006811f13fc003408589fa001a040c4fb000d01fe261800280fb1304001407b800e12fc0024077800e12f40024075800e12ec0024071800e12e4002406f800e12dc002406d800e12d4002406b800612cc0004069800612c40004067800612bc0004065800612b40004063800612ac0004061800612a4000405f850e001202cc2810009015613d800480a709040004051847e0002027c2370011013611a800880970364002404981ae0012023c0d500090116069800480870334002403f80d6001201ec069000900e60288000806f013c0004035809a0012019c04b000900c60248004805f011c002402d808a0012012c0430009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a41a8834e859704441df4265822a0b2a125c00104aa0d5c125400980120992268c113050908e6089823882a7054c546422f830208ba267cc550b82314a21ec5931656166221cca9d087a2c3421c40e581ca2a5a266c67f151d132e3428a8e899310f454e4435886a2a72263c70d152113163848a9089871c2c54844c18e0e2a4225fc681151d12f63418a8e89771944546430b86162a5225cc0010f3904960928a5c896f210c54944a1824e128225ac1170aa512ce45c8a948963237454b44af91be2a5a256c8b5152912ae000824a895322dc54a44a78006143a252c84d1525128e4228a92893f211c549449d822a026a189c31315290a260028288875f0ebc54d43ad875a2a6a1d5c3ab1535048e0918a8c82430484546448d822a17720e4c1c9152107360e68a908917193454644898c8e2a32243c64f151912163248a8c8907049c53a42cd859a2a4a161c2c31525120646d8a9688ff235454b447d94362a7223dca1f153911e60048a7888eb285c54e445594422a7221bca1d1539065650c8a9c830b10dc54e413d8226145a095ca8d0c3e27143264073832a01cc62e8c530b823152039c455030a30fc0958185187e1154039813d186230640c183eb0292058c0a2840b02ba2eb455d8bae825730ac617812b027901ce0398c1688e739241868e4a8237046c54642a185320a84084447199ae1a4466c435f86be0422234c00909161292230c1110fce13cc2664459935e2d644d3440b88162f020c2c185188d09e613c8f2c88af09e47954455830a31220a4c14917d90fae1f58bfc88a719f4547444f9e0e3c2420a8a9a880310442008aa686872a541a1843f8f6222ea21dcdf505b237da218cd270e3634a2215ce4911d6392a213c69b02ae043c212c0050219108e6b381811ac9108669a8d371a4e34a468d8afb1a25107e6fa88591bed10763828a90883728bc5148aa8882f28dc51d8a9504be0e1a209c9db0682269a207c25f08be0e1a1d4c8e711c62aa21a2c87b10fe084e1098a9c83a32a440e881cc866f0cdc1a28334869703bc105820485c72a4429d822885931fcc26b881a844b1894315810a830308943c28a9082ff06040bf8108854f0d241a5818b8a7616aa0c3c2a7153905f604a80a51031051e18e88eb1529050e27a84f702830b2454941398c7218ec085413787522a6a09ac111099904ce31a862f021504b63f289bd104502366fa82e31bed002e099840f025a04dc09d8c830272061c0be800b026a05040a18c6318a631940a3808d182e31542bb8bea811b2fc4602808d182e31542ce8bfa811b304c6008c11184a30dc0468c4a82fb05f460f818b025230ca0c3c18b0252061c61b8c4d00163192207c12f195904ce6608cbf081e32bc0998cb0881f04ec63f81a1037e06660978caa827706642078185189a04ec0c38c38881f31840c28c47187e317c62a8ad718a5061609d8c351866051c09ec131183504ee098817d184104c60c2840f082604ec09e840b0261104e0a48bee881f0fac5ff440b951e2efc27b8bbc881335cc0038d74880736bc0028db087f736f41fd8dbd053e36fa1fdca930fd236fa1fcce83055e3a121f9cefd138e3bfa13cc2791e52113c793427984f22a721f8cf49024e3d2a0c4cf5100123d4a0c3c17d184a06241f58141180505f60c383f1029205f21f8c3eb18010fb654b83ed1b4636841398a9a87db2a4c6d087c51b450fae5fc813f17f50f8e6298c550b9e172c08743e19bde380c7028df51bee37a45848dde87b71fc448784d510350f4626c8650879f297c4e189a8879b27444dc89ac879326bc5ad89a8878f24fc1e2c9bf13590efe2ab84d309990ef6443851f0a2d0716064813f0e0607121d8c5550aae042a1d3c7e5137a26b21d2ca8f0cfe032c1d0c0ad021d0e7e1c9872f04890e6e4588a9481972a3c18c80cb0cfd0e4e3988735042d0e0654e8a1716c2287a1bfc9a9168a26c21bec43b15390dee4a0894302150de63258a8c86ef16bc05c83758b76043a1a8cac303590d3e0e980a9035d0d3606181c486831fd43fd810a86730fa41ae8386865b0edc1dc810c86570f8c1f68aa686532a4c15782cc864f21ac43a810e864b2a543d8890b110628c418f4321952a22dc5a988b8817316bc05c85aa863f22cc54a431b88960d6c22040ff83aa043206dc0db01fe2aa218cc67b151d010e021810c862f1fac08543158ab6241a13ccf271e5209e451c8a9486231c8c38e8aa8861f16fc11f430d91f623d408742b58ef20ad2184c7ed129626a2182c45f06150c0646c8a9685f31fb440d42e799ba33ca172cd2703b234a216ec8df16622362060c8bb152902c605880c1021508ee1ad823a859f16f434e879481ab035454642cb8bce1772163c867058d047e788811f1e250b1e2df893c858b043c3d588ba8583386471742bf8c3e276c3f2827e857b3a4408e8e928577276c4d942b19e660ac215cc70f15210ade1ad8436856b1d742ac8a6d0c52099c3aa426f84de3cf2158c26f1e750abe49a8a96855b1fbc40d42ab86aa0a02153c43f15e610d207ec2a70b6103e607c80fd10310aa607080e310310a9e59185b2852b2a343ae8629050f2a3432580d10c91035606a80d30c8d09a61348a8c850b155428b428388a210ea140ca9d08de08ea13fc9ad16d626aa13ec68b0d1e2aa213dcedb0776)) (q (ReplayFast.packedGroup 6 0x3412332c0af034d198e22684408bbf08942ef429d92960a7232fcd270e5234a232ec0af0719033626180cd0839196e4eb80088caf27144d4429d8f4a12e20bbc29d052e04220bac17502ee04220b4c16702d204220f8ca93093e2d540f842bf938a0afa328ce1f1c4d193e66b869719b1193654d8ec704f6153c7698ee70c09192e6c782611b21192623b8a9a8c23184454b43b59b1e1ecc6c843b3876a0eca323c7b112e5177e2ef848c8c8b292c29d82e3019a130a320c43716d611f2310c7130c4118f659088208c57123408545e182161784246462786f60e9a310c7191551186e7208e568c2f01c403680910749185604a80810b591846308861383f61202252ca93042e043c3df84a48c232a5c5998533095d183e3d6881e8c1b08944d445fd8bfa2a4a305cb3906f118267698ee68c0f051c08646058ace0fe4137850503320ac40df43b387662a9a301c091014a16b2300c717021d17fe6828d1a8bfb17f45aa8a9309d6276c0f845fd952613ac4ed849e8be7148409e40bf952e14ec24080e5017e16c22f7c717098504b610b810f0f5a04b22eec9310bb912be54b81fb021e1efc25745dd8a7613d42d545db89ba207405683788bb32a442fc8715098d0b1654a81ef03f6149c16245d789b616ec2cb45d583f6043c3d584b28ba716e429885b08ba311440c245cf952a1ec4520831e8b97137c4e7881a8b9314dc09e43ff87fe0f722e3c91909be14a43b385908b87042c2e181348b8b135409a45c38c6218b408545b781d604222d4ca8f13aa1a3c26645a7896e127c07183a48b4b0d641ab810886df253c54e836f1535168e29285b90b2916863d384b886bf18a43aa435d86ba0d7a2cec0af07ea097c2078b110709166e12984aa8b1b095c255458b86da0dac0844587889611022c2ca9d146224fc0ca45698ad204f22c0c2a3054a04222bfc9471292042a2bcc9470aef1f0425c417182e202840d345759d6a3b420e1cea51cf2070a2b8ce4f1cc515b61f68e3e8a17388c71f45019c4638e227fcdfb1c2113f60b18de489f7373c6f244099b9e37aa1fdc40907f513e66968d4089e334b46a344e9859e345a272cd011a2d135e6808d1c8347068c679412f825e333a213ccb5199d108e0978cc8883332d4664440388061404728440387da13fc71d43ed87da13f471243ed838213ec70941c1833a108c6fe419d82c6100c6f3416387da058c0ce81c11b2d0fb61f68dd082c7105c0b184f91ab1105e1f984f11a850fce1f884e91a5d0fc616784e51a310b3e16784d71a05098e345868d04c50b3e0d1841719e9068e0cd81a319bd066e097819b199504be0c6812f196d0b1e48a811d058d001e3b28007059d0a1634b8155084d09e6449851d02261af429b82848083106402041318262142a0a4c131188605241f98c5a831b04c40c683f11889047e08f82788a07140c13c4507823e141a2b3c5030a0d158676c8eec8aa73b5c77645519db23baa2a7ced71dd515367568ec28a973ab476045499cde072a2a3ce471cb915167228e5c8a87391c72d45419c8a396a29fce191c6114f66f88e068a5737cc703451b9be6382228bc1bb1bb505466a681508a2b353c0a845139a4a34e2288cd231a71143e6928d3a8a1b33ec686400b801633aa285cc43031904c628581311839142e60c8c3083133d040c441bf9e7e06220d0cf411e89066679f8f4480e701cc669415d80e63342005c0730016335209dc15d197101ce2858199037e0684039813b1901142e0ae8cbc8a13057465d41899e860622137cf3504dd09e679282788a0f3c8c13c44579e42115a282cf1f08ad047e77d811e8a073be408f440b9dee102a1fccef508150fae77883ea83973a040e541c79cfe071a15ece7d057a0fe474542bd857a3a62280ce3709ff388427ece0f09f737e4211cde308070fb46e641bb9b3a06ea0dccd9b0371067e6cc819e87f736540ce43ed83820fec2018d9307da3692201c4031b650fee1fd8dc082a335840a841919aba06420c1cd5b030510266ab8162838313e40e084091aaa108c6b44409881235da27ccd3f09e334ac274cd1509cb33fc26bccf1082f336c0d1ccc7033704bc659418d98b20522097c3f3025e068c0cd8c7918ae0632097c12f19490fce62083f1983230b20a2cbaf0289073e5d681448313073c0c483f11e9d06260c48f56839f073c1f983f11e990fce0c48f54823f047c78783f31e09047e08f8f188817102c78683f31e05102e08f8f1687d70fac78583f31e010fae08f8f148397072c1fc8e8e83970af474e41c7838e0fe474641c7857a3a6a0e1c1c307f23a220e1c2bd1d2d06ee0dd81c307da36b20e1c4031b7506ee1fd8dc8837306e40dd83ed1b5506ee2018db883730fec6e3419f833e06e41f68da88373100c6db419f87f637120cec19d033e0fb46d3419f880636d20cec3fb1b8505460a8819d084635c20cec4091afd06460e58191084635ba0c8c4091af9060e0e38183084635b20c1c4091af5058e0e18163084635aa0b1c4091af105760ae81bb00e631f40cf415d825e32a20a4c149037206740c88c7a829304bc653414583060fac0a48163028a057420543bf844a0d0408584ef077d0d0e10580af03590cfe19f8342824f049c52f8a74813704541ac80a301350f46546868d07a10ef6519841686a3044c1de434f83a6) (q (ReplayFast.packedGroup 6 0x2a9a3a6c10b026617ec357874c8ff3162c34c47eb953a21ec51b87e98d661bb23f1ca9710f6292c24047dd90f61f723efc08902111d362f4848c8e8f13b43a346d189da1d32265ca8f1526132c35246418c822a72265c7c10da1026634684be810b026404284ca8fbb05343ed45eb82f217aa3edca3706c71acc3cf436186c20d8c08445cb8f62172a3c5c37b06fd0b863c5878485bf0b7c1708aa68fb3068c661432386462a5c2158a9489ef13dc547477d9ca60af63be8e6705791f5e4bc8edc8fab165458e85968cfb1a3433e43239c920c8c72547d3947e120a170cdf505c237da3e8c37b0f5212e216fcdf71bea0b7c3e7c41f15251f366fa8b091bed0b8642c82e1152515c62b881c2862f1fc418b47cb925a1f2648689068773130c59f84c4817b2a6c1dc80bd026d1f1e07480ed02110a7e14f87e9152500f60d3803d03591f165488d1108621e1e68d8d3085ab2a3426f82d483a7021c2c040098f0e002207fc1d301fd1f0e175845108811ee654786890bf212f23dbc9d313b20ea23daca9d08de059421c467f95221bbc06680be8c3b2a4429c86c704510bc6178825305161a621f2c3e50cfd108669b84211a22346a09ac4f30c3a134c09a47b38262197c08747ad8c3a0b2a399cd270e6634a20cbc19715351e8e3bd8ebc8f43149408743c187822a6a3cfca4b1445010e090875900851e763bb841c8f371d6c29485908de71bcc001810c8f332a440e68ac503911e5e3f7824e8f2b27144d947938f860eba3c8ca4b15361e3e3b18a90815702ac1dc83908cf72a4c20f8dfe87bf2a3c3b9867a82af0f7c1ff415599ae33640aa815702190dd62dc83748e0316bc59785b2813b027405bc0b70939017e02f810c8deb2a342f889bf09090ade54e844b056d193612d83848c972a340578273804e03b408d41978f8a09cc5494193832e064c1c345a183fa152e22685ea8a9315fc2d044ad922a247c55443e19526275442a81f0839f2a5436c84ac838f073c380864b1bde146c16085410a92152c3268ebd1d56071c7358e571c8238ac70b8e0507c21bd23c6c1cf0c9918160e786048a07073c281478b8e0215220e1c64b0e02070a1f5c1cf07d50af638082bc8a13113c28443fb876a0fea0b1c44f076a05140b18dea833f0ed40cf43f3889e05141f98d4683730ed40dc4517876a145a09dc44f027504be0a2844f025d01ce227807287db05141da844f07da38e20cec44f076a05140ce44fd828a113c1da84fc89d3113c0a284e887e3113c0a283f08383051422783b503823842211c145089e108a20bc44f028a105a3c4c145089e0fcc6a041a3889e05140d1419b889e05140cd418d889e05140c64129889e051409442cf889e05141678d1c8a1b002c286456d889e0ed40a2856c8acf073c2b3411f839e047a283c1cf0a0d102e0e7840a87f3073c1fc454d8c9615323c2c64b0a951e0638081c683971c0473881ca8efb192c754477b8c963aaa3b8c55f0ac6042a3b7c91f090509863d9826115291d8e061849c8ebf1d6c3984759823600c4090475195a608123a6c5570c6a04d23a4ca9502161cbc3d2831e8e8f155c31a85c48e7f040408181088e770b9469a4737936a26ec554472b80e2139c1bb43d1951a0f4426c868d0e551cce39b8733021d1cc63bc86330ea912a62568b4f09511cbe442888702151cb654684bb0e572cec1bc47279a4e07ac6944721953a1b0c52584748e3f14cc18045c198aa1704629471d8aba305a387c57f02161ea44b942d58ece1212169c2d305aa2a9a386c927120d1c2e0f1826b059919be3378a968e1310ec6f487079b96374a382cdff1c0210ec6e584fa8dff09bc28282b10dfd1c0e2608b4908391afe3f087e7021518364e2860c87870f0c54d415d937a26c2005c44f19860574005464b9d3e0dbc750444f98ea02cc63b41cf889e2a4c78486be828b051427181ce876b0ed43258a948e0339d44908e728dff3d1c0c445d58baa2a5237ec61f15191bee07786f9880e0f7237bc47119611bd66f08de88de7260c4c0810e8adf042c099856f09da04d2378c56b0ade042a25bca6b127e288a138c4ab0d3209c454989db096d01fe04780990b5901f603f807d0b551bbe2d880850b551bb654e8a4b0c811bae2dd84db0bae2ca42c945ef952214bc2f746e98b7a16fc55446e390d226dc41146d99656030236ac0fb01ea12b2368ca93151e276c27a81330b4d1b3e2dc852f0b611b36410882309c6271c08d45358a6a134235fc9db151d093e4e2824e8d572a344e785f104811a9e12b86988d4b2a4c4ed84f5096d1a8e40e80f510351a86546861f02a50eb608581330bea0eb234cc26d09551a4607d80e306011a1629d8258848f091c5474683951e1a242fc84ca8c1f085c307810e8097012c0864159951e1a242fc81588c7b18f4411468185b604322f5c46f0881054e54686890bd6054c59084ba8cff0f7c553465b9492196a33ec689021d19ee34584cc8cf32a5c525853b08fd19de7738ee904f63b1476746758f4212e20a4cecf1dc504c669387251a5104a60988129029119ce6e98de88ce3335c3508cd882b717ac3b3815a8bfb2a4c42b85fc8bc314dc08543ad829a178216ec2dd152d04de54d8137160a0eb2337c8e90a621202336c729021d182e305848a8cd706640df466999ae1a6c66c466799fa) (ReplayFast.packedGroup 6 0xf641ea838702e61ec44de802704ee0aec5494135848a02bc1e583d9042a1d7408d84e30eb229b41e98135127e267454d8a8f0d4a0e1c203888908c62a4c21b8461029a0d4428f84a911962a5a15dc6f9153507060af8a9082e70e1c1c88585086605cc0b7810909560e5c54d4135826a0e4401e832d153500c60188a96835f11842038a92831f29b420a893f137a26cc3198a8e826b118c22681948063091453680af07a60f2c1ec8415122205b436486c30d962a4415d805d11fa228c5498a9b151e07041c381af031e0754018824f026a05320d7c20b035d070654786330d921b2c549834114da24fc4d9895b0ad2070215dc245122223f45498919048a02bc1e983cb0d921b2c54d8a8f0c660aec444838708c624243a4491194da1cc4547490989aa118215dc633137a29b449f87e5057523f61e983cb07ae0f641ea86f9153523d649884ca91df246427185908b9f24642e748eb815e11341c8439f842e07c2122ca9d07a60f2c057844d07222a6c54e83d307aa0e540b584c884370e7c10d824491c72b3c19a46018e2a180246fc0a309391a96057844d070d170e49886a48383042c3b884f309aa170a0cec8bf05de1c740ce84ff119e070237fc8cd0a0e1bfa46ec2e51a21236e6998cfd09c9169e27a80b90b4d236654784f513b61332278c4f103050c66064831891af271c4d448d58b161102469c0c90135137626e810e91a302bc43248cf9bbe1f346f048cd95363cbc23b8f3085df382c1778e0b152e21fc70642ef952a0bbc70648c79a4210820f5c595163e1662052c17d014a2d6441041e783d6079c08648c38c6e2a3a460ca950f560e6a45fcced02da33ba39dca911a26347c39d48bb953a112c1758184856f2a7424782eb056d22e61c78adf071516de3d18ed281e703cc2db48b7869e22c245ac4fb116713e41fd44e184be22ca015c4e100562a32459c44b071d22c607f810d00b606ba1c2c25f070922be38e85c10fb11e1e67e82e51a0a1e1a456c44d035922ae1ad844d0cb922a648789210669229e38e8c3f0b82066a0c6c71d03190f0e6838d1b0785213e27a8931109d22963d68dec87372a5448c8529073519761f4865c91471fb43f9810a914301740d341e183c60784169418d8b82063244fc9af16ba26b2404cad30669201e40388090b21227631c848c8acb15942e2489b830634c46a2489982d6124c3c24897857a3ae243ac87508e90886110889582be1d42326ca8d041602bc1a18759024200f4024832d0c9a0432447c0a3070d00fe185803f0625220654a852911012236061809a8307211c0c143fb908e0fea0c8c84703211456423851482a3211c0a8419d908e067227ec84709f9070642381c09113117c057838516220e1a440ca95146e0c7a43acb4b08a91f2e2ad87ca8d0f156c48789068beb0d741f383dc81a317d424680d10d0d1286041855d0bb9111e22384a08f3f222c3cf487388ee2a5c4458a2290df246426f859090db02bc105816900ae069a435c06b00ce2a3c27a88348ccf34d421084310ccd219622f81a690bf271c4a9836f070d026654784eb01311aa666b86a919b10f0e1728d3087830f0c1e045dd8efe1772340cdf51bee0234340485d80e201dc2ea485b952e060411086450ba612ba42cc66f095d2156275868d09991e863d08a948de7001408743c187821bca023c047071d1ebe29b85aa8f431e840f74619952a23943d7436980c6019c30c85e70bf60da2429c017002207f2058c0b10b21213631b861f0f0a082c546484b936e274c4d946bd8d761af408543279bea0c9c6fb484990262c742d145cd8b9a136c2c748479aa608546a8407380e6330c6664415882a2a6a315c5630b890da62bf862a834b05841b48762805b2bbc0d24025805a0094091484595222a5c525853b0cfd08ee11d8a9c9087147c09e483f855e249c19a417f82fe0d8424e483b9962109c6718cc3083120e6547818109ea133240ac28d102920d6547813306310d7e53687770ab20d7a419ca6d02721ddc418c5590ea909d64778274890f2a3434485ed090d065e0cb8a969053225454b47af8f5e073a165c0650595209e1a08134902b0cec19a47478e5e1d1a409c5250b72165a402c36706d21db23ffc9310d091ff60d687f9958606ba165c22505951f7e69381e71a511f6e3fe87ff04a11e1656682048a2728c42a6450f8a26143c6938d291a3e344c57d8d108177164c05d85908ef7118c51887b48a9b2a740ca8b4d08a900c61c58121023600c419641cb839615320cfc1cb0f09060e0c1819e80e701cc673454d8ef615320ddc77b1d7d06e60dc83b5037637723e8c1b91bb11eb60dc8dd68f0339b43c0476d810e1f7a23bca9714a211dc5484415882a2a4c4ee8a8e842b08543b68a8c8e1f28c4387474d86f61d323afc0150ff11d1e03487d08a9301a42a4472b8ab21d7a353c29705d21a9a35bc87b0fb500264ec80088c8b01bc39545798c8a2a4214ec7ed053915a644885788a431adc290856885330a6440246d98fe61d1a178c36b05e11b5627687ac895312a454a465b925e196a07ac0f5152a03ec36c86d4884f142421342398a3e14e411c47038e062a42408c7ff0ffa042a407c9c50d45203652584369017136c410480586ce1a62401ce6b0f01200627a831887ef02242c5420d87ee1282103c20d040e)))) (q (q (ReplayFast.packedGroup 6 0xd7e47484a8804f1574013430f829a0e02131ca8f152613d459a893104c6155426542638a6216b20ebc2510a69009e48c8026838b029c24e412d8f7619d2093c2670e61044626c85bb087903d63f287948183147c11240b58d860d7a058c111077d009e0138a8f152e057c5488a9b080e128454940278eae009c54683d307960f5c1ec83d5082a02c410a875d0eca1dac1028785016a1be454d40b5951e187c0c08a9710f62a4c05a80c50bba236427a8931129a0344548868f0b5e0c3c42d40b1953610540138a8d0eae2a3c30f8407152604b454b826307960f4c1fe8405016222e41ca80c1010603d208ec6c501ff17ec24640f5952e21ec2ee8931067e047454840c1952e04b454783fd080a101c54980270eae098c05883cb07a622e41db8399072a2a3430f887b082a292c54880f50f3203fc001822d0166030207aca8d152e292c548887b1526187c27a8931023a03d4546861f05f60e1c059822c81eb03d412280b30459047627a868d013216ec41c81c50b6502c63ab8027151a187c43d89bf07a224fc518864905d60bec17e84df0dea12141bc80b30bce1a2c34781a703521e340588a31137e049c525823f152204740eb82068163190422a89a100f21cf40584263951a187c20a840715262a3434484f5097e031c25d4241951a187c4df8486825b04b40138a8d08c22a5c1ec83d5042a1d743b582050f0a060454d8027151a2a3c30f875710f6101c54980b51262196c46c84f5022a116c2d7868f144e1ba2096ca9b004e2a34547861f025a27143b0412d8eae2a5c20383d507ae009c096824104c62a3a19fca9712622162131c75710f6101c54983d307960f5c20a84f51262098c07a8463048a0e3c053839709561db2060c24503f60e1c22f87a10f560302131c3d307960f5c22f8387071e029c1cb84ab0ed903d654987a10f7e03d42514241804e101c5498a8f151a1a2430f841509ea12fc063822c825b2a5c43d8a9309a22a34547861f137e121c1e88a31024e07ec3248241067e0cec2d0812c8483137c471883f0e5a09042f380b500f210f42d185bf0b3e098a2d0c52510dd1186013875708c22a6c1ea83d9042a2a343ae8785040a060454b887b07a610542038a93018a02d44988115011221142d04461804e2a3c3ab83d307960f543868a931536118454b8a8d0c3e21ec4df848707a228c432487c308de083c54889310c21118622684610cc51c361ec83d507a60f5c1e586f91535134653587f70e1902d605c80b50a3e13423c6c061104d1e261ba843c8eaf1d5c54d471f952e23a438f4757952e2a3c3c484071526020c2ee46c18d821d5a3c4ca9b15220f541e982808977137c25d4761951a1a3426c83788e0b330c3828a8e8b2b02542ca47578a72210a382c3510e0915de3d489410aed1cf63d485768b9f14a42e740b981722a4a268c53710fa134238ec08902d1113e08f8457089d05be0b7856c8e0b0aec37b81c28d9f37845498dd51bd21c1223cc93308f11a6e2e9810e8d2f147c29a466b8f620c7a324c6190f41191634b869b021d031654980b5018a21aa0d2c0a1034916d603b807506ea16d459286ce8c0b349c0f38d2889cf0dd432284e70ba32cc42da45c5902216ae4958906816b2a4c4988a8f09ea16ac05a80b9868202e22b6c0a1093914fe54e82eb0ba1143608b810e886f02bc122422b94d61fdc3e540b995262a3c27a89310172132a10cc9190e91009e10c843707a60f2c0578245004e05b40af8a910a1a21ec54b402787960f4c21b80af048a009c10c83d50696060454d822b10f62a5a286c6ed152d08ae2038a93151e13d41e983d908b6026c3b180c9152208ac4d1899d0a99116e2038a9301062a3c27a855d082a1db40008a97126209642e98537106a132c4cd89a1068203140ca4219953605ac547840715260f4c1ec8219151e101c54987e507a60f5c1ec8a9709ea116c138c93104e10866429845b152d08261048219040914161f8842289ff1c5c38a85d489fb13bc2e244e98d6214d2230c395071d116e3b684a101461e3a21bca9d02d610da227c1c1035e19aa21bc3d307960f5454e844d11d613241ca8a9a880714140d740278ab2009a122c46314620e1a013c0270eb6091435c8910804f0914013887b152d0ed645f88ae85df23340dd878c838722fc38e87d8828b0bbc38e88bf108e070c1da8145089e100c73141c785de23340e34433919a1812211c2ef09fd058e45f871d108e058a1f9c71d117e0fca20bc2ef0a7d0b0617782c0825f1c7409743ed85de1c7445f884707d90fc638e88bf09f90ece38e88bf09d10e2e38e88bf07e10d4638e842285cf1c7445f8416859f1c7445f878883471c7445f81a283371c740cd41298e3a04a215dc8bf05cd0ac645f871d059d09be45f850c801722fc0058cfb1a1d074617788bf0e3a211c2b641c1919a09ba0d7c8cd0561063e1778e1482e722fc67c4135917e33da018c2ef1c2d009e12280af07960f6401882150eba046c536891909c6009c12280af07960f6410a875d0236138c3ab87610d961cf409a814d153606bc5474135848a02bc1e983cb0d961b24451818f070e116c231838b0d4a1b0c0b683d9024229b420a89b308aa26dc54b8a910c9208fc54d811d080a0e641d9804f03a1009e09a802708c611340e086ed152d009e1e983cb07ae) (ReplayFast.packedGroup 6 0x82c332816f02460e8c027843905de112416f43db9526377c20f82ee87331fcc3f6874d151d0e5e04385770eda05dc25543338f620a7c3f28a930112021c2c5817f0eda1f1c08a816f11460e8c28f80690f861eba141c53f16260a0a0c3ca8d152e2a6c0418089010e162c54784d115260a340bf876d0f8e05bc1cc861082632c4c0c241138f6226f420a8a6b1206020c08989bd082a2a3c1cb86d915262c1414681310f1a061c0bf87b482270f6c0898a93072d044e20a8b050666230c0748131113e05dc089837a86671e340c3808906660e8c27c4131918603a444f857706de0dec25581130f8d024e45981310e4e1cf462a8c5307c6024c00286048b8725042e146f182521062335cded0c73380c0b946359c6614022bbc2f30ed90fae0fe821285070bac141411f9d763b3c77483f9023e06641f581be84531a640eb80c904510e5e1cb8a8e85df37b470180310a820bba1cbc5770bba1e54378415d88ca0e5a06fca9b152e124c54680df082a246431a893f02ba11643f987ed151e04cc28f848d05d611443c685eb0f1e2a4231ac4150c7205ac48c87b1137a2a3c33588c30c6a18bc3c6853f0f5e1e2c28f831f08c6061426482f30f6919ae0b5841512321ec422c866b06de250c14f817f0a7e228c089851f0f8e0c7c0eb84630746132231cca930fca19ac0ae88c312860f6433281810aba02e206fc7bb082a24643d880df0c72157c28f8a9102ca0d5429f877b063d1ed61d181d68f5f05ac48c829f114605fc28f81d7063e0e8c3d744d189ea1dfc3ff42ef9bd205cc3048e4105dd0fae26883eb1dc609ea3cfcdcb031d1d7e67e8d0509ae1f2a3a3c7c1053913ee7218e5688f3293c23c418f881218240c7841f1bc213ea0d7cee3035d1b3e1aa844d0f691b0667e838b1166237416742d38f4a20fa06fc9190f6226f422c89ab06de037c3f986cf0abe147c54887b50ef6114418f41e1965a12ca0efc1e103be0b4a036c07500da1e822afc55f0d811cf66588a8d11660b3c32f8285850a335a34cc0e90b9d0f0676d83c11db912de52584b68ac3335c3228cd8880b06ec769827b1dce1584202451794d61f6c3cf41d782de1db20bfc2f30d31005e00b801302fd01a6034806103ad003600a800d10d91456032806b0e8d02d63ae80b489fb1f9c2ab84fc86d301ac3628368837314540dc415182a206e220bc5150a2d07060a88516834307040d0419983820662018c031082d1a9e0188e2c82e700c4715407380e605ca0c8cd4b032104d66718134824f29b4093464b8fee2a722b7c8110add0eb635e83ac8b9f0584325448d891a2a52115c88304550f5e1eb8a8c8b8721e439e45658b862a4a2a4c07b10b90b2e03082ca8a3b01942a444e98a3a13a222dc5cf152902963f88564812b0254052435786ae1a9a14ec88505390f0e1e1845a89f305bc3b683310ebd0fee27c83fa8f3b2a4429d879c900f201c259486b889a06122f9c5390be51f4e48e87d2859f0b3c1fd47558eea1ab43aa476f9a6213c21e1c76f0785217e7198e3c89cf2a3c3bc80b887e701c4273418387e6060a42dc2af10112166105889490ab0ea447046e99c5238cc71e4665841605ac10243d592560f522e8c53109690dde1ba85d106ed0d862268664836b082c54e8179089a1ba454e81790926021c0448361099206d40c2820501d207f2429c2bb09ad13e61d982e509f1211e1758814862b29ac3f7892b06292116771844f87f20fac22745c5921a156c2e2483b8a6e03f23ccc83b0269063e700818e8c7326f431c863b11461e623b7c7331a611da652f89c10ed21dba3caca8f0efe1e5222bc93f02b906be08f83eb0382115c0d081af03110e3e1c78adb071120fe231844b063d1f3608c86808e6710c468944258f9a0fea0eecc2b196230fc2e081c283b7349c694873303ba076c212482783763b4a3fbc36111751f3629a84f8876b30ac65883b48b2b16542c8407f80fe129a33dc18f0f9a19ea3eccde90c111f2e22d82e51a611eee5368415127e11643198a8e8f5f118c21c479986f616ba3cac5fb10d51e3e128869702651e361b6836b0ed91d5e4a582510d2e0532398c14d02661162386ca8d07ea09ca177ce571c4e200c71e81cb0efa0bba37fcd490321061e54e8331010e02242c581868deb0d5419688ea8dd302bc45646cf82720dec4d7467599c204d2335c9ab16ce269a331c0e9111915b60b4856c8a272a7449f85128cb70d54352464b81421d8a142c28519b118461fa88ea8c1337fc0c745b59c4e38f2144c2d1051116be4d68b47136106ae0d48ad90355168e15d8d068b43217c4d5459f82be0d0a29ac2bb09c914be29785b48a430fac268c457035d108e45a8422899737546f443198632072225dc4e5116512a66ff818f1c4d0b6e6fa82db1bed128e367818e891b28c433544878c0a00143d9445b9a0e116a230ca8d0416192a219c7a31e3a10ca139c2731519116e68887c51a36236a22acd45030511166158c3f0b820eca219ced31dce10161fc86fe807713dc01d43fd889a02bc1fa8361070d0b9e17383fa87e3153c3d1860908650f66105889887af1a242f6848a87272154547421b8726086a1eac90b0fde241a1e9c5370a410f2e1f8819d08460ede21d8dca81732a3c54980b909ea24c43d74397888a13221cac4fb08450e0635786b10215)) (q (ReplayFast.packedGroup 6 0x2a7423d8b6303290a2e1dc8a9084970a2c1254229952208a42634769855e1e220f2c76b03c919ae394866a8d9f28bc3b444798f0611e2303c6cf153905fe1b5817e8abf21f42af43d390fa0f4a296c6071c910c061808a8e878b007400c8154803f008c00f8154877b187c1e2438588c628dc1de8a9516220e12025c38d00960482166c9c50c3e09fa161c93f090100be166802f0585146628c852c8fcf10ac70f85008907273451584828e971d2c54e42db85b62a72241c76b090509c6547887b152a20a477786d9049a04543f381151dde1f9427a8a9b06a609c43b647e795261db412b829915351cae49884f50b661efc428884e81eb276c07a42c791da248c16342719dde0a8c12b8270875f29b43954123816617a40d640338066048a19cc45f04ae0ce21d5c2590a620e9216aca9b075e2b941d54295951a271426f8294844b2a3411289c505a91f6e12e838e805b02bc22f802d11a111261a9810d065a097422447d7891e11bc1ed46079c960c8c30347d595261efc11e45b386ea043c29885b280971d6402540e381c2038c40f45f783a6021c044876d06ba163216ac5e505a9174e1a984970536174a1cfca9313b60e7a2efc5f70bbd06a602d81a88f332c7c40f462b8fe604e4315465782d20d2a15dcf1b0575092e136824a8b33016c0d545938c52195a1a7c15f04160d3a1a4c349152d0c2e21e85990b260174490830a890326f41bf43018cea11c43cc418f8902063c18043ed91e223e4554414587da15c40a2842b1c3d1eee72a82bc867302bc19c46af8f620ab64de82ac829f1eec433814e81ff1abc07f46679a0a1cec6908666878706342848ccd0cea341c15883c303051f4e54e844d06aa06123e6ca910eee15e23e5c91903491d7e42b880a876b0e2c1da42cf9a260b3a32ec353065a19722d7cdcb0b5d14b6296813c89e72a5c49584f282ab05545468471151d1d2e3618474883702cc11a4315921e222c18a440588361d2a15dcec7080a2a6a0c1c18d0a12333433a841905761d7c67e838b0306237427847c587de1bea2e9c3e90df5083e54b820f08de2a4429d80be86930abc1a485d28c27102c0a440cd952e033430947bb8c4221a40a745ab9232137c2c7437989be0de2236c8770b55011e023838688d30d1c23684688f6b03241714789832e20dc161420f841e2a5a377c3750fa90b6e133819485a30b042a041e5939a1f4a0efc2d105ae077a05fc6ef017d077e0f281de831f065c194408d8c12063c16d808d0c0a22ca063c0c70915172e48c85ca850f15643ae82870f111ebe729889702911e263ae878880a7014c08442779232137c13b479b8eba20c23c7ca9d0d862032154c2a905b91e0615783490cfd1d4e43883a882932a6c763827b02911d2e0928aa883c30b140fd81e083d303243ce41e583d2079408647458fae3b6a067c0cf01b2130239ec4df138a228c40d47339a620642335c7250de6079a1b7c36f134d158e3d6866a82df158c0b745e3831a178a34ac53b09850e6e5af839a8d27380c0184445985630fc22285c10c21115e3f284568c2322cc21886c08b172a341f4858a8bc7109c33a458b951a082c2c545a18b42269a2ecc7b1104916be5498ddf083e0e522c5c0af024114fe32f82858e4e0a12293c681022e0c9a27cc1150ed913ce29d8480895712ac3d043f387e6043a26aca931bc210ec3ec40178112005c3b6417f852e05fa255c7ab039d129633b884488930fa4057845f0721068648c8880831306840c4443989022d54180443582f62232210ca910eea1ab4109404f951a013c1ad83e90d490f8e040882087b705943e143b589e21ccc0c1439989e618aa1afc52706bd01be03783f2872f394c3c043338fa237b2177ce550f010b7e3e6832684272a442fc871504250ae65498217094a13ac0f8422996660ae2049cd11152233f46618c2b01262a3a0d2c52511d222f2075c0eb0349024e1da84e50125063e6f08a931baa063c6f48dcb087618220bec4db02fa165a0dfc0ef159a1992027c027009d06660cc81be811f147c18f404f9536023c548804f0f761b3a109c2b9166617620c3c7c508a904ee2fc810e81bf1a4c34a8aa8811f037c02789bd082a2a5c3a78753011e17cc1cc85af0ea61d3c2f9837b00f205ba047c0df009e2a6c3dd89bd152e1054249813b02d60a0c546820b0e961d4c3a78745168e10544cb8079151e1fb43d889190abe228c2fd889d106a12f405985e3011e07ec0e78113100d04ee2d7855f02760dea0b7c91909aa1e6a0aecb550e3d04ee36c8a8e8227118c450404f951a013c5488493153624640bc846f0f6226f420a8a8f02261f945498b050112021c2c58699072d044e089878d0b9e1dec3e185770eda0c7c21a80010a3e04cc13f411382f2230c07489ad04fe15dc1b78212809f01e40b58a8d09262a5c54d841501be14ec48c87b1137a061c199881b09aa0224043858b009e284413f88c30cca0604547878f000208a43b6404f95362a342498a9701be044c0418eef03ba32c4615818d084e229c09a813b00e6342c6838d210842002c2878d3d0dfe06e40c38dcb0f5a0ccc3d88919137a206c04480870b16138c72f842b1e3a14fc7198e1d08b61d7c22a8dd31bde146c1ed8089010e162c5468411160a2a3c2688de1072e03a454680a10a7e3874719815d1e3a) (q (ReplayFast.packedGroup 6 0x25f455443b3862e2a6a1bcc9c506f10e86344814a865f1fbc2404317953a05ac569828286031c1425d42db9526377c20f87d883171dfc0c542b593b60142091c0b30ff2048a090c6a90a19012628f8316808b01140248120806700cc5464043807a010a133c0a1035909162158650841b1174106423587d62a72097c525025d08ce45182c2840716fc49185b0840317c432941ff87660b9427841f58fb62a720c9c3ed1c9500ae043802b0112169454d4177815e1d6209cc6290f35016e48c823280a32004547402b8056080c0ff832f00a229b432f405180560cbc54d820303fe2a5c32f80510db22a3a028c051016602bc11a405180a22a54043802b053e08040ff857303ea016c1d78a8e80b7064c15a845f00ba1db42c081ad0002016c133841b06020e82028c051075e2a3a028c079086e04e4043802b053e08040ff85730e861d7454680af056a05dc3b6858115260004028843d05b616844ed8a8e8273021c015829f040207fc2b981f5056a05dc3b685811526000421e82db04ce069c02e83d3048a0c0409c88d6886f02cc057823485b7118c22682da856b1e440e286ab056902de1f386f8813f027c05b40c388ee1e44264402b80562a5410181ff117608040ff80c3152610f421b86c304ce2a44000876d0d562a6a21bc437152d10f631d84fc886f030c549808300562a540ff857303ea106c2638a930fca2a3c27387790c6617f44ed84f501a21caa20dc27907a601740c943d391261722180c94d029a09342e4419388be234420d81a680b7016c22f89c7138a26f4025825d032507a61ab876c818707a40158a95040207fc54b80c30eda0d5c54d42b581920ad2061c0a311be1e4406482b501862a6a15aca910d861e720f4c02b152a2a3405a8a91153608040ff83570d561db201ac3e7004e0f72019c4df090900ae01a820300660224015820103fe2a6c4468532825f16e447485d0806700cc01580351522080c0ff844d152e077454886ad0eb60224101820103fe0f4c3ce80c911be1db40fe80010c560612019c089040600d4015820103fe11340198a6d0e9e197c2648a9703fa11dc0f4403383fe07d4015844d006a02bc0d3805d06862a443bb80830112080c03c82010ae600cc2b9812f152d00ce54b853b038e077415a8a91152e071c54d853b11ca00cc54b87bf126212c2019c071015e1ddc16e80e501c20abc18080b50d8600cc33584c2860322ec48c84b2856b0ad406488df03fa061436187cd098619fc39482af021e0cd448d85d6856b2a4429d87770f3a13043a087290e4a043c1bb8375056907a60f488de856b020421e41dd88ee292c26441c790f621fc32f4035805607d42b981ff00f200d2097c8770d7d00d6546875d0f0621bc02e844d034e02cc11a402b95362a740158a8d016a2a44547820103fe1aac3b680010db20ad2015ca8f00561b6454b8a9d14da21ec3ab8720805700ac6e58079153a30ac0c6850900e6002c01a8083187e170409783011a16143c04380891cbe080c10081ff0ae607d45488d130e76105c54783af0db21e1c0c887ad153a0ebc1728c2b031a142461f85c1025e0c043c38437153a2a5c43d842b1c660ebc67e80af14da3c6c00082b504ce0b6c0ee858508c62a6c2728eb1034e00f4278805d1ba617240e383e90eb2197221bc109111a2a6a0e3ca9b00023bbc39881c713b638741ab8a92848b23bc437811a80572a5c1fa8a9d015e021c044820103fe07d40158463146228dc122803d04b609540258109016a237c54880c3153500ae54e887b005602bc536820103fe15cc3c78a9115361d8c3b680010fe60b6a015c3f5153a02bc10081ff0ae607d454b802b153a237c0648a8f0ef22a6c2e78a910d860b8a015c76d0002095421b82db151e1b4436a802b02350b6e54e887b14da099c16d814d0a6e210a01aca9d0ae6220c53786bf152d00ce0128237006a00ca3f8c03d00951afe486892b0fde241a355c0a70ec50e6608586bf0731182e5a8881c874304e44d441bf929a171207cc491037d035e06b881901f20e822c3c2eb0b0d16ae03c808b0b8d11a62e387670a522cd42d5440d951a137c35542238446103423444dd951a1374305450d8ce214340aa4229952217ec3ba860104511f6e49f87da887310e454b460b951a187c33e860a800711cc001852c8fb728cc0ca47d782120d7446f470b832e08f231aca9715220944525867e839b06043bf81cc839304fc29d81c8817b2a6c23783550179170e385810c8a6707f42a542bd857a18d472a407d8a7601f20aeca970a6623a4525887b02ba1f8a1bec7f50b8504c654e813106f91e661aa810d065a1f6a2ecc91909be273c2ec47898f5620922c9ca6d029a164a3c1c5590b8d131e4a5814d09de131a377c5a503891b363cc88228d73243428f86ee8353117c0d4465f90d62a7223bc477153518f6172865f15210d0e226816b068518c62ad892b01f90c6e247831a876b0ed40c14287850e2a32255ca95123212aa0f0c1e11529171643b85c48c571b0c41945f38c7a1b322a5c1650a95177e1b287d68787019c2ef41a383460f0a2edc5db151902360468a9287ab21dc1ea44b7911612da1d7c6b9075d08960358224898f0184315447b86aa2a6a1ccc63107310ee643e85f285070a0c54e435f86be2a520d0c1a1152901b603b806c832b) (ReplayFast.packedGroup 6 0x10ca2a8c5670aa11dc62a184fb0eed0bbe2888501033e0bbc3b84763896e06621f8c5410c360b841f8475f8d723b9c3c381988e4b154c3b146779d7206ec39286770ace1d7a219c74508651e1e1fc84b68f07377c549841f0a7915460c48ee70aa11dde17088030ee3153c2db87638ace3b9c3afc1990aa30fe420141bb837615423aac1bb1da91d163d185508e4b1e8c76a45459c863962288ce410a89002e00585108a1f002c28745679e36159a283cf1b0a0d100e78d84028d733c742b3456d9e3a141a25bcf1d080504f602e813c819b033454b400f801e15b21c2c6b3096d03d630f80f480cb1ae454a406180c2018c032407d86a601f2009c00f00250d6651983848563109c158429185d20a420bdc17b1521070e21381c282c30d640b047038e4a1bca213c135084d0de61bc8a8c8d5705ac3e9469f87ea1c0a34ec4730d3a1a7a16dcdcb05b514e65498931047911fe29c847e891302b424445e39522344421885e28ac7372c5498ddf083e158a16dcdd305b518ae27a8a8e87c719c435483e28b2b18a4355862a8adf24642b785948d6b1d1435a8aa88de7377c54983330de51d0624987408d0318cc3aa45859baa37a42c2407b883e1412011cd290a36349a010c02300421a0200dc07700f60c9a00cc01900361a02379c41f0c71033654885f1149603321f1c6f302a9024604883e28813372c3cf84090c550206048808110310fc64018f1d07e1119e23384408adf15bc3d287708e9f07f42a5474186aa1d023a5ca3710f622f22d1c8530e090ace68985a31521017e54e8365091e08d2023c5af1c5100fe54a844b07ea097c19d8313007e0a3402381e300be00a415947439db63b743a2897f09591d06175844b0bd51cae130825f0d99166e304862a85230a442cd469f8d3e11ca25bca33096d00fe12f844b007d1c9619981728e43374c38e47179c7a1eba2d1c5a30e2d1a7e34f81928e3b188c3564313952a097c22583128e1300ac69e45698fc215a2267c3070b4104a60948cc3151e30fc61585c106a2133a212ca911a260b9421241738c721c240b947179a361c16172889a8e07097c15946f18b0a1e7a2a3cdd51bc2128c6f48e270c56390c2a3819f1cae39642158e351c791bbe1988e5e8c1f183c67e86668d932a344e287608d872a5c49886788d4b0fa435246bf8b8213922b4c7a70ad11ae648c848c8d2b2a341f48758899f30fc26786948d6b3b6c4bf8edc8a670fbc29946818d021f3a358c6930d5600c217cc13505f232c22ccc1d50b3104a666181288d5b18e40b986ab919e37a22c9c8a30b2505de546820b02ed023e54a8887011d1a9e16783948d2f016c08546958b461bdc213467b89220d6c1ee4675951a273c019418d8e3a1d4209ac18d026a330c20c466b90a6226c22a84e185ca138232fcc3f0b820d42323c29f0fde202216aca9b080e0b521a6c9cf0c8d05ee0bd834c81f703dc07d881e8cbb135c39d4125824a23dc479810e881b1d9c2064651883214d2270cd110a690e361c68b010711017e270804700bd18ee5488d1305ca178e68d87328433086454a41298252333409a82f919621bc2137c26f15290e6e5468caf08e2178a137c7b114820e6c22d41ad84de06b20a8c00b09ae143c39d815082e738140b9462b9c0a1a9a018ce05006118a670186a6898f1f4426346238fa237ba2f4c7ad098d14263d68dee832334cc0c844559a661152039c0731a11135e0398d0a801701cc00541c38386135a272c1c309c9109e0e18d06831b063421341ff831a14220d1c1a303fd170e2e18a928a4b188c292447588ea2a720bac7c702e9004e00986ee8ad715ac35c42298d6a08a21dac1a30769063e21c818e89030a6c240458182d6160204cc099151d048e2f4812289cf139c54e416182c21aaa1e1c06b0785152e1aa854a8ae721d454e4015910e15ca008c01100290896033822487731ac41dc41ad8a1e06b20a8c6ff02a106b60d681508c23187c4e28a6b0fde26a2277c9db074d0b2e3fd82ca856b0ad4547412982521422165c4ef0595106e5488d1305ca106a307ca911a2210c420d460b8e2e04ba2f8c87b152d0b3e1c582ce81772a3405d8295016e043a2e8c87b14621ec43e540f387d203cc1ee42cf8c220b3a2e4c7df000516fe07987d6886f10dc54840bb89be02ea2c2c4d50cf618222c0c16d02be1bb454843fd95221dfc2fd82e2804b2a3410580e90142009200ac01504aa0ff22b9c6c70d2d15be48c875e8a6f273c3074305952a015c18245338526123c1ee452b855e24b4404417582ea223408445258d921de43cd44759496094423a409987262cfc04c4499833212640c4451b8e4a076454844b1951a26fc0a5418585ee21ec0c243b79bc22a4c263853d076e1eb2240c29f09010d36548846f0699013e54a84b1009d02c64a5814d129a02c2286ca4b0d2912c6130831e85f32a3c6618471096106b633386fe815326f43d382f8808b2a340548045035913f638284e48327064c72444f182622a6a273c44d06aa1322263c51b0a56233c6f64419831a1062261c75f10ae136c30544bb90ee1f22258cccd0ce9027e1ac809e803b0084011801d08961e62242c3550bd5117654e8a6d0e9502de26f880e80fb0a3c05b406580ca1dfc2b7892b00f910f634684a6886f1dfc29d87028837347c69a43eb92ee))))) (q (q (q (ReplayFast.packedGroup 6 0x9c13082550fca24642f988510756046c27188131036262c1d24013815e0fa410580ef151e020c27a808701120d742ae89db0efe1e5400a852f068208842c5811b09c61b44397814d021600043b6816900260324229812d0c89088654784f50112276c12383bf01920004007876c842f1db439f8160818f2a3c546861f09ea276c48c84df138a1f9442480c7042e08842dd843c8443085c3c4810e806b07ec255402d806a00b42ae808304420a145478a9309422a5a142ca91151a24fc5478a9313b60e9c1208a96844300d454782bf15250856228846f05d62352023c2510dd900b602380350936117c5478a9313b6010c0168047006a126c5478a9313b6010c10a8035151e0afc5494215951a1f9436c8215152200541108a96805b00b454982bf151d00b6546820b015e2a5c3f286d909a21d1c5488731005a155418382410b4108863a38730842b02bc105845f044200b431b84ce808f2a6c0218a9304563b1c02341d59d622a5c719842b0a82186c71e82e110061df433b40479cbe09ec22f8eb1006a3bbc61581ff19fa01cc17c8d3d035a199c37f87830086377c5498d0519862a3c023803515260afc5474047951a32c42ce84191b96107c4528693010630fc2e080d105b61d7c54b842b09a21e443b882a3008d06a60ea81a8818b330c1428a8e806b2a6c54b8a93151e020c2688a910bbe2a5c7198083187e2a3c54984d11522344c021815f1a7a30ac67e8cc30b820d4414882e5116610ac6ef81ff00e60be433386ff1a0a346c3b78333035a1e0c2b385411baa37a4378875f0c3612fc27a8931006a031410a423d828a062675d8188842b2a3c0218a9309ea24c401a8a930fca0852062c0ef127e031201ac293092e2a4c1f3835304be103c4ed8035014e08f4081819703da17da25fca930b5e38a471e84bf0456397a25fc42b072e072c763877d104e154c2528277151a05da252ceb104f6180a224c14d08e909de3d889cf04ed0eae4e282768087010c01543918b8206720c4cec70aa63b3c774850703120e1e309840285472a441728d1319fa30ac35f88b2852314d437b84e4850b111414288b284ff18f445942638efa209c028872482ef03bc105845f07d201140bb41bb88e61a742f684b08087010c54a8a9d02d6124c1418a9a82ef03bc10580af02ee00f422440b984c602e202ac1bb0aa1010e54b8055151e2a4c04184d1152215740218241951e18dc3178859030202e2021c04300aa2a3c5498241127e13ba120c0ef127e020c0628a9681a314fc38285a30dee070a062ca8f1526276c27a84d112622a4442c855d030202e4062862f01a21f541bb41b3937e187c4d74055951e2a3402a82bf1525047e08f8a9a80ab01543f28a9280ab2a540218055042a06ca03dcddf00f62a4a10ac08302be2a5c5478a8d0c3e2a4c4ed80870aba1b5427a89310aca07c454d81970f7e1f04402829107561db439f8181022a1d440858215107609041ba425d951e169c54941b3951e2a4c548808309a22a5a08fcec7023d01560218a93151e015415f89db137a1f94546827f041618dc31781b3044221642ae818101722a5a0d9ca8f15262a4404184d1152d015654987e5094a03bc10580af152a0e1c34a805515222a4c547808309a22a5a02ac0ef07d2117c006820b015e057c2cf8859036622dc044825d06ba16fc1c882e9054601542c64387951e187c26f84a515262a3c4ed80ef0416010c54a8387005a216402e8181107215741c986890c8612fc29b438795262a440418386897f16e40f544a5951a137c02189cf151e187c1eb8083152e157425f4387951e134454b405184f62a6a021cad3152a010c54e816b010e0224325404395a600ac021838715262a3c02882be870f2a5422f8a8d0b3a2a6a028ca8f00a2010a177c1bb0aea1d542524051952613d454a833b0112021c1f3829306ba103c4ed80a70eda07b4148852b0e15010e5498a8f05de2a5422f808701120d740218083151e0224043855d152a2a4c4ed861f0a720ce40b485bf00a2195a021ca8d07d202bc19c80ef04160e1c0b485bf04ba010a177ceef057e32c454a8a8f05de1e4454b42ef952e020c2e0855d151e30ac25f864f05dd1e4654984a115360c1454847058e0a14fa177ce1f03fe33f403982f90cce34f437f85631a0a330c0418c3f06a219ac16d8e27059e16bc2858545035a1e0c1608eb115363b1c13d8e3305dd0146064818100a114e64e28a8f0c3e2a4c4ed84df09ea031c54b84bf95261f944ed84f5126214e42fe87bf0b65031e5478689018e12fa278ca9d05d613c2182c2eb0a950bb654a82ed0609172601185c88f1f124c35547879c66144471e85450eed14fe6888d1b1522226c29f866a85f307fc17c476384f21b640a64615953a292c12685728c073ae4773856d8292141c205840309311226546876706f10026524800888ff224c44888a30c190fe654b8a4b08fd0a263f48a9c816309e4058411f8aa6047a0d7c5b71dce0fe42a1877d05c23ae40dd8ecf035d09ae77783f8812b09ac14440918816122203fc6030c2a024404a807e84d309a426244898ada1d8a082cec7153638cc381861b1006072c7138e3d0911036e08280da8e2f1c5c227475f883e18a22b3c41f0d2512263be882704f6159a04bc0970911159e2a7875e88673ac454d8ec704f6) (ReplayFast.packedGroup 6 0x1b6400a810b0f4a09540cb88a312321dfc26889c509be0b3439e8825082a0a3416c832902861a1211cca6b047217121a8c6c507f90cfe33e812a85df22cc011833e80872a34057820b07ea010a0ceccfd072a008400c8605033909fe30f87650d160de20b9c63902e6008400c8605113509061208315152d09765358a4b04721714362825c84832a3c0b082e5152e3bbc758801319fa30ac17c8d0503fe01cc3338cc31cbe090413f8471010630fc26882bb0b8202d46f088531a7a1ccc0d6866b076e0ccc1328a9b060a0c3c7198a951c3a32bc2158703059e186c25185471006389c08d427f951a0c3c54d42419cbe0b945478161152e3bbc7588013185607fc67e807305f2199c6618a9b04f6090454a8e1f06ae020c61f84d10b82378413f845f001a02240ba427f951a32bc23880b503860e2c1da8d3d0e6622cc1998173035a0edc25182651c4e3b1c3c34241953609ec72f8a8f02c22a5c5258eef1d62004c67e8c2b05f234140ff80730cce330c215887b010630fc26882bb0b821b646f0875708ba34f40d686ff076e0904238866b066609941778a8f09a23784215827b1cbe3bbc758827f1c3a3b1c38185430eee38cc30d42ef995e0b3c6ea84a30b2a150c76387771c66186a120c1ff19fa01cc17c81ad0cce1bfc1db8de1151e10ac13d8e5f1d623414546827f01a2387438182c10a863b1c3bb8e330c3505866158cfd1a262a4417282f91a0a346c0b0889b1a7a00aa0b4ccc302d22a3a0eacc2b0481058654b831503aa2a441a8801319fa30ac17c8d0503fe01cc333863b0a1e06e42638161151e0afc6f0833304ca397c54881d508e22a5c7778eb1198610ac54d83051c6638742a0817305c2186c401802b1a7a0bbc21284a31c4e046a1a8ca95060a2a6a0eaca97062a004c67e8c2b05f234140ff80730cce18ec28781b9098e058454782bf1bc20ccc132802b1a7a11c47778eb11986397c17784251baa128c2ca8351151e11c467e82bf1bc22a441728d130026330c6158a9b03aa389c7148e1d04fe32bc0418c3f0b820f2a0eac27b1cbe3bbc0ea43519c3e389c54d827b1d8e1e1a1a5cc2b069500a6014869e869730fc1c842ef81060aea148ccfd185602342e084fc833b17040ce4161952e0c546158cb1151a33f417c8d0503fe01cc333863b0a1e06e42638a91152e3bbc009802b1a7a020c61f82a31baa188c1328a9b061e058413d8e5f151a2a441778e330856150413d8a8d041602bc5488eb1053a1c3470e82910d5a186c763877685df09fc3cf84091c3a0bba0b0ca9508be00341ab87c702c21db2187c3550a961a642bb427f88be00341ab827e85df389c0ea42bb9856197a14ec45f0b39024e6588a8d1a222a4404980c4850b2a3c30f82cd114604742fd863f097909fe044817484e7055416f86a684cb1a4c358843b0e0d04e63bc8a6d02721b2c29286d90b25097600a830e84ab1b6414e810a80272a4c547801309422a5a009c0131522181c54d4241987e170427e42218e6613840c841af88561df415d4169951a32bc2388650817316d40d740438f8e05a2009c013005500b63c681d68027004c021801504a9004e547802d1522088404180130c6e267c3178859030202e454b4013951e09745498013127e13ba016ca8f005a0974009893f1526276c546868d0c3e0ef425887f50ff6179c085855d01062a5c2dd8931107500b6547802d1522088404182410c6e267c3178859030202e454b4241951e09745498013127e13ba115c55d0b6500b6016822100262a3c5498043151a26fc30f8083152e08ac120411f904e047a12eca9304ba2a3c04184d1152d031613f80c484bb08844d18a93044209940778a9101062a3c4ed855d10b206044d0825d12622a5a132c04300262a34547822104ca187c5498a8d09b22a3c27a868d0b76129c430886307a21d943b58a97047e21ec5468a6705960df425883a90bce178421c4265951e2a3430f8a93008600b40098221151a2a3c0418a97048217b434484b0848324c4518887b0c3213d454681fb0c9216cc08781cf0aaa155c2bd857d0a621ea42bf872d04b20ec419f865514060992115c5ed074108865498a8f0442128454b4221951e004c1108a9313b6115a110c2211522057c0218013146200b45498a8f092e020c1a5855d030213d44ed8a9710f618641bb8241019508865498013151a2a3c49f80f4842f04040b041d3810e085a009cad31a7a33f461582f91a0a330c547822b0b82004c0e985c1151e34f467e8c2b05f2341466184710cd60d440418c3e83a732c420c80d1010630fa009c02d1c3a010c00981d304562a6c0418eef187e0a14110801504a908866588c2b03fe33f403982f90cce34f437f86f304f602bc1058e5f1d6206b43c182c10086377c54882a3044216141fa82731c4e0754148c3550d321d3a142ca8f057e2a4a12aca93151e276c3ca83410efe2a5c0ae88f4844337546ef8de90de2389c37985af044108ae5478a9300260afc546422184f6142c2a28803152e38cc21585110a021df42b88eb905c20bba0e9c04304562a4a0b4c27302d21932096c80302373ac413d87451d8e16dc7738e330e2d004e0218a930236004c54d411b952615740638042802702bc1f4820b01de2a3c27a808701120d742ae89db092e004c54880eb10b205d40e9818107ba)) (q (ReplayFast.packedGroup 6 0x4c1ab801d00b204043b640599d62024472f8c2b19fa17046618a8f0026007401c8a9b00c611c42e98caf010630fc1da81ff00e60be433382b10576088454880b51a7a1b046ea862309a2128c2ca850f0372131c358877f06a238cc28882e11bc2344436c835704f601f46e580431c5238f42a288030e8a1db41a9829b080e0f740ab824d06ae397c22f80a702ce0714064861d029a228c08580c71cbe0d4c1ce87c300b1031e1c48261097201643c982eb08ca11ac19b820707ca063402687fc81772a7404cc16b0505024601c8a9b01220c5454b4091953a0bac355407f86760bb2031c353080e117c5468177001a0ce40798167054101667638eb1100616dc252877d0fce1eea029cdd50c461ac402984d50f3d014e2ca85110eee1e1c122861a8073007401c8a9d06b62a6c01b8a91089a05ac54b81dd152a10ac35582f71c66014c67e8c2b05f234146888d1b04f63874758801303fe01cc333850f151e187c14d85d305ea0bcc76381690e7e064403e86f90372372c4e385e90582150402c8d3d08aa374c390861b033e153c2ae80c71bc237a40468e271c7a0e5c2db8ee70122052475c86ef0ef9016626f8919152e15643ae8295050e04440fd82a880a70d6c54686a5115601641f480af089a05ac077820b0fe100e654780390026007454a8a9b00a6018c26f8a97138a01fc5488351002a024e36c88a30d2d01fe10b80890e9d018e03e8101020607f4125876c80a730ac0ff8cfd00e60be4333850f151e00e42388cc3002600740298a9b0ba632bc20c8d0510a608840dc827b1c3a2a54758861f0b8202d469e866b098e0b040318e5f152e38cc03f842b0a82378417087030c36200c3a28ec70b6e12943be8e3d1c4e128c1678083187d018e54b825d00c608e203fca97149621ec547877f13b624c40ae809902b212ba029ca97062a2a44009801d1c662a5454b842b1c3a33f461582f91a0a07fc03986670c76143c0dc82e51a26346c54d8a8f0072174c0b4876f098e0b042a08cc3195e1064763827b08e23ac472f82e10a9e24640298dcb0e42374c30d88030b6e187c36c84a50efa38f4713879f084a34f43ae85590d92049c3f680ba80a700e4009801d15363b1c13d8eb1152238cc54a8a970856387467e8c2b05f234140ff80730cce18ec28781b905ca344c68d8a8f0ba605a43b784c70582150472f82e10a9e32bc2e08471198610ec0418c3f05ce375438e861b100616dc252877d1c7a389c26a8609018e058c2ac8d3c808730ac0ce4039803a004c54685d31535007600e8a9d02d62a6c1418cfd18560be4682801d153600dc6888d1b152e2a74015816b089a010c1aa81dd151e38cc13d81ff00e6199c69e86ff035a3bbc7588a951c3a10ac0e3803909a207543bf853b1bc20edc22a87030582014c30f8ec707e2397c3f784f30ab624ac3188687017e16f453187b70f71014e7588e1d185607fc67e807305f200ac69e81ad0cce1bfc5478a97008600e426883b705822a542158d05003a2a6c01b8d111a36075422a8de10e06150c719861b033e2a740b587d3187e3bbc04984a30dde389c0964039803a2a74015816b152e2a6c1aa8a95038e10ac70e8cfd18560be468280371a22346c226804303ba2a3c71987d304f607fc03986671a7a1bfc0d68eef1d62213403f803902d2115426382c100a63b1c37783f080a733f461582f91a0a346c22a8a8f03fe01cc33386ff0e061c746f08dd513b60264177403982d6082c3c2836101d203b4083803900a6196a03fca9d02d61f4c546820b0f0a03a42bb404b953a0d0c0da851b0981010e548801d153600de1558a9c803b2a5c7778eb1002633f461582f91a0a07fc03986670a1e2a3c0b08a4b0482344468d8a9b04f6020c26881d50efe14ec6f0819103720edc1a883150db2397c1268037152a387c1ab82c1008638cc00e861f138a02d469e8ec708aa1c0c28882e10a9e012c42382af0aba18d433f8a110611012e6e58dd31bd202347138e3d0a8a200c08d85b71c92392c1918ee711f6113c16f81491d721eec28083950b9222ca00ec35502d6117c1a886d9049a1dfc54680af0416003400e8361007a1f1c025805d138e01a40a688a306fe28443da81d6808730ac0ff8cfd00e60be4333850f1a0a09046888d1b010607540c881b9151e2a5c0b084d1076e00dc70f82c1152a0c5472f8de1187e2a6c13d8eef1d62330c03f8471016a34f422a87031d8e1e1c7138291094637a42228dd3008632ba03fcc2b03fe33f403982f90cce143c68282411a22346c04181d5032206e45478a9702c213441db80371c3e0b0454d831500262a541ab83510db2093472f8de1187e09ec5258eef1d622a34105829d1b96229403f81670ed901fe468805d00d2053422e8d3d08aa024c0b984a31c4e3b1c3c34043853a372a01bca8f152e0584120808306a21b64126853b0efe2a6c0098919002a095408588a300021e941668a8d05b2082c226816b06aa0d8402e807f006e010a03fc07f0b0e003418387c7071e0e74016407f863e12cc50088c500fe033216cc013185607fc67e807305f2199c2878d050482344468d808303aa06440dc8a8f152e058426883b70db20d4412687571496117469e84551bc20ccc1328ec708560c5472f8c3f153609ec7778eb10126375425185950a861ddc719861a859b) (q (ReplayFast.packedGroup 6 0x10c40058dcb038210ac72f8c3f09a217042348de119622a6c7638135084e0d5413d84d70c1e178c0c388bb0bd222946e982651c66387401083f082271d6c34040b9800a2a5c1d9826e8103020454a87411535029e14d82eb091e0cdc05380ef04460a6c175848f01720cac1ff8aa7067a084422341058dd61a6a05cc44308cd0206002808101722a3c54b8a910efe1acc1a8815915361b643b1824d06c61b5c36985d30dfa08b2061c40d151902060408a948173030c54b40038006149c30d80b881872a5406187411535030e54780c3000a046c0618a91000a2a3c3bf81130209046e546861f0235047e08785230485046e548877f020b2a4435986cf04f21d8c36c83fd02b2228c22c824d0e321c4c42589d906c612b431086d30db60412089ca8f0186001454a86371522292c21b8a9b01920d5c0164105858e173430040c389262a54175844b02622a6a040c49305062a6a002c493000901c628582bc80cb217c2a2404b9c661442002c02b000900ce28d866c805f2a542f88064800b00cc002802f01d215dc54d86aa805f0014019801d011201c454d878d005e173c11a402f805e1e3454b8a910a761aac1798577005a0324050866503021134061804a805f2a5c54a89190f6219940c0855d041622644de802f0d562a540fd820b05ee15dc32484b30142044a038c005062e2a6a002c01d0066082c0388033000a004c54d800c80e32a542f8806500ba0d82002c01d0066082c0028a950be2019402e8360800b004c00e8033020a2a6c0028a8e805f01c40408376800b2a5c0438089042a2a44332818106a200142bc86c7114619940c085d306ae0b0c0168a110f69001636c878d152e021c04482151522082c44c8351049a1f0c17584510cca06042ae820f055e046c3c687c30cca06042ae86d9152e021c04482151522082c44c8351049a083c157806f0bba14ec23282eb08a20a7c3f688a30c8e0cdc128861d0a320cf40ac813d0192043c0d581d7000a01340f3826d005d046e08d87c308ca11ac175845104160a6c37d8337066a0cac02681ab0ffa0c0c050814482370b0c50882e30192075c14b817f066a0c0c08d402f880200ba08dc0af034d041618a8a9681b730fc09440b59962109c67e80d1151d010e0938a968067124c2ae8a9b00862a3400e80b50eba00cc08f40b58086372c61581ff19fa018c0398caf026a199c20b801d151a273c26f8d3d0dfe17a408d8a951c3a09dc48c86af0582378472f8a971c6610ac2a080b500862a3400e811b152a2a6c2e5891909be2a5c019876b139e1ec440c89a506ca26844c98813025a0bdc179876d022a228c28f859702fa0c8418f85d511ce1dec2f68a91091611e406d40b59dde020c61f85c11026055c6e98de9020a033405a861f1989047e1418a9482372a6c0218282818311cc4388192816b32bc54680cd0c1233141eb832680672a3426f89cf00b624642c880c112321ec454689cf09be1644019851f0bce1cf2053c37106e61db2052cc2b0106229a049c251049a146200fcc3f195e2a3467e8c2b09ca007a048c4f706ed01261658a97126224fc4e784df01521a8c40e84c304a220bc41585b30d860f0c1264043951e2a3426f801d152e02440218a9109260122048ca95011e17c43d88919146206942f38619067d01261828a9a80872a3c00e8a8d06d2124c0248e5f00862a3c546801d002602441b48101011e2a6c1ab876c808704e40478d3d152e38cc54d83051a22020c0214049803a2a3c04880f10091023e54a85cb0f622464518808f1145012649f8a8d06d2137c4878049055a29ac30880a905d625944b0879715360c6c09588730cc202941284049952a0c9402485ca81232a3400e8a8f06d2273c26f8493012602442378a9a812310b4547801d151a273c26f80130106187c1eb80b51a7a1b64249877f06d2344454d8a971c660c541268e5f0236029c1c180910085029e009817f152e10b417180c9014e1db2049c093152a11ec2c34093802a024a048c29b0df1010e7638c2b195e330c61f8a8d151e11c42e0818319fa04d468281ff00e6199c20c80911b96374c31182cf08121e7c26880431c5238f42a28063082e17a435885111006072c00e836900263bbc1668a951c3e140406387bb023d046e54b853b085e11dc36c893f0efe28441288481015222a4157855d017d008628486ac803733f430486f10042006c08d40b99006182405c40a7814e059c24e41618c1a224c23a407f952a097c03f41579856055a0aec1b7037a1ff20acc50d1521055e2e08110829302243b681fd049505160bf876c825b1e3c54e41279116292c279412186a22a4208dc1210849044667e8caf026a341454681c303360442034c89300d1044644d872719fa19ac44d863d07c5041e2eb810e81e7156c1ea40ed9b9637845498e491c960c8c18e88fb04e5033630486f10042006c09086c0818f372c6f08a9319fa15c47248e4b06460c7447d815505be17240a2401f9b9637845498043078a007c33886a9090e149c2114043987e3784222804280b71fb402d408d9bc21154339808c81770444087409199fa214c110406380e6143a014c2d70051016643d80150891003622f8357001a1f1a00ecad3003900e61bf87f308e9007654d8039017600740098a9b00720d5c02c82170ed9016654b8a9b0072) (ReplayFast.packedGroup 6 0x2ce0418021003a000c54b842b0aba2a6c69e8dcb185607fc67e8063038201cc61f80db0b82231c37f85e9151e330c36c82bb01a2374c31186b101a60b9433180b3153a28c443d804700021db2059cd13016616542a18ad308563bbc7638a9b1cbe38cc30d88030396098c71e8e271c3a0d5c3b640d38db22a7451887b110f61f2c4de8a9106a2292c29d80150efe011c12a806f0f7a043c2fc80cf0982034c38740d59006072c02ac8270e4a126c02a40b78856387471384fb1c66200c71e81cb035d016654e893f04a2292c3bf853b00b217ec08e8711152a0764091402180062a740108a8f0ec62a5a04bca9d0d66292c29d877f0c2a065431785fb01fe1b5c38840858db22a7413c8529123228dc43d81950ae6087c35e82550f4a23243a54021952e008454987e5151e000c54e808301720212010c097151a137c3b38a97151e000c54e86cf04fe089430f89c50d42122434782790db2228c1268021122a08fc02f857309ba0dd453385230a6209d425687350969025e54d8003151e2a5c05b806b0cc60d5c3b6406b8db22a7413c8a950a52246451b887b0e9201ac1d6855d012d02de5488a8f152e1dfc0018a9d15221acc36c835102b2093436f8288816730ac3cf88b30b8213f2056ca9d1466065435d8232814f0d5c0ba404f94d60cba00bc93f0ad2013a005ca9d14660a24448874c800b02a41d840038056005c00187411535000e05380050006002c5078a9503421e9454786d9075a09e454b4021951a27143b385db0041029e0058005152e005c0018a0f13f2157404b87411535025e1af80a6809f04cc2774017952e013c54689c509be00143b38a910006002c5028a110a76005c06a8268802f00140058003009e283c54884e9151a11a454a844b05d608944518a970a76271426f876714ce1b3c5028a1100be0dd42ae81eb0616148c12b872b021e053c04b80ad098a02cc24480c901e2005a02fc0fb01c60b72027c083000a000c0058a111522013c547877f0db22ba450784e913f22a5c1a8815902161c6c000844d0f8e02bc36e81b100ae0862027c0050006002c5078a11092a013c54d8a9109d2228c08a87e515262a5c02f83570ed9029e54a81a10a5224643d58106809f0014001849500162844502804f14ce1b3c5488a0f152e157405380b7122a2a4454b853b0d22018436689b70c420a2c54740b7816e15e40c08664816f2a5c08780b70efe2a3a05bc06f151d029e00280030016283c5088a05152e2a4429d8a670dd6029c5488a970a761b3c16380610dc618841458a8e814f18041458a8e80c303dc07082dc80bf2a4454a8529123215742eb84ff02b20604332404f8bde0604332400b8016013c0028a8d056e16ac54a404f801603e40058005151e2a6c2e9804f152d002e0058a8d000a11a454a8003092a0a0c54d402189be1d9c05b811e80172a6c0108a970016000c24a8a8f09a22a4401b8a9a8017002c001849505062a6a005c00b02262a52005ca9b0c0e000c24a835511762a54002800b120a2a5c29489191202152447f8a8f15221dfc0108a91123214a403081050bf2084c21b838105a60772005c6070006125402f8355152e22ec54a8eb1151e2a4c7778d3d0042002a02fc003092a0014141826f152d000e547805f0006001405380b9152d02f62d78070817309e454987e50db215943e083ac814f2a3c0018a9301062a5c3f28085952624c427a839f0bfa01dc11540818daa042a02fc49300062a4c3f28a9b151e017c0028a97010200dc2104081951e029c54b800301722a3c02f8005014e0adc54a816f123214a41ad8a970eb6000c5498a910eea020426d856f0b1e18b404240b9856e2a5448c80050a520d6c549846f068a07dc2a487a110ae13ac4ed81f0810b17ec0424081952a07ec04081f3030a08a423188c0814f2a5c002805f00062a4c3f28a8f13b617f4319836f11762a4c54d87d305ee0a04040ca950a5224642a48a91084208a42af81e10f4a0e6202fc4930102017c54685ab0009020654a844b05d604c454d405f8102000c0028a97151e03e4027c2b7152a246429480ef09220d6c1f48a9309a211a45488a9b08de10d41a2805f03ee013c152867a8103124c040844b09e102067198a9700062a4c777800501023ac469e841f1bbe372c61581ff152a38742158083187e170423480f31962397c09a842709ae231c28784170dfe14f42b182c10a22186c17088030865020654d8355092622ec1378a968007000c0028081075e2a3a040c0b90c0e2a6a001c003151a0204002855d0b8d000e54b8081000a046c51b85f11a7a02e448c85291b9630ac0ff8493010630fc2e08469062a32c409a88a7084e135c463850f082e1bfc2f4800307d203bc14d867b0412029c0274003800617c448c8529091a1d0454d40039d6228dc2f88d3d123214a454d8ec7017a1d0413d8e1d0342152403682c10f4a38cc5478eef062a397c13c8dcb0db2158439883ad0fba0acc4ed8dd30e4237846f48002823702e43038a9a82270014546855d0b8d02e6002808101722a4454b86b70ec62a3a05cc0b9010203cc54b40b98102044c24980b8822700142ae85c7151a174c54d40b9952200142ae8a8f0226001454780810aba171c5468a971dde02e47588d3d00162a6c010c3d9025a03a42bb400b9a2230ac0ff80051522)))) (q (q (ReplayFast.packedGroup 6 0x135c69e803519fa06b429e82c10cce1bfc682828d06762a5c7638a9b1522344404b8eef0156025c5488a8f006a007400f8a9681572a3465888a701261c0c02580690946389c0328e3d00421df412f802907ea117c03f852d08c216940554097800602e45498a95051a2a6c24b8407001a021c044873f0be9012654e8315152d0036129800c806b000c54a8a9b006a2a3414e8a97151e2a7413c893f015a00d405c8a8f152e2a34024800315262a6c24b80a906ce025a024c049152100d65478a9d152e02e4549803515362a541ab8003092e01f4080876c806b187c4e286d906121af401a40b980062a6c54e80b9003a2a3c4ed80bd01722a3c54e801d127e03d205eca8d002602f422b40b9952a000c54d80b9151a2a3c14e8a9d152e09e449f80ad153a2a5c13c81f50d760d0454d8003017a15943e086d90d7902f607783ef0526125c40286f881732a7454b80b101ea2a3a059c003102e0682054c28f0f8902966898d1b15220acc44d8093078a19a40ed409781d61db2049ccfd0b8230fc61580d102ad023e02880d4811b2a4c3f286cf126218ac54789db07c2127c05c80090572214410d83750a4614c425a85ad0ee609d201ac9c50c3e0c243b382790ec6042c01a873080932a7436c8763012d000e001816b0006057c54e8a97151e0124548800302da1b641fe877f049a056436f828880d3016c0624067927e013a024c049152d016e6158c3f0b821392024ca8f0006057c54880491526020c2684049803a000c0b58a9d02ce2a3c0af8a910db22a6c1a8824d0b0228c454a81e8806b137c4e2821d0bca1964329402181aa0142002ca9510f628c401a400380562a5c0028003062a2a72006c2e90531001601080130042007402480051522003402d8a9b151a09dc54a805586ae074a024ce331b9600840028a9105ca34f467e8c2b001a32bc09a8d051a26346c44d8dd300b602945468de11bd2006c0248a8f19862a5c00182e5195e2a3423884970106397c00e89cf09be187c1eb8cfd1b960d2c7148e3d185604d46828d1b1136374c0ff80730cce1bfc311859500ca018c0e085e90d62012c40181cb0b8230fc6f0801d153a3b1c02a827100ce3b1c54e8dcb185624642158a310f62172c0d2877d13420c9c413823c80cf387c0388501104e031c2a98ebb1d9e3ba4283838709310126010800d152e007400180491539016e0068a8d00062a7402d82bf151d016e569805a80bf247c241405b8042001454882e51a7a33f4615800d195e04d46828d131a36372c0018a9d003a2a5c0248169011a2a34547861f09be273c1eb847119863bbc72f8ec70106015661581351a0a346c44d81ff00e6199c37f8dcb1ba6188c03181c10bd21ac42ca804b1bc22a7461f834b0b8238a40328803039601541318e491c960c8c21588fb1c3e38cc1e080b280ab372c615850b03a2387c2e88326809324fc54689cf09be2a54047891910f628c43d887cb0bce18941a680d7029500160418004803f2a7449f80da800b001454b84d1151d006654a8a31087d00167638dcb0042003469e8caf185630fc0ab8dd31bc237a402481ff19fa01cc09a86670dfe188c03181c10bd21ac42e08a970a76000c54e8a4b1cbe007454689cf09be016c70f872100962a3c1b484710efe1b6413f861f049a0f5c719805514ce268452f8991000a017c03387a70d9a030430d88030396153c66180cd0d82007c7138d111c7a3b1c54d8de115262a746e587a70a3a1b340cb86170182043c3be8117104e3b9c28384990806102c7718ecf1d7615c41a9850105aa0e5400c832c80cf1dfc1d8809307e5015654e8369049a187c49f84df0a9a11d451280a90fda093c42589d90959007e6578c2b187e055c6e581ff19fa01cc09a86670dfe0074546805b1c3e1c8403485c11ba637846f480cd1c4e01943118063038217a4358804b1006072c763801f00e2140441380c700a2154c7738ebb0ad90126010800d1a7a32bc6158c3f02ae07fc67e8073026a199c37f8dcb1ba6188c03181c10bd21ac454b801d151a000c54e8eef127e016c70f872100aa00840068003003a2a5c54e80490042003469e8caf185630fc0ab8dcb03fe33f403981350cce1bfc001801d151a2a5c02d8e1f0e42374c3118063038217a43588e5f153a38cc5478cc306d21b6412680390936034a02aca9305b60afc3f285690596389c662816109363b1c00e80650096397c40181cb00b6387c2e08c2b1c6638f41318e491c960c8c0a388fb02aa0f0436080bd00a9012654682cb0ad2094449887e500ce0ec4085824d00920f4c1fc8583107a1c02033ca8d05961f944e784df00ce179c31286270cea20b4420881d0aba162438040db86d211fc01c40d39d8e37846f4801d00d2012c02d8e1f1dde170467e8c2b019a0144059405b939e137c54e891910f628c43d8805b0592011a059ce2700ca38f440181cb00aa098c07680708127024c08540058d6a1d0c002820280d32a7454a808f10f628c436286ec801b000c54e800d062a2a5a006c02100262a6c2e9808301662a5454b855d15360084105801d00062a741ab800d0ea20604547806f00d2198c3b640698db2082c3a88181015e219402e87fd15220d4429d8069049a228c085851d0f7a00cc3b688d304910166449824d0266016201cc9bd153a24fc16187ed0071) (q (ReplayFast.packedGroup 6 0x5c40f640078aba020c547877f152e14ec30f89bf153a00045188a4b10f6190436386c50036299c52f8003051a2a6c101806f000e1dfc037853b04061b1c3628a3110f6292c20a84070f720f1c0fd82dd01ba042c27684cd06ee091c13e80e70dce0492003c025000e2a5c0008003153a28c4525887b0c821b1436387eb151e1dfc037816d051a009422f88a30efe14ec30f89bf1496000c36a810b0a2a065c3de810f0cfa046434185ed028612c438781e30b32033a003c619021e1a0c2f684ed0e1e0fac06c8006804b01d403b871f025e19bc3b486e50121002e54e8a6b0035000654e801b152e2a6c0018a9500020074535828d06760d5c547800b05120094001835707ea0d64051876c804b2a3430f801d151a1d9c370822c801713e4045801e8003020c70f8d3d185607fc0058cfd00e630fc2e082f90cce1bfc0d680010222131c1608003152a006c54e8a6b1c662a5c54784d11bc21c0c2888a8d0c3e11c41b4877f195e397c5338a5f0a760cec1468a4b09363b1c2ae808700de007c66182cf0946389c0328e3d1006072c01282631dde26443dc80bf10b6006c54e849b14d6397c54b8ec714be299c546861f004a098c54a82e90036126c54d80031dde1cfc03e402583762a3200fc77f1052093440484ed054d000654b8a8f0efe006c54e800113ea27dc0018a950a76292c54d855d010e02240538a9d093629ac00f841d0f02032440a82e903da1f1c04d401f82be059c3c081ed10290006005820b152a006c54e8b6b152e292c00f847d0d8a1b1c547855d010e009436c810b00021f1c0c680550ed9009654b8a8f0efe01bc00584d100062a5400d8a9d1536007c2c0805f16d6292c23e86c709360cec105820d0a760a34043808900521054208804700021f1c0c6876d01421ff402681df045e08c40208025055e039402780be804b08dc01d82850049011e54e86d9008d00a6547877f152e134454e801b16d6292c00f847d0d8e1b1400585810006126c54a833b041608341468029055e0d1c153867909ee13b40cb81410216077c00087fd01461db2014c089010e002c54e801b152e007c54784d100062a545358a9b0b02082c19d828d0936205417481ed0f8e028422f8029013e00f42e1405581420572027c0330bf2092201ac77d011d007e105801b153a29ac5b58a970a762a54001833b051a292c414889111262834404808b055e2a3c3bf8133031613b41268351023a17ec0af812303b21c42005c083152e2a7413c8003051a006c54a833b14660a24414808b14d620241578a8f001613b40c5401b806a004c041801b1dde34f401a8c2b03fe33f4039801f003a2a5c54e887b0a26106c37f8a9105ca344c61f85c105f2341468d889b009e32bc02d88b31baa188c03181b9098e1ac454689bf127e000c21d842b151e11c430f83c91bc213542ca854300aa2a5c18a8a9c80ab397c719861b1006072c0d78e3d1c521414661401b9a7a00d461581ff19fa01cc00f801d152e2a7443d851308361bfc54882e51a2630fc2e082f91a0a346c44d804f195e016c4598dd50c46018c0dc84c70d62229c5468a31127e000c21d842b1d8e2a3c238801b153a00d400f801d152e21ec2898a9b1522015200dce1d0e3a150c66181630036389c27d80571cbe200c0e58e331c7a1df441381890ae2140428280f51bc1015e30c8a8d0c3e2434036867d096217b42f3856b0b89013e69e8035185607fc67e8073003e007454b8a9d10f6144c20d86ff00c606e454882e51a260be46828d1b1136131c001842b15362a3c0ea88b31baa188c358805f009e016401a820b003e007454b8a9d10f6144c5488a310b022a6c00183f511a20d5c230805702e9013e70e871d0a862a7400182c3009e1f9426a405980062a6c01a8a97003e2a7400e887b00be34f461581ff19fa01cc289841b0dfe2a441728d1305f2341468d889b03aa22cc6ea862300c606e426386b1151e24fc21589bf0c3e020454e8035003a007c54b887b0a262a4454d820b14621604001828d06760d3c05788d104be00a40d488b105fe0162040ce1d0e3a150c1e484d5009f3bbc54e893f009e397c05b405f851a125c1f788050df50166196809480932a343b38a3710f624640a982c501661d82010ca930aca1f0401040398c3e09e40588412806b2a5c54e8a8f0ec62a3c00f8085152d007e041801e804309e4040401f800602e4549828d0876378461581ff187e0be426b8a950676387c69e8a971d8e00d467e801d035a3414333853d0dfe0b0454780491cbe38cc04b815f01563bbc01c80ab1dde000c05c8a93009238cc72f8a8f1c3e10ec6f08c2b187e170417c81ff09ae34f401a8cfd035a14f416086670dfe2a7400e893f152e3b1c23881b313a627640108a8f08e202ac7778097000602e45498a95009238cc72f8e1f0876378461582f903fe135c69e803519fa06b429e82c10cce1bfc682801d051a0cec54b8ec7069e330c15d80930e06012c00f8425015900866578111114e1c0c025801f084a128c71380651c7a00843be8e491c96017c13f83ec80732a34658834f0416229c0498703009602f454e82c30fda1b6402c8038817b0a8c056c4a31c4e019471e80210efa00a429640ab812e02e45498a951536015204bc00301722a4c54a80491c66397c5478e1f0876378461582f903fe) (ReplayFast.packedGroup 6 0x2a5c29d8a4b0c32182c02280118c02043c2fc8710800b020c547877f001e2a5c2ae806f003226fc30f8005151e2a5c00c855d001e2a54518893f005200040b584930efe008c1058011025e1ca4023803a8023003c54a8a8f152e006401e8a9b0046020c3bf853b0aba080c0378a310be21864004810f005a17e4008869913a60c441244005800a137c1eb40198002000c0118a9b0031011e21482670aed0066546820b02d600640748148808b1574037400d8ece003405d403d94be0792016c0011536000c0a4402994d6156c486851708d9008e0418a93151e134454b402181062a4c54784d1152d003e02c8057001e2a6c000800300fa04040a4400f9536000400780590131003e54a8021003a11a4010805900022a6c00780028043157401489bf152a2a3c30f8083152e14ec3bf805900022a6c037803d05ee05ac0108a4107721d9c30586190cfa0804269874d06f61ea40264021805634f40228e5f01062a5454b8e33151e00a423884d11bc210ac70e80590006015c21d8c2b03fe170461f82f909ae3b1c67e8667035a1bfc29e82d100a62a5454b842b0106000401e8e331c3a2a3c2688de10006015c21d802b1a7a30ac0ff85c1187e0be426b8cfd035a14f416886670dfe05ac0228e5f05ee0bcc17a877f00de0a3429d80591d8e2a6c3e385770f1a00b404e85cf1a2217fc27e8455008e22cc01080230f66078c0fd861908c613240ee83a3031d014e6578111008e1b04661404d8c32043c2f68355089a181c4b981dd019d0116198803d953604b201dc003051a21241a4805a8053000402982f708b61c2467e8083152a2a5c719804d1cbe2a3c61581ff0b8230fc17c84d7196200ec0cd8a8d09a237842158e1d00b2000c02b843b1d8e2a6c37f8029035a0edc16880470c0e34440344019951a0fd422680af008a1d6401e80190219016e48d833480a72a6c096404d86622a6c0964047809a18e430d88030396132c2548e3d0efa209c2a9804700a6066202cc4930001014e25b805300a1015e5498083151e134454b40559dd209aa029cee704d5013e75d8ece809b3754311404b9dde1482023ceef0d7101067778502806300c42a1403b884e231a01ac3cb00f500ce0b28214805302d4546400992660022010ccfd0b821c9c1804011951e187c3bf87b8801f2a34105816b00220d5422684e70fa602bc17a838d0e1a1f1c084839d001d006e07785328033096c37a40018056020c000400d8d661c540ad40018002004c0008a97153a0232005c27915260d04010400783f203240e481cd04b1000654b80031536002c00e80070002002c234801c800f2a3414e806b151d0006001801b153a2a6c0058a6b1cbe09ec75880011a262a4424d8d3d152e3b1c61581ff152a2a3c03f800706ae020c1cd8a8d195e009461f8e330cba054466184711dde17040d183fb0dfe131c15f805280171574041801b153a29ac72f80011a262a4469e8a971d8e30ac0ff8c3f0b820be432e81510dfe002c2158a8f001a2a346578471114e109c05284c7005238741608cc307f6375438e854300662a5c0058d3d000230ac61f85c105f200346578427151e229c0528029151a2a7443d861f137e006c5338a5f1342246413f84df003217641eb875303f500ce77780330c3e006c54e8b6b09dd00ce2518e2709f6023c3be8e331c7900a669e8001185607fc2e082f90cba1bfc0a884c7151a187c2388caf152e10ac001801b153a29ac5b58d131522126c7638a9b010e0d5c7198cc307f6375431186b10a820094777802918562a342388caf0b82000c21d8033151a187c27740339bc2030c67e82e50a0900a601484ef09a900a672f843b0c521ba430d8034804b1cfc03e400d951e2a740058a31152e21ec2158d3d000230ac0ff8c3f0b820be432e86ff02a2006c5358e5f1a262a44001843b09363b1c54d800d1962229c21380a5098e174c0038eef1c3a1864160802500022a6c548800704de2a5a012ccfd05460b946ea8cc30e3a38cc2a1861b1006072c1318e3d1c4e18240b1891900da1582006ca8f152e002c2158d3d000230ac0ff82f90cba1bfc0a8801b153a29ac72f8d131522126c7638a9b0006174c0038eef1c3a00342e3800a801b33f41728d0503aa346c22a88b31c66131c6ea82c10e3a150430d88030396098c71e8e27057e1352005c00115222a6c54a800b151a001a005ca8f00062a7400d8a6b1c3e34f40008c2b03fe30fc2e082f90cba1bfc0a88e5f1a262a4421d8ec708e2002c65788a7084e029426382c1018633f417284251baa1c740258025152a000c00d8a9b0936021c006873f00f900967778cc302c6182415f8e271bc201942828071011d002e54a800115222a6c003c0870112029a000ca970002001c3f5801c800f15740418d3d185607fc0008a970fd633f40398007196204d433386ff035a000c54d800b153a28c4525887b0c822a3402f8eef151e397c215843b00363b1c61f84d1114e17046f083b7016a0ccc3498cc3004a387430c87030a8638cc30d808f0efa38f471384a30f621f2c2b086c0804b05b43bf853b040601bc10586c714ce297c001828d10f6292c19d8089004a14ec105849b1186267c09982050a2a1ef405787fd02ba00cc097813b049100960128809055e1f8c2d880bf11ce16f42fc80df0f6e12f2012c2fb05fa))) (q (ReplayFast.packedGroup 5 0x3c4ed893109ea002c0018a8f151a003c00682790596053454d8001000a2a443a08a9500120d540bc8345126206043b98089029204540bd8341077e00e409f83cf079a1f0450288548017096409f8319056a16a41ef80cb072603240f781fb026e247448983bb047e2aa439c8404800f002c35d85e5000e089a007c00115362a3c0028a9100062a4c007861f0c6e2a3421a8148801f2a6c0028a910c0e2a6c00080051522124c1878005151e00340008a9b15221d040248a94801b000424980051522003454d8036801b0004249802b003a2a3c006800f152a00bc28f8016801f2a6c0008005001e2a42006cc2b03fe020c2e08c3f05f2135c002873b0a1e344c67e85ff15220b9439981b91a7a226c263800102ca00745478ec71536000c5498de108760ccc66184fd1166132c2cd80111cbe003c54a8e1d085617c451884a9006213ec30c8803039609ec2a78e331c7a1df4413800d0ae2140401787b10f9601742b08035195e082c1b04011952629ac008892b0ab61fbc25d4011800600145488001153611bc54a83db05e20db43b6400f88de0f6c04383f6801b013c02a80410332012c7718050800b00140008a9b000600342478087001e0bc4012400f951e020c54984d1152d0036000800500062a6c00882f1001a0db43b6400d8006004414680010926003400282eb0676003c54d8a8f0efe00640418a8f0efe000c0028a9b00020044178828d09260cec0078015001e019c5474015908e021c54b82af0aba02243b6853b01fa045410185bd003e00cc00a4019803a00fc2258313090a1acc5468a970af21d9c30f89c50a76292c0908761061a010c423855d003e1e0200ac77f152e14ec52580bf0bf219e40c584ed001224fc31a867f0492037450887230e6e0dfa008c08315262a3c2688a96801b00040028003001e2a6c2f88019146e124c01082f1001a003c001800500020084041801909261acc2f88a970a76292c1c2860b108e022c15780e5151e1dfc008400d8896097c1aa8a970a76292c3058015108e0abc2ae876d01ca003454683f5111d005600a8a6b037e00a2008c06f002100860418a93151e134454b4019800a000454d800300420bc400c836d0ed900660078083002a00740108a8f0efe00040b58493127e28c400284510be20bac0018a9b088217ac23b8a970a76002401488470aba0abc153878104061f8c07e867909da284447385bd04a21cdc06e878a800b2a54002801d001e28dc35980830be22a3c3bf8a970a76292c3058019002215740374019952a239403081ce800b000454d800506d60db43b6400581062a3c3bf8a95001e28c42f880050d66) (q (ReplayFast.packedGroup 3 0x123c0018a9b0002001c1b28005152211bc1ed4003800e0004248800515362a44001846f0475000e0018001000a2a44003848f00122a6c00982170e9e040c03e400980122a542348a8c80130004003848f15360d9400180091536001c0008a9500060d9400d8027152a17c413081a0801302a40094007952e2a3c54d8001000a2a44003861f151a124c18740078002124c0038a9b00020014548830e800f00145488a9b0c0e020c0078a8d059600343b38a9b00020014548846f151e05e43a08a9506aa07dc294893109ea09e40a68007151e00340418009151a2a6c000800515221d0454a835502f20d1423781f70a52) (ReplayFast.packedGroup 0 0x3c80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000200000000000a000000000000020084000000820400008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000200000000000a000000000000020084000000820400008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000200000000000a000000000000020084000000820400008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 46, 53, 59, 86, 91, 101, 157, 159, 205, 230, 235] 0x8400000200000000000a000000000000020084000000820400008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
